module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.State

public section

/-! # Goldilocks FG: one block of the state transition

The step facts that the chain-level proofs share: the chain fold one block at a time, the
counting of a block's attestations (it changes only `fin`, `prog` and `target`), and the
finality step (`bestFinal` picks the highest pending pair with a finality quorum; the prune
keeps the pairs above the new `h_F`). -/

namespace Consensus.Goldilocks.FG

/-- In a list of pairs strictly increasing in height, a height names at most one pair. -/
theorem eq_of_pairwise_fst_lt {l : List (Nat × Nat)} (hl : l.Pairwise (fun p r => p.1 < r.1))
    {p r : Nat × Nat} (hp : p ∈ l) (hr : r ∈ l) (h : p.1 = r.1) : p = r := by
  induction l with
  | nil => simp at hp
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    simp only [List.mem_cons] at hp hr
    rcases hp with rfl | hp <;> rcases hr with rfl | hr
    · rfl
    · exact absurd h (hl.1 r hr).ne
    · exact absurd h (hl.1 p hp).ne'
    · exact ih hl.2 hp hr

namespace ChainState

variable {n : Nat}

private theorem processAtt_eq (σ : ChainState n) (a : Att n) :
    ∃ fin prog target, σ.processAtt a = { σ with fin := fin, prog := prog, target := target } := by
  unfold processAtt
  dsimp only
  repeat' split
  all_goals exact ⟨_, _, _, rfl⟩

/-- Counting attestations changes only the finality, progress and target bits. -/
theorem foldl_processAtt_eq (σ : ChainState n) (atts : List (Att n)) :
    ∃ fin prog target, atts.foldl processAtt σ =
      { σ with fin := fin, prog := prog, target := target } := by
  induction atts generalizing σ with
  | nil => exact ⟨_, _, _, rfl⟩
  | cons a as ih =>
    obtain ⟨f, p, t, he⟩ := σ.processAtt_eq a
    obtain ⟨f', p', t', he'⟩ := ih (σ.processAtt a)
    rw [List.foldl_cons, he', he]
    exact ⟨f', p', t', rfl⟩

/-- Counting attestations keeps `Q_target ⊆ Q_prog`. -/
theorem foldl_processAtt_target_subset (σ : ChainState n) (atts : List (Att n))
    (h : σ.target ⊆ σ.prog) :
    (atts.foldl processAtt σ).target ⊆ (atts.foldl processAtt σ).prog := by
  induction atts generalizing σ with
  | nil => exact h
  | cons a as ih =>
    refine ih _ ?_
    unfold processAtt
    dsimp only
    repeat' split
    all_goals first
      | exact h
      | exact Finset.insert_subset_insert _ h
      | exact h.trans (Finset.subset_insert _ _)

end ChainState

namespace FGParams

variable (gp : FGParams)

theorem chainState_nil : gp.chainState [] = some (ChainState.init gp) := rfl

theorem chainState_append (c : List (FGBlock gp.n)) (B : FGBlock gp.n) :
    gp.chainState (c ++ [B]) = (gp.chainState c).bind (gp.stateTransition · B) := by
  simp only [chainState, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Induction over the chains that have a state, one block at a time. -/
theorem chainState_induction {P : List (FGBlock gp.n) → ChainState gp.n → Prop}
    (init : P [] (ChainState.init gp))
    (step : ∀ c σ B σ', gp.chainState c = some σ → P c σ → gp.stateTransition σ B = some σ' →
      P (c ++ [B]) σ')
    {c : List (FGBlock gp.n)} {σ : ChainState gp.n} (h : gp.chainState c = some σ) : P c σ := by
  induction c using List.reverseRecOn generalizing σ with
  | nil => cases h; exact init
  | append_singleton c B ih =>
    rw [chainState_append, Option.bind_eq_some_iff] at h
    obtain ⟨σ₀, h₀, hB⟩ := h
    exact step c σ₀ B σ h₀ (ih h₀) hB

theorem stateTransition_eq_some {σ σ' : ChainState gp.n} {B : FGBlock gp.n} :
    gp.stateTransition σ B = some σ' ↔
      (σ.s < B.slot ∧
        ∀ a ∈ B.atts, a.WellFormed ∧ σ.validAtt a) ∧
      gp.heightEvents
        { B.atts.foldl ChainState.processAtt { σ with s := B.slot } with L := B.root } = σ' := by
  unfold stateTransition
  split_ifs with h
  · exact ⟨fun e => ⟨h, Option.some.inj e⟩, fun ⟨_, e⟩ => congrArg some e⟩
  · exact ⟨fun e => (nomatch e), fun ⟨h', _⟩ => absurd h' h⟩

end FGParams

/-! Quorum-parametric height events. Execution instances identify their projected step
with this algorithm at the pre-step family's index. -/
namespace QuorumStep

/-- One step of the fold of `bestFinal`: a pair with a quorum replaces a lower one. -/
private def pick (Q : Nat × Nat → Prop) [DecidablePred Q] (acc : Option (Nat × Nat))
    (p : Nat × Nat) : Option (Nat × Nat) :=
  if Q p then
    match acc with
    | none => some p
    | some r => if r.1 < p.1 then some p else some r
  else acc

section pick

variable {Q : Nat × Nat → Prop} [DecidablePred Q]

private theorem pick_eq_some {acc : Option (Nat × Nat)} {p r : Nat × Nat}
    (h : pick Q acc p = some r) : acc = some r ∨ (r = p ∧ Q p) := by
  unfold pick at h
  split_ifs at h with hq
  · rcases acc with _ | r₀
    · exact Or.inr ⟨(Option.some.inj h).symm, hq⟩
    · dsimp only at h; split_ifs at h <;> cases h <;> simp [hq]
  · exact Or.inl h

private theorem pick_ge {acc : Option (Nat × Nat)} {p : Nat × Nat} :
    (Q p → ∃ r, pick Q acc p = some r ∧ p.1 ≤ r.1) ∧
      ∀ r₀, acc = some r₀ → ∃ r, pick Q acc p = some r ∧ r₀.1 ≤ r.1 := by
  unfold pick
  refine ⟨fun hq => ?_, fun r₀ h => ?_⟩ <;> subst_vars
  · rcases acc with _ | r₀
    · simp [hq]
    · by_cases hlt : r₀.1 < p.1 <;> simp [hq, hlt]; omega
  · by_cases hq : Q p
    · by_cases hlt : r₀.1 < p.1 <;> simp [hq, hlt]; omega
    · simp [hq]

private theorem foldl_pick_eq_some {l : List (Nat × Nat)} {acc : Option (Nat × Nat)}
    {r : Nat × Nat} (h : l.foldl (pick Q) acc = some r) :
    (acc = some r ∨ (r ∈ l ∧ Q r)) ∧ (∀ p ∈ l, Q p → p.1 ≤ r.1) ∧
      ∀ r₀, acc = some r₀ → r₀.1 ≤ r.1 := by
  induction l generalizing acc with
  | nil => simp_all
  | cons p l ih =>
    obtain ⟨h1, h2, h3⟩ := ih h
    refine ⟨?_, ?_, fun r₀ h₀ => ?_⟩
    · rcases h1 with h1 | h1
      · rcases pick_eq_some h1 with h1 | ⟨rfl, hq⟩
        · exact Or.inl h1
        · exact Or.inr ⟨List.mem_cons_self, hq⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ h1.1, h1.2⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      refine ⟨fun hq => ?_, h2⟩
      obtain ⟨r', hr', hle⟩ := pick_ge.1 hq
      exact hle.trans (h3 r' hr')
    · obtain ⟨r', hr', hle⟩ := pick_ge (Q := Q) (p := p).2 r₀ h₀
      exact hle.trans (h3 r' hr')

private theorem foldl_pick_ne_none {l : List (Nat × Nat)} {r₀ : Nat × Nat} :
    l.foldl (pick Q) (some r₀) ≠ none := by
  induction l generalizing r₀ with
  | nil => simp
  | cons p l ih =>
    obtain ⟨r, hr, -⟩ := pick_ge (Q := Q) (p := p).2 r₀ rfl
    rw [List.foldl_cons, hr]
    exact ih

private theorem foldl_pick_eq_none {l : List (Nat × Nat)} {acc : Option (Nat × Nat)}
    (h : l.foldl (pick Q) acc = none) : ∀ p ∈ l, ¬ Q p := by
  induction l generalizing acc with
  | nil => simp
  | cons p l ih =>
    simp only [List.mem_cons, forall_eq_or_imp]
    refine ⟨fun hq => ?_, ih h⟩
    obtain ⟨r, hr, -⟩ := pick_ge (Q := Q) (acc := acc).1 hq
    rw [List.foldl_cons, hr] at h
    exact foldl_pick_ne_none h

end pick

variable {n : Nat} (Q : Finset (Fin n) → Prop) [DecidablePred Q]

/-- Select the highest pending pair whose finality bits satisfy the quorum test. -/
def bestFinal (σ : ChainState n) : Option (Nat × Nat) :=
  σ.pending.foldl (pick (fun p => Q (σ.fin p.1))) none

/-- Finalize the selected pair, then prune the pairs at or below it. -/
def finalizePrune (σ : ChainState n) : ChainState n :=
  let σ₁ := match bestFinal Q σ with
    | some p => { σ with F := p.2, hF := p.1 }
    | none => σ
  { σ₁ with pending := σ₁.pending.filter (fun p => σ₁.hF < p.1) }

/-- The loose-BJ gate, independent of how quorums are measured. -/
def justifies (σ : ChainState n) : Prop :=
  Q σ.target ∧ (¬ σ.previousHeightJustified ∨ σ.hF = σ.hj)

omit [DecidablePred Q] in
theorem justifies_iff (σ : ChainState n) :
    justifies Q σ ↔ Q σ.target ∧ (¬ σ.previousHeightJustified ∨ σ.hF = σ.hj) := by rfl

instance (σ : ChainState n) : Decidable (justifies Q σ) :=
  inferInstanceAs (Decidable (Q σ.target ∧ (¬ σ.previousHeightJustified ∨ σ.hF = σ.hj)))

/-- A mature progress quorum permits a timeout. -/
def timesOut (δt : Nat) (σ : ChainState n) : Prop :=
  Q σ.prog ∧ σ.ThSlot + δt ≤ σ.s

omit [DecidablePred Q] in
theorem timesOut_iff (δt : Nat) (σ : ChainState n) :
    timesOut Q δt σ ↔ Q σ.prog ∧ σ.ThSlot + δt ≤ σ.s := by rfl

instance (δt : Nat) (σ : ChainState n) : Decidable (timesOut Q δt σ) :=
  inferInstanceAs (Decidable (Q σ.prog ∧ σ.ThSlot + δt ≤ σ.s))

/-- Finalize, prune, then justify or time out, retaining the newest pending pair. -/
def heightEvents (δt : Nat) (σ : ChainState n) : ChainState n :=
  let σ₁ := finalizePrune Q σ
  if justifies Q σ₁ then
    let ps := σ₁.pending ++ [(σ₁.h, σ₁.Th)]
    ChainState.advance
      { σ₁ with J := σ₁.Th, hj := σ₁.h, pending := ps.drop (ps.length - 1),
                fin := Function.update σ₁.fin σ₁.h ∅ }
  else if timesOut Q δt σ₁ then ChainState.advance σ₁
  else σ₁

/-- Characterisation of the finality, justification and timeout event branches. -/
theorem heightEvents_eq (δt : Nat) (σ : ChainState n) :
    heightEvents Q δt σ =
      let σ₁ := finalizePrune Q σ
      if justifies Q σ₁ then
        let ps := σ₁.pending ++ [(σ₁.h, σ₁.Th)]
        ChainState.advance
          { σ₁ with J := σ₁.Th, hj := σ₁.h, pending := ps.drop (ps.length - 1),
                    fin := Function.update σ₁.fin σ₁.h ∅ }
      else if timesOut Q δt σ₁ then ChainState.advance σ₁
      else σ₁ := by rfl

theorem finalizePrune_height (σ : ChainState n) : (finalizePrune Q σ).h = σ.h := by
  unfold finalizePrune
  split <;> rfl

omit [DecidablePred Q] in
theorem heightEvents_decidable (d e : DecidablePred Q) (δt : Nat) (σ : ChainState n) :
    @heightEvents n Q d δt σ = @heightEvents n Q e δt σ := by
  have he : d = e := Subsingleton.elim _ _
  cases he
  rfl

private theorem bestFinal_eq_foldl (σ : ChainState n) :
    bestFinal Q σ = σ.pending.foldl (pick (fun p => Q (σ.fin p.1))) none := by rfl

/-- `bestFinal` picks a pending pair with a finality quorum, of the greatest height among
them. -/
theorem bestFinal_eq_some {σ : ChainState n} {r : Nat × Nat} (h : bestFinal Q σ = some r) :
    r ∈ σ.pending ∧ Q (σ.fin r.1) ∧
      ∀ p ∈ σ.pending, Q (σ.fin p.1) → p.1 ≤ r.1 := by
  rw [bestFinal_eq_foldl Q] at h
  obtain ⟨h1, h2, -⟩ := foldl_pick_eq_some h
  simp only [reduceCtorEq, false_or] at h1
  exact ⟨h1.1, h1.2, h2⟩

/-- `bestFinal` is none only when no pending pair has a finality quorum. -/
theorem bestFinal_eq_none {σ : ChainState n} (h : bestFinal Q σ = none) :
    ∀ p ∈ σ.pending, ¬ Q (σ.fin p.1) := by
  rw [bestFinal_eq_foldl Q] at h
  exact foldl_pick_eq_none h

/-- The finality step moves `(F, h_F)` to a pending pair with a finality quorum or keeps it,
and the prune keeps the pairs above the new `h_F`. -/
theorem finalizePrune_eq (σ : ChainState n) :
    ∃ F hF, finalizePrune Q σ =
        { σ with F := F, hF := hF, pending := σ.pending.filter (fun p => hF < p.1) } ∧
      ((F = σ.F ∧ hF = σ.hF) ∨ ((hF, F) ∈ σ.pending ∧ Q (σ.fin hF))) := by
  rw [finalizePrune]
  cases hb : bestFinal Q σ with
  | none => exact ⟨σ.F, σ.hF, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | some r =>
    obtain ⟨h1, h2, -⟩ := bestFinal_eq_some Q hb
    exact ⟨r.2, r.1, rfl, Or.inr ⟨h1, h2⟩⟩

/-- A finality quorum at the greatest pending height finalizes that height. -/
private theorem finalizePrune_top (σ : ChainState n) (hp : (σ.hj, σ.J) ∈ σ.pending)
    (hmax : ∀ p ∈ σ.pending, p.1 ≤ σ.hj) (hq : Q (σ.fin σ.hj)) :
    (finalizePrune Q σ).hF = σ.hj := by
  cases hbf : bestFinal Q σ with
  | none => exact (bestFinal_eq_none Q hbf _ hp hq).elim
  | some r =>
    obtain ⟨hr, -, hm⟩ := bestFinal_eq_some Q hbf
    have he : r.1 = σ.hj := le_antisymm (hmax r hr) (hm _ hp hq)
    unfold finalizePrune
    rw [hbf]
    exact he

/-- A target quorum and a finality quorum for the top pending predecessor justify. -/
theorem justify_of_target_pending (δt : Nat) (σ : ChainState n)
    (hp : (σ.hj, σ.J) ∈ σ.pending) (hmax : ∀ p ∈ σ.pending, p.1 ≤ σ.hj)
    (hq : Q σ.target) (hf : Q (σ.fin σ.hj)) :
    (heightEvents Q δt σ).hj = σ.h ∧ (heightEvents Q δt σ).J = σ.Th ∧
      (heightEvents Q δt σ).hF = σ.hj := by
  have ht := finalizePrune_top Q σ hp hmax hf
  obtain ⟨F, hF, he, -⟩ := finalizePrune_eq Q σ
  rw [he] at ht
  dsimp only at ht
  rw [heightEvents, he]
  dsimp only
  split_ifs with hj
  · simp [ChainState.advance, ht]
  all_goals exact absurd ⟨hq, Or.inr ht⟩ hj

/-- The height events: the finality step and the prune give `σ₁`, which then justifies
(append the entry, keep the newest `K_W` pairs, advance), times out (advance) or stays. -/
theorem heightEvents_cases (δt : Nat) (σ : ChainState n) :
    ∃ F hF σ₁, σ₁ = { σ with F := F, hF := hF, pending := σ.pending.filter (fun p => hF < p.1) } ∧
      ((F = σ.F ∧ hF = σ.hF) ∨ ((hF, F) ∈ σ.pending ∧ Q (σ.fin hF))) ∧
      ((justifies Q σ₁ ∧ heightEvents Q δt σ = ChainState.advance
          { σ₁ with J := σ₁.Th, hj := σ₁.h,
                    pending := (σ₁.pending ++ [(σ₁.h, σ₁.Th)]).drop
                      ((σ₁.pending ++ [(σ₁.h, σ₁.Th)]).length - 1),
                    fin := Function.update σ₁.fin σ₁.h ∅ }) ∨
        (¬ justifies Q σ₁ ∧ timesOut Q δt σ₁ ∧ heightEvents Q δt σ = ChainState.advance σ₁) ∨
        (¬ justifies Q σ₁ ∧ ¬ timesOut Q δt σ₁ ∧ heightEvents Q δt σ = σ₁)) := by
  obtain ⟨F, hF, he, hc⟩ := finalizePrune_eq Q σ
  refine ⟨F, hF, _, rfl, hc, ?_⟩
  rw [heightEvents]
  rw [he]
  dsimp only
  split_ifs with h₁ h₂
  · exact Or.inl ⟨h₁, rfl⟩
  · exact Or.inr (Or.inl ⟨h₁, h₂, rfl⟩)
  · exact Or.inr (Or.inr ⟨h₁, h₂, rfl⟩)

/-- A successful test with its exact branch and signer set. Progress is evaluated only
after the loose-BJ guard fails; a target quorum cannot stand in for a progress test. -/
def Tested (σ : ChainState n) (votes : Finset (Fin n)) : Prop :=
  (∃ p ∈ σ.pending, votes = σ.fin p.1 ∧ Q votes) ∨
  (votes = σ.target ∧ Q votes) ∨
  (¬ justifies Q (finalizePrune Q σ) ∧ votes = σ.prog ∧ Q votes)

theorem tested_iff (σ : ChainState n) (votes : Finset (Fin n)) :
    Tested Q σ votes ↔
      (∃ p ∈ σ.pending, votes = σ.fin p.1 ∧ Q votes) ∨
      (votes = σ.target ∧ Q votes) ∨
      (¬ justifies Q (finalizePrune Q σ) ∧ votes = σ.prog ∧ Q votes) := by rfl

theorem Tested.quorum {σ : ChainState n} {votes : Finset (Fin n)}
    (h : Tested Q σ votes) : Q votes := by
  rcases h with ⟨_, _, _, hq⟩ | ⟨_, hq⟩ | ⟨_, _, hq⟩ <;> exact hq

omit [DecidablePred Q] in
/-- Successful test provenance is independent of the chosen quorum decision procedure. -/
theorem tested_decidable_iff (D₁ D₂ : DecidablePred Q) (σ : ChainState n)
    (votes : Finset (Fin n)) :
    @Tested n Q D₁ σ votes ↔ @Tested n Q D₂ σ votes := by
  have he : D₁ = D₂ := Subsingleton.elim _ _
  cases he
  rfl

/-- The finalization/pruning phase preserves the target and progress signer sets. -/
theorem finalizePrune_bits (σ : ChainState n) :
    (finalizePrune Q σ).target = σ.target ∧
      (finalizePrune Q σ).prog = σ.prog := by
  unfold finalizePrune
  split <;> exact ⟨rfl, rfl⟩

/-- Every height advance selects a genuinely evaluated successful target or progress test. -/
theorem crossing_test (δt : Nat) (σ : ChainState n)
    (hsub : σ.target ⊆ σ.prog)
    (hc : (heightEvents Q δt σ).h = σ.h + 1) :
    ∃ votes, Tested Q σ votes ∧ votes ⊆ σ.prog := by
  have hb := finalizePrune_bits Q σ
  have hh : (finalizePrune Q σ).h = σ.h := by
    unfold finalizePrune
    split <;> rfl
  rw [heightEvents] at hc
  split_ifs at hc with hj ht
  · exact ⟨σ.target, Or.inr (Or.inl ⟨rfl,
      hb.1 ▸ ((justifies_iff Q _).1 hj).1⟩), hsub⟩
  · exact ⟨σ.prog, Or.inr (Or.inr ⟨hj, rfl,
      hb.2 ▸ ((timesOut_iff Q _ _).1 ht).1⟩), Finset.Subset.refl _⟩
  · omega

end QuorumStep

namespace FGParams

variable (gp : FGParams)

private theorem bestFinal_quorumStep (σ : ChainState gp.n) :
    gp.bestFinal σ = QuorumStep.bestFinal (fun S => gp.q ≤ S.card) σ := by rfl

private theorem finalizePrune_quorumStep (σ : ChainState gp.n) :
    gp.finalizePrune σ = QuorumStep.finalizePrune (fun S => gp.q ≤ S.card) σ := by rfl

theorem heightEvents_quorumStep (σ : ChainState gp.n) :
    gp.heightEvents σ = QuorumStep.heightEvents (fun S => gp.q ≤ S.card) gp.δt σ := by
  unfold FGParams.heightEvents QuorumStep.heightEvents
  rw [gp.finalizePrune_quorumStep]
  rfl

/-- Stock counting specializes the quorum-parametric finality selection. -/
theorem bestFinal_eq_some {σ : ChainState gp.n} {r : Nat × Nat} (h : gp.bestFinal σ = some r) :
    r ∈ σ.pending ∧ gp.q ≤ (σ.fin r.1).card ∧
      ∀ p ∈ σ.pending, gp.q ≤ (σ.fin p.1).card → p.1 ≤ r.1 :=
  QuorumStep.bestFinal_eq_some (fun S => gp.q ≤ S.card) ((gp.bestFinal_quorumStep σ) ▸ h)

/-- Stock counting specializes absence of a quorum-qualified pending pair. -/
theorem bestFinal_eq_none {σ : ChainState gp.n} (h : gp.bestFinal σ = none) :
    ∀ p ∈ σ.pending, (σ.fin p.1).card < gp.q := by
  simpa using QuorumStep.bestFinal_eq_none (fun S => gp.q ≤ S.card)
    ((gp.bestFinal_quorumStep σ) ▸ h)

/-- The stock finality and pruning step. -/
theorem finalizePrune_eq (σ : ChainState gp.n) :
    ∃ F hF, gp.finalizePrune σ =
        { σ with F := F, hF := hF, pending := σ.pending.filter (fun p => hF < p.1) } ∧
      ((F = σ.F ∧ hF = σ.hF) ∨ ((hF, F) ∈ σ.pending ∧ gp.q ≤ (σ.fin hF).card)) := by
  rw [gp.finalizePrune_quorumStep]
  exact QuorumStep.finalizePrune_eq (fun S => gp.q ≤ S.card) σ

/-- The stock height events specialize the quorum-parametric case split. -/
theorem heightEvents_cases (σ : ChainState gp.n) :
    ∃ F hF σ₁, σ₁ = { σ with F := F, hF := hF, pending := σ.pending.filter (fun p => hF < p.1) } ∧
      ((F = σ.F ∧ hF = σ.hF) ∨ ((hF, F) ∈ σ.pending ∧ gp.q ≤ (σ.fin hF).card)) ∧
      ((gp.justifies σ₁ ∧ gp.heightEvents σ = ChainState.advance
          { σ₁ with J := σ₁.Th, hj := σ₁.h,
                    pending := (σ₁.pending ++ [(σ₁.h, σ₁.Th)]).drop
                      ((σ₁.pending ++ [(σ₁.h, σ₁.Th)]).length - KW),
                    fin := Function.update σ₁.fin σ₁.h ∅ }) ∨
        (¬ gp.justifies σ₁ ∧ gp.timesOut σ₁ ∧ gp.heightEvents σ = ChainState.advance σ₁) ∨
        (¬ gp.justifies σ₁ ∧ ¬ gp.timesOut σ₁ ∧ gp.heightEvents σ = σ₁)) := by
  simpa only [gp.heightEvents_quorumStep, FGParams.justifies, FGParams.timesOut,
    QuorumStep.justifies, QuorumStep.timesOut, KW] using
    QuorumStep.heightEvents_cases (fun S => gp.q ≤ S.card) gp.δt σ

end FGParams

/-- Native dynasty receipts use exactly the generic finalization/pruning phase,
regardless of the quorum decision procedure carried by the execution certificate. -/
theorem Dynasty_finalizedCountingState_quorumStep {n : Nat} {App : Type}
    (c : Dynasty.Cfg n App) (σ : ChainState n)
    (D : DecidablePred (Dynasty.dualQuorum c)) :
    @QuorumStep.finalizePrune n (Dynasty.dualQuorum c) D σ =
      Dynasty.finalizedCountingState c σ := by
  have hb : @QuorumStep.bestFinal n (Dynasty.dualQuorum c) D σ =
      Dynasty.bestFinal c σ := by
    unfold QuorumStep.bestFinal Dynasty.bestFinal
    congr 1
    funext acc p
    unfold QuorumStep.pick
    by_cases h : Dynasty.dualQuorum c (σ.fin p.1)
    · simp only [h, ite_eq_left]
      cases acc with
      | none => rfl
      | some r => by_cases hr : r.1 < p.1 <;> simp [hr]
    · simp [h]
  unfold QuorumStep.finalizePrune Dynasty.finalizedCountingState
  rw [hb]
  cases Dynasty.bestFinal c σ <;> rfl

theorem Dynasty_heightEvents_quorumStep {n : Nat} {App : Type} (gp : FGParams)
    (c : Dynasty.Cfg n App) (σ : ChainState n) :
    Dynasty.heightEvents gp c σ = QuorumStep.heightEvents (Dynasty.dualQuorum c) gp.δt σ := by
  unfold Dynasty.heightEvents QuorumStep.heightEvents QuorumStep.finalizePrune
    QuorumStep.bestFinal
  rfl

end Consensus.Goldilocks.FG

end
