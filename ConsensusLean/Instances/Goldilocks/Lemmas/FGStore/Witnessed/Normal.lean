module
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.KStore
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition

public section

/-! # Witnessed timeout: a witnessed step is today's step on a normalized block

`stateTransitionW` differs from `stateTransition` only in which current-height timeouts it counts:
a timeout at the parent state's height counts whatever block it names. Renaming the block that
such a timeout names to the parent state's entry (`normAtt`, `normBlock`) gives a block that
today's transition counts the same way, so `stateTransitionW σ B = stateTransition σ (normBlock
σ B)` (`stateTransitionW_eq_normBlock`). Every witnessed chain state is therefore a chain state of
today's rules (`chainState_of_chainStateByW`), and the chain-state invariants of today's rules
apply to it; the renaming touches only timeouts, so the target votes of the normalized chain are
votes of the witnessed chain (`mem_chainAtts_of_normChain`).

`mem_foldl_progW` records which attestations set a progress bit under the witnessed counting: a
vote at the state's height that is a timeout or names the state's entry.

The bridge is an equality of chain states computed on synthetic FG data (`FGBlock` values with
renamed attestations); it is not a signed or admitted trace equivalence. A normalized block is not
a block any node signed, held or admitted: its timeouts name the entry instead of their witnesses,
and signatures, digests and witnesses do not transport. Use it only to read chain-state facts of a
witnessed chain (as `Witnessed/Geometry` does), never to move run or trace facts. -/

namespace Consensus.Goldilocks.FG

namespace ChainState

variable {n : Nat}

/-- The attestation that today's rule counts for a witnessed one against the parent state `σ`: a
timeout at `σ`'s height names `σ`'s entry; every other attestation is unchanged. -/
def normAtt (σ : ChainState n) (a : Att n) : Att n :=
  if a.timeout = true ∧ a.h = σ.h then { a with T := σ.Th } else a

theorem normAtt_of_timeout {σ : ChainState n} {a : Att n} (ht : a.timeout = true)
    (hh : a.h = σ.h) : σ.normAtt a = { a with T := σ.Th } := by
  unfold normAtt
  exact ite_eq_left ⟨ht, hh⟩

theorem normAtt_of_not {σ : ChainState n} {a : Att n} (h : ¬ (a.timeout = true ∧ a.h = σ.h)) :
    σ.normAtt a = a := by
  unfold normAtt
  exact ite_eq_right h

/-- Renaming keeps the signer, the height, the timeout flag and the finality pair. -/
theorem normAtt_fields (σ : ChainState n) (a : Att n) :
    (σ.normAtt a).val = a.val ∧ (σ.normAtt a).h = a.h ∧ (σ.normAtt a).timeout = a.timeout ∧
      (σ.normAtt a).fin = a.fin := by
  unfold normAtt
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- A target vote is not renamed. -/
theorem normAtt_of_timeout_false {σ : ChainState n} {a : Att n} (ht : a.timeout = false) :
    σ.normAtt a = a :=
  normAtt_of_not fun h => by rw [ht] at h; exact Bool.false_ne_true h.1

/-- Counting the witnessed way at a state with `σ`'s height and entry is counting the renamed
attestation today's way. -/
theorem processAttW_eq {σ τ : ChainState n} (hh : τ.h = σ.h) (hT : τ.Th = σ.Th) (a : Att n) :
    τ.processAttW a = τ.processAtt (σ.normAtt a) := by
  by_cases hc : a.timeout = true ∧ a.h = σ.h
  · rw [normAtt_of_timeout hc.1 hc.2, processAttW_of_timeout hc.1 (hc.2.trans hh.symm), hT]
  · rw [normAtt_of_not hc, processAttW_of_not fun h => hc ⟨h.1, h.2.trans hh⟩]

/-- Counting today's way keeps the height and the entry. -/
theorem processAtt_h_Th (τ : ChainState n) (a : Att n) :
    (τ.processAtt a).h = τ.h ∧ (τ.processAtt a).Th = τ.Th := by
  obtain ⟨f, p, t, he⟩ := foldl_processAtt_eq τ [a]
  exact ⟨by simpa using congrArg ChainState.h he, by simpa using congrArg ChainState.Th he⟩

theorem foldl_processAttW_eq {σ : ChainState n} (atts : List (Att n)) :
    ∀ τ : ChainState n, τ.h = σ.h → τ.Th = σ.Th →
      atts.foldl processAttW τ = (atts.map σ.normAtt).foldl processAtt τ := by
  induction atts with
  | nil => intro _ _ _; rfl
  | cons a as ih =>
    intro τ hh hT
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, processAttW_eq hh hT]
    obtain ⟨h1, h2⟩ := processAtt_h_Th τ (σ.normAtt a)
    exact ih _ (h1.trans hh) (h2.trans hT)

/-- A progress bit after the witnessed counting is old or set by a vote at the state's height that
is a timeout or names the state's entry. -/
theorem mem_foldl_progW {σ : ChainState n} {atts : List (Att n)} {v : Fin n}
    (h : v ∈ (atts.foldl processAttW σ).prog) :
    v ∈ σ.prog ∨ ∃ a ∈ atts, a.val = v ∧ a.h = σ.h ∧ (a.timeout = true ∨ a.T = σ.Th) := by
  induction atts generalizing σ with
  | nil => exact Or.inl h
  | cons a as ih =>
    rw [List.foldl_cons, processAttW_eq rfl rfl] at h
    obtain ⟨hh, hT⟩ := processAtt_h_Th σ (σ.normAtt a)
    rcases ih h with h | ⟨b, hb, hb'⟩
    · have : v ∈ σ.prog ∨ (a.val = v ∧ a.h = σ.h ∧ (a.timeout = true ∨ a.T = σ.Th)) := by
        clear ih hh hT
        by_cases hc : a.timeout = true ∧ a.h = σ.h
        · rw [normAtt_of_timeout hc.1 hc.2] at h
          unfold processAtt at h
          dsimp only at h
          repeat' split at h
          all_goals aesop
        · rw [normAtt_of_not hc] at h
          unfold processAtt at h
          dsimp only at h
          repeat' split at h
          all_goals aesop
      exact this.imp_right fun h => ⟨a, List.mem_cons_self, h⟩
    · rw [hh, hT] at hb'
      exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

end ChainState

/-- `B` with each timeout at `σ`'s height renamed to `σ`'s entry. -/
def FGBlock.norm {n : Nat} (σ : ChainState n) (B : FGBlock n) : FGBlock n :=
  { B with atts := B.atts.map σ.normAtt }

@[simp] theorem FGBlock.norm_root {n : Nat} (σ : ChainState n) (B : FGBlock n) :
    (B.norm σ).root = B.root := by rfl

@[simp] theorem FGBlock.norm_slot {n : Nat} (σ : ChainState n) (B : FGBlock n) :
    (B.norm σ).slot = B.slot := by rfl

@[simp] theorem FGBlock.norm_atts {n : Nat} (σ : ChainState n) (B : FGBlock n) :
    (B.norm σ).atts = B.atts.map σ.normAtt := by rfl

namespace FGParams

variable (gp : FGParams)

/-- **A witnessed step is today's step on the normalized block** (equal chain states on synthetic
FG data; see the module note). -/
theorem stateTransitionW_eq_norm (σ : ChainState gp.n) (B : FGBlock gp.n) :
    gp.stateTransitionW σ B = gp.stateTransition σ (B.norm σ) := by
  have hval : ∀ a, (σ.normAtt a).WellFormed ∧ σ.validAtt (σ.normAtt a) ↔
      a.WellFormed ∧ σ.validAttW a := by
    intro a
    obtain ⟨-, hh, -, hf⟩ := σ.normAtt_fields a
    have hwf : (σ.normAtt a).WellFormed ↔ a.WellFormed := by
      unfold Att.WellFormed
      rw [hh, hf]
    rw [hwf]
    refine and_congr_right fun _ => ?_
    unfold ChainState.validAtt
    rw [validAttW_iff, hh, hf]
    by_cases hc : a.timeout = true ∧ a.h = σ.h
    · rw [ChainState.normAtt_of_timeout hc.1 hc.2]
      exact ⟨fun _ => Or.inl ⟨hc.2, Or.inl hc.1⟩, fun _ => Or.inl ⟨hc.2, rfl⟩⟩
    · rw [ChainState.normAtt_of_not hc]
      refine or_congr_left ⟨fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
      rcases h2 with h2 | h2
      · exact absurd ⟨h2, h1⟩ hc
      · exact h2
  have hcond : (σ.s < B.slot ∧ ∀ a ∈ B.atts, a.WellFormed ∧ σ.validAttW a) ↔
      (σ.s < (B.norm σ).slot ∧ ∀ a ∈ (B.norm σ).atts, a.WellFormed ∧ σ.validAtt a) := by
    refine and_congr_right fun _ => ?_
    simp only [FGBlock.norm, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, hval]
  have hfold := ChainState.foldl_processAttW_eq (σ := σ) B.atts { σ with s := B.slot } rfl rfl
  refine Option.ext fun σ' => ?_
  rw [stateTransitionW_eq_some, stateTransition_eq_some, hfold, hcond]
  rfl

/-- A block that today's transition accepts is accepted by the witnessed one with the same state:
its timeouts at the parent's height already name the parent's entry, so normalizing changes
nothing. -/
theorem stateTransitionW_of_stateTransition {σ σ' : ChainState gp.n} {B : FGBlock gp.n}
    (h : gp.stateTransition σ B = some σ') : gp.stateTransitionW σ B = some σ' := by
  have hv := (gp.stateTransition_eq_some.1 h).1.2
  have hm : B.atts.map σ.normAtt = B.atts := by
    conv_rhs => rw [← List.map_id B.atts]
    refine List.map_congr_left fun a ha => ?_
    by_cases hc : a.timeout = true ∧ a.h = σ.h
    · rw [ChainState.normAtt_of_timeout hc.1 hc.2]
      rcases (hv a ha).2 with ⟨-, hT⟩ | ⟨_, _, _, _, hlt⟩
      · rw [← hT]
        rfl
      · have := hc.2
        omega
    · exact ChainState.normAtt_of_not hc
  have hB : B.norm σ = B := by
    unfold FGBlock.norm
    rw [hm]
  rw [stateTransitionW_eq_norm, hB, h]

/-- A witnessed step counts progress, then keeps its height, entry and progress set `p`, or
crosses with a quorum in `p`; each vote of `p` is old or a vote of the block at the parent
state's height that is a timeout or names the parent state's entry. -/
theorem step_progW {σ σ' : ChainState gp.n} {B : FGBlock gp.n}
    (h : gp.stateTransitionW σ B = some σ') (ht : σ.target ⊆ σ.prog) :
    ∃ p : Finset (Fin gp.n),
      (∀ v ∈ p, v ∈ σ.prog ∨
        ∃ a ∈ B.atts, a.val = v ∧ a.h = σ.h ∧ (a.timeout = true ∨ a.T = σ.Th)) ∧
      ((σ'.h = σ.h ∧ σ'.Th = σ.Th ∧ σ'.prog = p) ∨ (gp.q ≤ p.card ∧ σ'.prog = ∅)) := by
  obtain ⟨-, rfl⟩ := (gp.stateTransitionW_eq_some).1 h
  have hP := fun v => @ChainState.mem_foldl_progW _ { σ with s := B.slot } B.atts v
  rw [ChainState.foldl_processAttW_eq (σ := σ) B.atts { σ with s := B.slot } rfl rfl] at hP ⊢
  have hsub := ChainState.foldl_processAtt_target_subset { σ with s := B.slot }
    (B.atts.map σ.normAtt) ht
  obtain ⟨f, p, t, he⟩ := ChainState.foldl_processAtt_eq { σ with s := B.slot }
    (B.atts.map σ.normAtt)
  rw [he] at hsub hP ⊢
  dsimp only at hsub hP ⊢
  obtain ⟨F, hF, σ₁, rfl, -, hcase⟩ := gp.heightEvents_cases
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t }
  refine ⟨p, hP, ?_⟩
  rcases hcase with ⟨hj, he'⟩ | ⟨-, hto, he'⟩ | ⟨-, -, he'⟩ <;> rw [he']
  · exact Or.inr ⟨hj.1.trans (Finset.card_le_card hsub), rfl⟩
  · exact Or.inr ⟨hto.1, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩

/-- A witnessed chain, block by block normalized against the state before it: the states agree
(`chainState_normChain`). Synthetic FG data, not a chain anyone signed (see the module note). -/
noncomputable def normChain (c : List (FGBlock gp.n)) : List (FGBlock gp.n) :=
  c.reverseRecOn [] fun c B nc =>
    nc ++ [B.norm ((chainStateBy gp.stateTransitionW (ChainState.init gp) c).getD
      (ChainState.init gp))]

theorem normChain_nil : gp.normChain [] = [] := by
  unfold normChain
  rw [List.reverseRecOn_nil]

theorem normChain_append (c : List (FGBlock gp.n)) (B : FGBlock gp.n) :
    gp.normChain (c ++ [B]) = gp.normChain c ++
      [B.norm ((chainStateBy gp.stateTransitionW (ChainState.init gp) c).getD
        (ChainState.init gp))] := by
  unfold normChain
  rw [List.reverseRecOn_concat]

/-- **The normalized chain has the witnessed chain's state under today's rules.** -/
theorem chainState_normChain {c : List (FGBlock gp.n)} {σ : ChainState gp.n}
    (h : chainStateBy gp.stateTransitionW (ChainState.init gp) c = some σ) :
    gp.chainState (gp.normChain c) = some σ := by
  induction c using List.reverseRecOn generalizing σ with
  | nil =>
    rw [chainStateBy_nil] at h
    cases h
    rw [normChain_nil]
    rfl
  | append_singleton c B ih =>
    rw [chainStateBy_append_singleton, Option.bind_eq_some_iff] at h
    obtain ⟨σ₀, h₀, hB⟩ := h
    rw [normChain_append, chainState_append, ih h₀, Option.bind_some, h₀, Option.getD_some,
      ← stateTransitionW_eq_norm]
    exact hB

/-- Every witnessed chain state is a chain state of today's rules. -/
theorem chainState_of_chainStateByW {c : List (FGBlock gp.n)} {σ : ChainState gp.n}
    (h : chainStateBy gp.stateTransitionW (ChainState.init gp) c = some σ) :
    ∃ c', gp.chainState c' = some σ :=
  ⟨_, gp.chainState_normChain h⟩

/-- An attestation of the normalized chain is the renaming of an attestation of the witnessed
chain; a target vote of it is one of the witnessed chain. -/
theorem mem_chainAtts_of_normChain (c : List (FGBlock gp.n)) {a : Att gp.n}
    (ha : a ∈ gp.chainAtts (gp.normChain c)) :
    ∃ a₀ ∈ gp.chainAtts c, ∃ σ : ChainState gp.n, a = σ.normAtt a₀ := by
  induction c using List.reverseRecOn with
  | nil => rw [normChain_nil] at ha; simp [chainAtts] at ha
  | append_singleton c B ih =>
    rw [normChain_append] at ha
    simp only [chainAtts, List.flatMap_append, List.mem_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at ha ⊢
    rcases ha with ha | ha
    · obtain ⟨a₀, ha₀, σ, rfl⟩ := ih (by simpa [chainAtts] using ha)
      exact ⟨a₀, Or.inl (by simpa [chainAtts] using ha₀), σ, rfl⟩
    · simp only [FGBlock.norm, List.mem_map] at ha
      obtain ⟨a₀, ha₀, rfl⟩ := ha
      exact ⟨a₀, Or.inr ha₀, _, rfl⟩

end FGParams

end Consensus.Goldilocks.FG

end
