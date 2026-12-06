module
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.HandlerCuts

public section

/-! # Goldilocks runs: the cuts of the handlers, read in the run

The run records each handler's cuts at consecutive cuts of its node, so the shape of the
handlers is a fact of the run: an accepted block's FG cut is followed by the AC cut of that
block and every AC block call follows its accepting FG cut; an AC message call is a message
delivery; a signing `fg_attest` follows the FG update's `ac_to_fg`, which returned its source.
The component states before each cut are the run's (the projections commute with
`Trace.state`), and every honest FG state is reachable. -/

namespace Consensus.Goldilocks.Compose

open Node

variable {P : Params} {A : NodeAC P}
variable (proposer : Nat → Fin P.n)

/-! ### Handler cuts -/

/-- Every accepted-block FG cut is followed by the AC cut of that block, and every AC cut of a
block follows the FG cut that accepts it. -/
private def Paired (cs : List (Cut A)) : Prop :=
  (∀ k B, cs[k]? = some (.fg (.block B true)) →
      ∃ ℓ : ACLabel A, cs[k + 1]? = some (.ac ℓ) ∧ ℓ.call = .block B) ∧
    ∀ k (ℓ : ACLabel A) B, cs[k]? = some (.ac ℓ) → ℓ.call = .block B →
      ∃ k', k = k' + 1 ∧ cs[k']? = some (.fg (.block B true))

private theorem Paired.append {l₁ l₂ : List (Cut A)} (h₁ : Paired l₁) (h₂ : Paired l₂) :
    Paired (l₁ ++ l₂) := by
  refine ⟨fun k B hk => ?_, fun k ℓ B hk hb => ?_⟩
  · by_cases hlt : k < l₁.length
    · rw [List.getElem?_append_left hlt] at hk
      obtain ⟨ℓ, h, hb⟩ := h₁.1 k B hk
      have : k + 1 < l₁.length := by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at h
        cases h
      exact ⟨ℓ, by rwa [List.getElem?_append_left this], hb⟩
    · rw [List.getElem?_append_right (by omega)] at hk
      obtain ⟨ℓ, h, hb⟩ := h₂.1 _ B hk
      refine ⟨ℓ, ?_, hb⟩
      rwa [List.getElem?_append_right (by omega),
        show k + 1 - l₁.length = k - l₁.length + 1 by omega]
  · by_cases hlt : k < l₁.length
    · rw [List.getElem?_append_left hlt] at hk
      obtain ⟨k', rfl, h⟩ := h₁.2 k ℓ B hk hb
      exact ⟨k', rfl, by rwa [List.getElem?_append_left (by omega)]⟩
    · rw [List.getElem?_append_right (by omega)] at hk
      obtain ⟨k', hk', h⟩ := h₂.2 _ ℓ B hk hb
      refine ⟨l₁.length + k', by omega, ?_⟩
      rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem paired_nil : Paired ([] : List (Cut A)) := ⟨by simp, by simp⟩

private theorem paired_single {c : Cut A} (h₁ : ∀ B, c ≠ .fg (.block B true))
    (h₂ : ∀ (ℓ : ACLabel A) B, c = .ac ℓ → ℓ.call ≠ .block B) : Paired [c] := by
  refine ⟨fun k B hk => ?_, fun k ℓ B hk hb => ?_⟩
  · rcases k with _ | k
    · exact absurd (Option.some.inj hk) (h₁ B)
    · simp at hk
  · rcases k with _ | k
    · exact absurd hb (h₂ ℓ B (Option.some.inj hk))
    · simp at hk

private theorem paired_ac {c : A.Call} {Φ : A.Frm} {es : List A.Em} (hc : ∀ B, c ≠ .block B) :
    Paired [Cut.ac ⟨c, Φ, es⟩] :=
  paired_single (fun _ h => by cases h) fun _ B h => by cases h; exact hc B

private theorem paired_fg {ℓ : FGLabel P A.Payload} (hℓ : ∀ B, ℓ ≠ .block B true) :
    Paired [Cut.fg (A := A) ℓ] :=
  paired_single (fun B h => hℓ B (Cut.fg.inj h)) fun _ _ h => by cases h

private theorem paired_onBlock (y : Fin P.n) (st : NodeState A) (t : Time) (B : A.Blk) :
    Paired (onBlock y st t B).2 := by
  unfold onBlock
  split_ifs
  · exact paired_nil
  split
  · exact paired_fg fun _ h => by cases h
  · refine ⟨fun k B' hk => ?_, fun k ℓ B' hk hb => ?_⟩
    · rcases k with _ | _ | k <;>
        simp only [acCall, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem?_nil, Option.some.injEq, Cut.fg.injEq, FGLabel.block.injEq,
          and_true, reduceCtorEq] at hk
      subst hk
      exact ⟨_, rfl, rfl⟩
    · rcases k with _ | _ | k <;>
        simp only [acCall, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem?_nil, Option.some.injEq, Cut.ac.injEq, reduceCtorEq] at hk
      subst hk
      cases hb
      exact ⟨0, rfl, rfl⟩

/-- The cuts of a tick: the AC's tick, the proposal step, the FG update. -/
private theorem tick_cuts (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (x : Nat) :
    (exec proposer dg y st t (.tick x true)).2 = (tickStep proposer dg y st t x .acTick).2 ++
      (tickStep proposer dg y (tickStep proposer dg y st t x .acTick).1 t x .proposal).2 ++
      (tickStep proposer dg y
        (tickStep proposer dg y (tickStep proposer dg y st t x .acTick).1 t x .proposal).1
        t x .fgUpdate).2 :=
  by simp [exec, onTick, runSteps, tickSteps]

/-- The cuts of a tick that does not sign: the AC's tick and the proposal step. -/
private theorem tick_cuts_false (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (x : Nat) :
    (exec proposer dg y st t (.tick x false)).2 = (tickStep proposer dg y st t x .acTick).2 ++
      (tickStep proposer dg y (tickStep proposer dg y st t x .acTick).1 t x .proposal).2 :=
  by simp [exec, onTick, runSteps, tickSteps]

/-- The cuts of a tick that does not sign are a prefix of those of the signing tick. -/
private theorem tick_getElem_true (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool) {k : Nat} {c : Cut A}
    (h : (exec proposer dg y st t (.tick x fgDue)).2[k]? = some c) :
    (exec proposer dg y st t (.tick x true)).2[k]? = some c := by
  cases fgDue
  · rw [tick_cuts_false] at h
    rw [tick_cuts, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  · exact h

private theorem tick_mem_true (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool) {c : Cut A}
    (h : c ∈ (exec proposer dg y st t (.tick x fgDue)).2) :
    c ∈ (exec proposer dg y st t (.tick x true)).2 := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  exact List.mem_of_getElem? (tick_getElem_true proposer dg y st t x fgDue
    (List.getElem?_eq_getElem hk))

/-- A tick processes no attestation: the FG update's signing changes the record only, and the own
attestation is processed at its release, a group of its own. -/
theorem tick_no_attestation (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool) (a : FG.Att P.n) :
    Cut.fg (.attestation a) ∉ (exec proposer dg y st t (.tick x fgDue)).2 := by
  intro hm
  have hm' := tick_mem_true proposer dg y st t x fgDue hm
  rw [tick_cuts] at hm'
  rcases List.mem_append.mp hm' with hm' | hm'
  · rcases List.mem_append.mp hm' with hm | hm
    · simp [tickStep, acCall] at hm
    · simp only [tickStep] at hm
      split_ifs at hm
      · split at hm
        · simp [Node.acProposal] at hm
        · simp only [proposeBlock, onBlock] at hm
          split_ifs at hm
          · simp [Node.acProposal] at hm
          · split at hm <;> simp [Node.acProposal, acCall] at hm
      · simp at hm
  · simp only [tickStep, acToFG] at hm'
    split at hm'
    · simp at hm'
    · simp only [attest] at hm'
      split at hm' <;> simp at hm'
      all_goals split at hm' <;> simp at hm'

private theorem paired_tickStep (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (x : Nat) (s : TickStep) :
    Paired (tickStep proposer dg y st t x s).2 := by
  cases s with
  | acTick => exact paired_ac fun _ h => by cases h
  | proposal =>
    simp only [tickStep]
    split_ifs
    · split
      · exact paired_ac fun _ h => by cases h
      · exact (paired_ac fun _ h => by cases h).append (paired_onBlock y _ t _)
    · exact paired_nil
  | fgUpdate =>
    simp only [tickStep]
    split
    · exact paired_ac fun _ h => by cases h
    · refine (paired_ac (c := .toFG) fun _ h => by cases h).append ?_
      simp only [attest]
      split
      · exact paired_fg fun _ h => by cases h
      · exact paired_fg fun _ h => by cases h

private theorem paired_exec (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (e : Event A) : Paired (exec proposer dg y st t e).2 := by
  cases e with
  | tick x fgDue =>
    cases fgDue
    · rw [tick_cuts_false]
      exact (paired_tickStep proposer dg y st t x _).append (paired_tickStep proposer dg y _ t x _)
    · rw [tick_cuts]
      exact ((paired_tickStep proposer dg y st t x _).append
        (paired_tickStep proposer dg y _ t x _)).append (paired_tickStep proposer dg y _ t x _)
  | block B => exact paired_onBlock y st t B
  | message m => exact paired_ac fun _ h => by cases h
  | attestation a => exact paired_fg fun _ h => by cases h
  | restart => exact paired_ac fun _ h => by cases h

/-- The FG update signs at its second cut, after its `ac_to_fg`, which returned the source. -/
private theorem update_attest (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (x : Nat) {m : Nat} {C : A.Blk} {a : FG.Att P.n}
    (hm : (tickStep proposer dg y st t x .fgUpdate).2[m]? = some (.fg (.attest C (some a)))) :
    m = 1 ∧ (tickStep proposer dg y st t x .fgUpdate).2[0]? = some (.ac ⟨.toFG, frame st, []⟩) ∧
      (A.toFG st.ac (frame st) t).2 = some C := by
  simp only [tickStep, acToFG] at hm ⊢
  split at hm
  · rcases m with _ | m <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
        Option.some.injEq, reduceCtorEq] at hm
  rename_i C' hC'
  simp only [attest] at hm
  split at hm
  · rcases m with _ | _ | m <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
        Option.some.injEq, Cut.fg.injEq, FGLabel.attest.injEq, reduceCtorEq, and_false] at hm
  rcases m with _ | _ | m <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, Option.some.injEq, Cut.fg.injEq, FGLabel.attest.injEq,
      reduceCtorEq] at hm
  obtain ⟨rfl, -⟩ := hm
  exact ⟨rfl, rfl, hC'⟩

/-- A signing `fg_attest` cut follows the FG update's `ac_to_fg`, which returned its source. -/
private theorem attest_prev (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (e : Event A) {k : Nat} {C : A.Blk} {a : FG.Att P.n}
    (hk : (exec proposer dg y st t e).2[k]? = some (.fg (.attest C (some a)))) :
    ∃ k', k = k' + 1 ∧ ∃ st₁, CutChain y t st ((exec proposer dg y st t e).2.take k') st₁ ∧
      (exec proposer dg y st t e).2[k']? = some (.ac ⟨.toFG, frame st₁, []⟩) ∧
      (A.toFG st₁.ac (frame st₁) t).2 = some C := by
  obtain ⟨x, rfl⟩ : ∃ x, e = .tick x true :=
    signed_only_in_ticks proposer dg y st t e C a (List.mem_of_getElem? hk)
  rw [tick_cuts] at hk ⊢
  set l₁ := (tickStep proposer dg y st t x .acTick).2 with hl₁
  set r₂ := tickStep proposer dg y (tickStep proposer dg y st t x .acTick).1 t x .proposal
  have hch : CutChain y t st (l₁ ++ r₂.2) r₂.1 :=
    chain_append y (tickStep_chain proposer dg y st t x _) (tickStep_chain proposer dg y _ t x _)
  have hn : (l₁ ++ r₂.2).length ≤ k := by
    by_contra hlt
    rw [List.getElem?_append_left (by omega)] at hk
    rcases List.mem_append.1 (List.mem_of_getElem? hk) with hm | hm
    · simp [hl₁, tickStep, acCall] at hm
    · exact proposal_no_attest proposer dg y _ t x C _ hm
  rw [List.getElem?_append_right hn] at hk
  obtain ⟨hm, h0, hC⟩ := update_attest proposer dg y r₂.1 t x hk
  refine ⟨(l₁ ++ r₂.2).length, by omega, r₂.1, by rw [List.take_left' rfl]; exact hch, ?_, hC⟩
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  exact h0

/-- The FG cut of `on_block` is its first cut, of its block. -/
private theorem onBlock_block {y : Fin P.n} {st : NodeState A} {t : Time} {B' B : A.Blk}
    {acc : Bool} {k : Nat} (hk : (onBlock y st t B').2[k]? = some (.fg (.block B acc))) :
    k = 0 ∧ B' = B := by
  rcases Node.onBlock_cuts y st t B' with ⟨_, he⟩ | ⟨_, ⟨_, he⟩ | ⟨_, ℓ, _, _, he⟩⟩
  · simp [he] at hk
  · rw [he] at hk
    rcases k with _ | k <;> simp_all
  · rw [he] at hk
    rcases k with _ | _ | k <;> simp_all

/-- The FG update makes no block cut. -/
private theorem update_no_block (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (x : Nat) (B : A.Blk) (acc : Bool) :
    Cut.fg (.block B acc) ∉ (tickStep proposer dg y st t x .fgUpdate).2 := by
  simp only [tickStep]
  split
  · simp [acToFG]
  · simp only [attest, List.mem_cons, acToFG, reduceCtorEq, false_or]
    split <;> simp

/-- The block cut of the proposal step is its second, of the own proposal. -/
private theorem proposal_block (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (x : Nat) {B : A.Blk} {acc : Bool} {m : Nat}
    (hm : (tickStep proposer dg y st t x .proposal).2[m]? = some (.fg (.block B acc))) :
    m = 1 ∧ Proposes proposer y t ∧ ∃ d p, (acProposal st t).2.2 = some (d, p) ∧
      B = mkBlock dg y st.fg t x d.head p ∧
      (acc = true ↔ ∃ fg', st.fg.onBlock B = some fg') := by
  simp only [tickStep] at hm
  split_ifs at hm with hp
  · split at hm
    · rcases m with _ | m <;>
        simp only [Node.acProposal, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hm
    rename_i d p hdp
    rcases m with _ | m
    · simp only [Node.acProposal, List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq] at hm
    simp only [List.getElem?_cons_succ] at hm
    obtain ⟨rfl, rfl⟩ := onBlock_block (B' := mkBlock dg y _ t x d.head p) hm
    refine ⟨rfl, hp, d, p, hdp, rfl, ?_⟩
    simp only [proposeBlock, onBlock] at hm
    split_ifs at hm
    · simp at hm
    split at hm <;> simp at hm <;> rename_i h <;> subst hm
    · simp [Node.acProposal] at h ⊢
      rw [h]
      simp
    · simp only [Node.acProposal] at h ⊢
      simp [h]
  · simp at hm

/-- **The block cuts of a handler**: a delivery's first cut, or the own proposal's in a tick, at
its third cut. Kept for a downstream consumer. -/
theorem exec_block (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (e : Event A) {B : A.Blk} {acc : Bool} {k : Nat}
    (hk : (exec proposer dg y st t e).2[k]? = some (.fg (.block B acc))) :
    (e = .block B ∧ k = 0) ∨ (∃ x fgDue, e = .tick x fgDue ∧ k = 2 ∧ Proposes proposer y t ∧ ∃ d p,
      (acProposal (tickStep proposer dg y st t x .acTick).1 t).2.2 = some (d, p) ∧
      B = mkBlock dg y st.fg t x d.head p ∧ (acc = true ↔ ∃ fg', st.fg.onBlock B = some fg') ∧
      (∃ ℓ : ACLabel A, (exec proposer dg y st t e).2[0]? = some (.ac ℓ)) ∧
      ∃ ℓ : ACLabel A, (exec proposer dg y st t e).2[1]? = some (.ac ℓ)) := by
  cases e with
  | block B' =>
    obtain ⟨rfl, rfl⟩ := onBlock_block hk
    exact Or.inl ⟨rfl, rfl⟩
  | message m =>
    have he := event_of_mem_exec proposer dg y st t (.message m) (List.mem_of_getElem? hk)
    rcases he with he | ⟨_, _, he⟩ <;> cases he
  | attestation a => rcases k with _ | k <;> simp [exec, onAttestation] at hk
  | restart =>
    have he := event_of_mem_exec proposer dg y st t .restart (List.mem_of_getElem? hk)
    rcases he with he | ⟨_, _, he⟩ <;> cases he
  | tick x fgDue =>
    refine Or.inr ⟨x, fgDue, rfl, ?_⟩
    obtain ⟨rest, hcut, hrest⟩ : ∃ rest, (exec proposer dg y st t (.tick x fgDue)).2 =
        (tickStep proposer dg y st t x .acTick).2 ++
          (tickStep proposer dg y (tickStep proposer dg y st t x .acTick).1 t x .proposal).2 ++
          rest ∧ Cut.fg (.block B acc) ∉ rest := by
      cases fgDue
      · exact ⟨[], by rw [tick_cuts_false, List.append_nil], by simp⟩
      · exact ⟨_, tick_cuts proposer dg y st t x, update_no_block proposer dg y _ t x B acc⟩
    rw [hcut] at hk ⊢
    have hl₁ : (tickStep proposer dg y st t x .acTick).2.length = 1 := rfl
    have hn : (tickStep proposer dg y st t x .acTick).2.length +
        (tickStep proposer dg y (tickStep proposer dg y st t x .acTick).1 t x .proposal).2.length >
          k := by
      by_contra hle
      rw [List.getElem?_append_right (by simp only [List.length_append]; omega)] at hk
      exact hrest (List.mem_of_getElem? hk)
    rw [List.getElem?_append_left (by simp only [List.length_append]; omega)] at hk
    rcases k with _ | k
    · simp [tickStep, acCall] at hk
    rw [List.getElem?_append_right (by omega), hl₁, Nat.add_sub_cancel] at hk
    obtain ⟨rfl, hp, d, p, hdp, rfl, hacc⟩ := proposal_block proposer dg y _ t x hk
    refine ⟨rfl, hp, d, p, hdp, rfl, hacc, ⟨_, rfl⟩, ?_⟩
    rw [List.getElem?_append_left, List.getElem?_append_right (by rw [hl₁]), hl₁]
    · simp only [tickStep, hp, ↓reduceIte, Nat.sub_self]
      split <;> simp [Node.acProposal]
    · have := (List.getElem?_eq_some_iff.1 hk).1
      simp only [List.length_append]
      omega

/-- An AC message call is a message delivery. -/
private theorem exec_message (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (e : Event A) {ℓ : ACLabel A} {m : A.Msg}
    (h : Cut.ac ℓ ∈ (exec proposer dg y st t e).2) (hm : ℓ.call = .message m) :
    e = .message m := by
  simpa only [hm] using event_of_mem_exec proposer dg y st t e h

/-- An AC restart call is a restart event. -/
private theorem exec_restart (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (e : Event A) {ℓ : ACLabel A}
    (h : Cut.ac ℓ ∈ (exec proposer dg y st t e).2) (hm : ℓ.call = .restart) : e = .restart := by
  simpa only [hm] using event_of_mem_exec proposer dg y st t e h

/-- An `fg_attest` cut is in a tick. -/
private theorem exec_attest (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (e : Event A) {C : A.Blk} {s : Option (FG.Att P.n)}
    (h : Cut.fg (.attest C s) ∈ (exec proposer dg y st t e).2) : ∃ x, e = .tick x true := by
  obtain ⟨x, due, rfl⟩ := event_of_mem_exec proposer dg y st t e h
  cases due
  · exfalso
    rw [tick_cuts_false] at h
    rcases List.mem_append.1 h with h | h
    · simp [tickStep, acCall] at h
    · exact proposal_no_attest proposer dg y _ t x C s h
  · exact ⟨x, rfl⟩

/-- The FG update's `fg_attest` cut is its second. -/
private theorem update_attest_pos (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (x : Nat) {m : Nat} {C : A.Blk} {s : Option (FG.Att P.n)}
    (hm : (tickStep proposer dg y st t x .fgUpdate).2[m]? = some (.fg (.attest C s))) :
    m = 1 := by
  simp only [tickStep, acToFG] at hm
  split at hm
  · rcases m with _ | m <;> simp at hm
  simp only [attest] at hm
  split at hm
  · rcases m with _ | _ | m <;> simp at hm ⊢
  · rcases m with _ | _ | _ | m <;> simp at hm ⊢

/-- In a tick, the FG cuts before an `fg_attest` cut are the own proposal's. -/
private theorem tick_before_attest (dg : Digest (List (FG.Att P.n)) A.Payload) (y : Fin P.n)
    (st : NodeState A) (t : Time) (x : Nat) {m m₂ : Nat} {ℓ : FGLabel P A.Payload} {C : A.Blk}
    {s : Option (FG.Att P.n)} (hm : (exec proposer dg y st t (.tick x true)).2[m]? = some (.fg ℓ))
    (hm₂ : (exec proposer dg y st t (.tick x true)).2[m₂]? = some (.fg (.attest C s)))
    (hlt : m < m₂) :
    ∃ B acc, ℓ = .block B acc ∧ B.proposer = y ∧ P.slotTime B.slot = t := by
  rw [tick_cuts] at hm hm₂
  set l := (tickStep proposer dg y st t x .acTick).2 ++
    (tickStep proposer dg y (tickStep proposer dg y st t x .acTick).1 t x .proposal).2
  have hl : l.length ≤ m₂ := by
    by_contra hlt'
    rw [List.getElem?_append_left (by omega)] at hm₂
    rcases List.mem_append.1 (List.mem_of_getElem? hm₂) with h | h
    · simp [tickStep, acCall] at h
    · exact proposal_no_attest proposer dg y _ t x C s h
  rw [List.getElem?_append_right hl] at hm₂
  -- the FG update signs at its second cut
  have h₂ := update_attest_pos proposer dg y _ t x hm₂
  rcases lt_trichotomy m l.length with hml | hml | hml
  · rw [List.getElem?_append_left hml] at hm
    rcases m with _ | m
    · simp [l, tickStep, acCall] at hm
    rw [List.getElem?_append_right (by simp [tickStep]), show (m + 1 -
      (tickStep proposer dg y st t x .acTick).2.length) = m by simp [tickStep]] at hm
    simp only [tickStep] at hm
    split_ifs at hm with hp
    · split at hm
      · rcases m with _ | m <;>
          simp only [Node.acProposal, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hm
      rename_i d p _
      rcases m with _ | m
      · simp only [Node.acProposal, List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq]
          at hm
      simp only [List.getElem?_cons_succ, proposeBlock, onBlock] at hm
      split_ifs at hm
      · simp at hm
      split at hm <;> rcases m with _ | _ | m <;>
        simp only [acCall, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.getElem?_nil, Option.some.injEq, Cut.fg.injEq, reduceCtorEq] at hm
      all_goals
        subst hm
        exact ⟨_, _, rfl, rfl, hp.2.1.symm⟩
    · simp at hm
  · subst hml
    rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hm
    simp only [tickStep] at hm
    split at hm <;> simp [acToFG] at hm
  · omega

variable {proposer} {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Set (Fin P.n)}
  {sg : A.Msg → Fin P.n} {tr : RunTrace A} {ini : Fin P.n → A.State}

/-! ### In the run -/

/-- Accepted FG blocks and their AC notifications are adjacent within an engine event.
This permits admission cuts and recursively concatenated handlers elsewhere in the group. -/
structure EventPairing (labels : RunTrace.EventLabels A) : Prop where
  accept_next : ∀ y j t e k B, (labels y j t e)[k]? = some (.fg (.block B true)) →
    ∃ ℓ : ACLabel A, (labels y j t e)[k + 1]? = some (.ac ℓ) ∧ ℓ.call = .block B
  block_prev : ∀ y j t e k (ℓ : ACLabel A) B,
    (labels y j t e)[k]? = some (.ac ℓ) → ℓ.call = .block B →
    ∃ k', k = k' + 1 ∧ (labels y j t e)[k']? = some (.fg (.block B true))

/-- Stock handler groups satisfy the engine-event adjacency contract. -/
theorem stock_eventPairing : EventPairing (tr.stockLabels proposer dg) where
  accept_next y j t e := (paired_exec proposer dg y (tr.state y j) t e).1
  block_prev y j t e := (paired_exec proposer dg y (tr.state y j) t e).2

/-- Extract the calendar-relevant AC calls without discarding their multiplicity or order. -/
def calendarCalls (cs : List (Cut A)) : List Bool :=
  cs.filterMap fun c => match c with
    | .ac ℓ => match ℓ.call with
      | .tick => some false
      | .toFG => some true
      | _ => none
    | .fg _ => none

/-- Read-back retaining calendar-call multiplicity and order. -/
theorem calendarCalls_eq (cs : List (Cut A)) : calendarCalls cs =
    cs.filterMap (fun c => match c with
      | .ac ℓ => match ℓ.call with
        | .tick => some false
        | .toFG => some true
        | _ => none
      | .fg _ => none) := by rfl

/-- Membership identifies an actual calendar-relevant AC label. -/
theorem calendarCalls_mem (cs : List (Cut A)) (due : Bool) :
    due ∈ calendarCalls cs ↔ ∃ ℓ : ACLabel A,
      .ac ℓ ∈ cs ∧ ℓ.call = (if due then .toFG else .tick) := by
  rw [calendarCalls, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, he⟩
    cases c with
    | fg ℓ => cases he
    | ac ℓ =>
      refine ⟨ℓ, hc, ?_⟩
      cases h : ℓ.call <;> simp only [h] at he <;> cases he <;> rfl
  · rintro ⟨ℓ, hc, hℓ⟩
    refine ⟨.ac ℓ, hc, ?_⟩
    dsimp only
    cases due <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hℓ <;> rw [hℓ]

/-- A tick group has exactly one AC tick, followed by one source update iff it is due.
Admission and recursive receipt cuts may occur elsewhere in the whole engine-event group. -/
def TickCalendar (labels : RunTrace.EventLabels A) : Prop :=
  ∀ y j t x due, calendarCalls (labels y j t (.tick x due)) =
    [false] ++ if due then [true] else []

theorem tickCalendar_iff (labels : RunTrace.EventLabels A) : TickCalendar labels ↔
    ∀ y j t x due, calendarCalls (labels y j t (.tick x due)) =
      [false] ++ if due then [true] else [] := by
  exact Iff.rfl

/-- Stock tick handlers have precisely the calendar calls of their due flag. -/
theorem stock_tickCalendar : TickCalendar (tr.stockLabels proposer dg) := by
  intro y j t x due
  obtain ⟨ℓ, pc, uc, hℓ, hcs, hpc, huc⟩ :=
    tick_order proposer dg y (tr.state y j) t x due
  change calendarCalls (onTick proposer dg y (tr.state y j) t x due).2 = _
  rw [hcs]
  have hp : calendarCalls pc = [] := by
    rcases hpc with ⟨-, rfl⟩ | ⟨-, ℓp, hℓp, hpc⟩
    · rfl
    · rcases hpc with rfl | ⟨B, -, -, rfl | ⟨ℓb, hℓb, rfl⟩⟩ <;>
        simp [calendarCalls, *]
  have hu : calendarCalls uc = if due then [true] else [] := by
    cases due <;> simp only [Bool.false_eq_true, ite_false, ite_true] at huc ⊢
    · subst huc; rfl
    · obtain ⟨ℓu, hℓu, huc⟩ := huc
      rcases huc with rfl | ⟨C, rfl⟩ | ⟨C, a, rfl⟩ <;>
        simp [calendarCalls, hℓu]
  change calendarCalls (Cut.ac ℓ :: (pc ++ uc)) = _
  simp only [calendarCalls, List.filterMap_cons, List.filterMap_append, hℓ] at hp hu ⊢
  rw [hp, hu]
  rfl

/-- A cut of a supplied event is located by its local offset, independently of its handler. -/
theorem call_in_groupWith {law : OnBlockLaw P A.Payload} {labels : RunTrace.EventLabels A}
    {ownOrigin : Fin P.n → Nat → A.Blk → Prop}
    (h : Node.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    {y : Fin P.n} (hy : y ∈ H) {i : Nat} {c : Cut A} (hc : tr.CallAt y i c) :
    ∃ j e k, tr.GroupAtWith labels y j (tr.time i) e ∧ i = j + k ∧
      (labels y j (tr.time i) e)[k]? = some c := by
  obtain ⟨j, e, hg, hji, hij⟩ := h.grouped y hy i c hc
  refine ⟨j, e, i - j, hg, by omega, ?_⟩
  have hl := (hg.2.1 (i - j) (by omega)).2.2.2.2
  rw [Nat.add_sub_cancel' hji, hc.2] at hl
  rw [List.getElem?_eq_getElem (by omega), Option.some.inj hl]

/-- The supplied label at an offset is the trace call at that offset. -/
theorem group_cutWith {labels : RunTrace.EventLabels A} {y : Fin P.n} {j : Nat}
    {t : Time} {e : Event A} (hg : tr.GroupAtWith labels y j t e)
    {k : Nat} {c : Cut A} (hk : (labels y j t e)[k]? = some c) :
    tr.CallAt y (j + k) c ∧ tr.time (j + k) = t := by
  obtain ⟨hk', hc⟩ := List.getElem?_eq_some_iff.1 hk
  obtain ⟨hn, ht, -, -, hl⟩ := hg.2.1 k hk'
  exact ⟨⟨hn, hl.trans (congrArg some hc)⟩, ht⟩

/-- A signing engine-event tick contains its actual source-update call, with no fixed offset. -/
theorem toFG_call_of_signing_tickWith {labels : RunTrace.EventLabels A}
    (hcal : TickCalendar labels) {y : Fin P.n} {j : Nat} {t : Time} {x : Nat}
    (hg : tr.GroupAtWith labels y j t (.tick x true)) :
    ∃ k ℓ, tr.projAC.CallAt y (j + k) ℓ ∧ ℓ.call = .toFG ∧ tr.time (j + k) = t := by
  have hm : true ∈ calendarCalls (labels y j t (.tick x true)) := by
    rw [hcal y j t x true]
    simp
  obtain ⟨ℓ, hm, hℓ⟩ := (calendarCalls_mem _ true).mp hm
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem hm
  obtain ⟨hc, ht⟩ := group_cutWith hg ((List.getElem?_eq_some_iff).mpr ⟨hk, he⟩)
  exact ⟨k, ℓ, projAC_callAt.mpr hc, hℓ, ht⟩

/-- Accepted-block adjacency depends on event pairing, not on stock handler offsets. -/
theorem accept_nextWith {law : OnBlockLaw P A.Payload} {labels : RunTrace.EventLabels A}
    {ownOrigin : Fin P.n → Nat → A.Blk → Prop}
    (hp : EventPairing labels) (h : Node.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    {y : Fin P.n} (hy : y ∈ H) {i : Nat} {B : A.Blk}
    (hc : tr.CallAt y i (.fg (.block B true))) :
    ∃ ℓ : ACLabel A, tr.CallAt y (i + 1) (.ac ℓ) ∧ ℓ.call = .block B ∧
      tr.time (i + 1) = tr.time i := by
  obtain ⟨j, e, k, hg, rfl, hk⟩ := call_in_groupWith h hy hc
  obtain ⟨ℓ, hk', hb⟩ := hp.accept_next y j _ e k B hk
  obtain ⟨hc', ht⟩ := group_cutWith hg hk'
  exact ⟨ℓ, hc', hb, ht⟩

/-- Every AC block notification has the immediately preceding accepted-block cut. -/
theorem acBlock_prevWith {law : OnBlockLaw P A.Payload} {labels : RunTrace.EventLabels A}
    {ownOrigin : Fin P.n → Nat → A.Blk → Prop}
    (hp : EventPairing labels) (h : Node.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    {y : Fin P.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel A} {B : A.Blk}
    (hc : tr.CallAt y i (.ac ℓ)) (hb : ℓ.call = .block B) :
    ∃ i', i = i' + 1 ∧ tr.CallAt y i' (.fg (.block B true)) ∧ tr.time i' = tr.time i := by
  obtain ⟨j, e, k, hg, rfl, hk⟩ := call_in_groupWith h hy hc
  obtain ⟨k', rfl, hk'⟩ := hp.block_prev y j _ e k ℓ B hk hb
  obtain ⟨hc', ht⟩ := group_cutWith hg hk'
  exact ⟨j + k', rfl, hc', ht⟩

/-- A cut of an honest node is the cut of its group's handler at its offset. -/
theorem call_in_group (h : Node.LocalRun proposer dg H sg tr ini) {y : Fin P.n} (hy : y ∈ H)
    {i : Nat} {c : Cut A} (hc : tr.CallAt y i c) :
    ∃ j e k, tr.GroupAt proposer dg y j (tr.time i) e ∧ i = j + k ∧
      (exec proposer dg y (tr.state y j) (tr.time i) e).2[k]? = some c :=
  call_in_groupWith h hy hc

/-- The cut at offset `k` of a group. -/
theorem group_cut {y : Fin P.n} {j : Nat} {t : Time} {e : Event A}
    (hg : tr.GroupAt proposer dg y j t e) {k : Nat} {c : Cut A}
    (hk : (exec proposer dg y (tr.state y j) t e).2[k]? = some c) :
    tr.CallAt y (j + k) c ∧ tr.time (j + k) = t := by
  obtain ⟨hk', hc⟩ := List.getElem?_eq_some_iff.1 hk
  obtain ⟨hn, ht, -, -, hl⟩ := hg.2.1 k hk'
  exact ⟨⟨hn, hl.trans (congrArg some hc)⟩, ht⟩

/-- **An accepted block's FG cut is followed by the AC cut of that block.** -/
theorem accept_next (h : Node.LocalRun proposer dg H sg tr ini) {y : Fin P.n} (hy : y ∈ H)
    {i : Nat} {B : A.Blk} (hc : tr.CallAt y i (.fg (.block B true))) :
    ∃ ℓ : ACLabel A, tr.CallAt y (i + 1) (.ac ℓ) ∧ ℓ.call = .block B ∧
      tr.time (i + 1) = tr.time i := by
  obtain ⟨j, e, k, hg, rfl, hk⟩ := call_in_group h hy hc
  obtain ⟨ℓ, hk', hb⟩ := (paired_exec proposer dg y _ _ e).1 k B hk
  obtain ⟨hc', ht⟩ := group_cut hg hk'
  exact ⟨ℓ, hc', hb, ht⟩

/-- **An AC block call follows the FG cut that accepts the block.** -/
theorem acBlock_prev (h : Node.LocalRun proposer dg H sg tr ini) {y : Fin P.n} (hy : y ∈ H)
    {i : Nat} {ℓ : ACLabel A} {B : A.Blk} (hc : tr.CallAt y i (.ac ℓ))
    (hb : ℓ.call = .block B) :
    ∃ i', i = i' + 1 ∧ tr.CallAt y i' (.fg (.block B true)) ∧ tr.time i' = tr.time i := by
  obtain ⟨j, e, k, hg, rfl, hk⟩ := call_in_group h hy hc
  obtain ⟨k', rfl, hk'⟩ := (paired_exec proposer dg y _ _ e).2 k ℓ B hk hb
  obtain ⟨hc', ht⟩ := group_cut hg hk'
  exact ⟨j + k', rfl, hc', ht⟩

/-- **An honest signing `fg_attest(C)` is the FG update's**: the cut before is the node's
`ac_to_fg` at the same time, which returned `C`, and the FG state is the same at both. -/
theorem attest_source (h : Node.LocalRun proposer dg H sg tr ini) {y : Fin P.n} (hy : y ∈ H)
    {j : Nat} {C : A.Blk} {a : FG.Att P.n} (hc : tr.CallAt y j (.fg (.attest C (some a)))) :
    ∃ j', j = j' + 1 ∧ ∃ ℓ : ACLabel A, tr.CallAt y j' (.ac ℓ) ∧ ℓ.call = .toFG ∧
      tr.time j' = tr.time j ∧ (A.toFG (tr.state y j').ac ℓ.frame (tr.time j')).2 = some C ∧
      (tr.state y j).fg = (tr.state y j').fg := by
  obtain ⟨j₀, e, k, hg, rfl, hk⟩ := call_in_group h hy hc
  obtain ⟨k', rfl, st₁, hch, hk', hC⟩ := attest_prev proposer dg y _ _ e hk
  have hlen := (List.getElem?_eq_some_iff.1 hk').1
  have hst : tr.state y (j₀ + k') = st₁ := by
    have := cutChain_run h hy hch j₀ rfl fun m hm => by
      rw [List.length_take] at hm
      obtain ⟨hn, ht, -, -, hl⟩ := hg.2.1 m (by omega)
      exact ⟨hn, ht, by rw [hl, List.getElem_take]⟩
    rwa [List.length_take, min_eq_left hlen.le] at this
  obtain ⟨hc', ht⟩ := group_cut hg hk'
  refine ⟨j₀ + k', by omega, _, hc', rfl, ht, by rw [hst, ht]; exact hC, ?_⟩
  rw [show j₀ + (k' + 1) = j₀ + k' + 1 by omega, tr.state_succ_of_call hc']
  exact (h.cutLaw y hy _ _ hc').2.2.1

/-- Signing sources refer to the actual preceding AC call, independently of event offsets. -/
def AttestSources (H : Set (Fin P.n)) (tr : RunTrace A) : Prop :=
  ∀ y ∈ H, ∀ j C a, tr.CallAt y j (.fg (.attest C (some a))) →
    ∃ j', j = j' + 1 ∧ ∃ ℓ : ACLabel A, tr.CallAt y j' (.ac ℓ) ∧ ℓ.call = .toFG ∧
      tr.time j' = tr.time j ∧ (A.toFG (tr.state y j').ac ℓ.frame (tr.time j')).2 = some C ∧
      (tr.state y j).fg = (tr.state y j').fg

/-- Read-back of the actual-cut signing supplier. -/
theorem attestSources_iff : AttestSources H tr ↔
    ∀ y ∈ H, ∀ j C a, tr.CallAt y j (.fg (.attest C (some a))) →
      ∃ j', j = j' + 1 ∧ ∃ ℓ : ACLabel A, tr.CallAt y j' (.ac ℓ) ∧ ℓ.call = .toFG ∧
        tr.time j' = tr.time j ∧ (A.toFG (tr.state y j').ac ℓ.frame (tr.time j')).2 = some C ∧
        (tr.state y j).fg = (tr.state y j').fg := by rfl

/-- Stock handler execution supplies the actual-cut signing source. -/
theorem stock_attestSources (h : Node.LocalRun proposer dg H sg tr ini) :
    AttestSources H tr :=
  fun _ hy _ _ _ hc => attest_source h hy hc

/-- An abstract run obtains signing provenance from its actual-cut supplier. -/
theorem attest_sourceWith (hs : AttestSources H tr) {y : Fin P.n} (hy : y ∈ H)
    {j : Nat} {C : A.Blk} {a : FG.Att P.n} (hc : tr.CallAt y j (.fg (.attest C (some a)))) :
    ∃ j', j = j' + 1 ∧ ∃ ℓ : ACLabel A, tr.CallAt y j' (.ac ℓ) ∧ ℓ.call = .toFG ∧
      tr.time j' = tr.time j ∧ (A.toFG (tr.state y j').ac ℓ.frame (tr.time j')).2 = some C ∧
      (tr.state y j).fg = (tr.state y j').fg :=
  hs y hy j C a hc

/-- **A block call is a delivery, or the own proposal in a tick** at its third cut, after two
AC cuts, so at the FG state before the tick. -/
theorem blockCall_cases (h : Node.LocalRun proposer dg H sg tr ini) {y : Fin P.n} (hy : y ∈ H)
    {i : Nat} {B : A.Blk} {acc : Bool} (hc : tr.CallAt y i (.fg (.block B acc))) :
    tr.GroupAt proposer dg y i (tr.time i) (.block B) ∨
    ∃ j x fgDue, i = j + 2 ∧ tr.GroupAt proposer dg y j (tr.time i) (.tick x fgDue) ∧
      Proposes proposer y (tr.time i) ∧ ∃ d p,
      (acProposal (tickStep proposer dg y (tr.state y j) (tr.time i) x .acTick).1 (tr.time i)).2.2 =
        some (d, p) ∧
      B = mkBlock dg y (tr.state y j).fg (tr.time i) x d.head p ∧
      (acc = true ↔ ∃ fg', (tr.state y j).fg.onBlock B = some fg') ∧
      (∃ ℓ : ACLabel A, tr.CallAt y j (.ac ℓ)) ∧ (∃ ℓ : ACLabel A, tr.CallAt y (j + 1) (.ac ℓ)) ∧
      (tr.state y i).fg = (tr.state y j).fg := by
  obtain ⟨j, e, k, hg, rfl, hk⟩ := call_in_group h hy hc
  rcases exec_block proposer dg y _ _ e hk with ⟨rfl, rfl⟩ | ⟨x, fgDue, rfl, rfl, hp, d, p, hdp, hB,
    hacc, ⟨ℓ₀, h₀⟩, ℓ₁, h₁⟩
  · exact Or.inl hg
  have c₀ := (group_cut hg h₀).1
  have c₁ := (group_cut hg h₁).1
  rw [Nat.add_zero] at c₀
  refine Or.inr ⟨j, x, fgDue, rfl, hg, hp, d, p, hdp, hB, hacc, ⟨_, c₀⟩, ⟨_, c₁⟩, ?_⟩
  rw [show j + 2 = j + 1 + 1 by omega, tr.state_succ_of_call c₁, (h.cutLaw y hy _ _ c₁).2.2.1,
    tr.state_succ_of_call c₀, (h.cutLaw y hy _ _ c₀).2.2.1]

/-- **An AC message call is in the delivery of that message.** -/
theorem msgCall_group (h : Node.LocalRun proposer dg H sg tr ini) {y : Fin P.n} (hy : y ∈ H)
    {i : Nat} {ℓ : ACLabel A} {m : A.Msg} (hc : tr.CallAt y i (.ac ℓ))
    (hm : ℓ.call = .message m) :
    ∃ j, tr.GroupAt proposer dg y j (tr.time i) (.message m) := by
  obtain ⟨j, e, k, hg, -, hk⟩ := call_in_group h hy hc
  obtain rfl := exec_message proposer dg y _ _ e (List.mem_of_getElem? hk) hm
  exact ⟨j, hg⟩

/-- **An `fg_attest` call is in a tick.** -/
theorem attestCall_tick (h : Node.LocalRun proposer dg H sg tr ini) {y : Fin P.n} (hy : y ∈ H)
    {i : Nat} {C : A.Blk} {s : Option (FG.Att P.n)} (hc : tr.CallAt y i (.fg (.attest C s))) :
    ∃ j, j ≤ i ∧ tr.TickAt proposer dg y j (tr.time i) := by
  obtain ⟨j, e, k, hg, rfl, hk⟩ := call_in_group h hy hc
  obtain ⟨x, rfl⟩ := exec_attest proposer dg y _ _ e (List.mem_of_getElem? hk)
  exact ⟨j, by omega, x, true, hg⟩

/-- **Before the tick of a time, a node's cuts at that time are restarts.** -/
theorem before_tick (h : Node.LocalRun proposer dg H sg tr ini) {y : Fin P.n} (hy : y ∈ H)
    {j k : Nat}
    {t : Time} {c : Cut A} (hg : tr.TickAt proposer dg y j t) (hc : tr.CallAt y k c) (hk : k < j)
    (ht : tr.time k = t) : ∃ ℓ : ACLabel A, c = .ac ℓ ∧ ℓ.call = .restart := by
  obtain ⟨j', e, m, hg', rfl, hm⟩ := call_in_group h hy hc
  obtain ⟨x, f, hg⟩ := hg
  rw [ht] at hg' hm
  have hph := h.phase_order y hy y hy j' j t e (.tick x f) hg' hg (by omega) (.inl rfl)
  cases e with
  | tick x' f' => exact absurd (h.tick_unique y hy j' j t ⟨x', f', hg'⟩ ⟨x, f, hg⟩) (by omega)
  | restart =>
    rcases m with _ | m <;> simp [exec, restart, acCall] at hm
    exact ⟨_, hm.symm, rfl⟩
  | _ => simp [Event.phase] at hph

/-- **The FG cuts of a node at the time of its `fg_attest` and before it are its own
proposal's** (the tick's proposal step). -/
theorem fg_before_attest (h : Node.LocalRun proposer dg H sg tr ini) {y : Fin P.n}
    (hy : y ∈ H) {i j : Nat}
    {ℓ : FGLabel P A.Payload} {C : A.Blk} {s : Option (FG.Att P.n)}
    (hc : tr.CallAt y j (.fg (.attest C s))) (hi : tr.CallAt y i (.fg ℓ)) (hij : i < j)
    (ht : tr.time i = tr.time j) :
    ∃ B acc, ℓ = .block B acc ∧ B.proposer = y ∧ P.slotTime B.slot = tr.time j := by
  obtain ⟨j₀, e, k₂, hg, rfl, hk₂⟩ := call_in_group h hy hc
  obtain ⟨x, rfl⟩ := exec_attest proposer dg y _ _ e (List.mem_of_getElem? hk₂)
  by_cases hlt : i < j₀
  · obtain ⟨ℓ', he, -⟩ := before_tick h hy ⟨x, true, hg⟩ hi hlt ht
    cases he
  have hlen := (List.getElem?_eq_some_iff.1 hk₂).1
  obtain ⟨hn, -, -, -, hl⟩ := hg.2.1 (i - j₀) (by omega)
  rw [Nat.add_sub_cancel' (not_lt.1 hlt), hi.2] at hl
  exact tick_before_attest proposer dg y _ _ x (m := i - j₀)
    (by rw [List.getElem?_eq_getElem (by omega), ← hl]) hk₂ (by omega)

/-- **A call that is not a restart is in a group of a tick or a delivery.** -/
theorem group_not_restart (h : Node.LocalRun proposer dg H sg tr ini) {y : Fin P.n}
    (hy : y ∈ H) {i : Nat}
    (hc : tr.IsCall y i) (hnr : ¬ tr.RestartAt y i) :
    ∃ j e, j ≤ i ∧ tr.GroupAt proposer dg y j (tr.time i) e ∧ 0 < e.phase := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨j, e, k, hg, rfl, hk⟩ := call_in_group h hy hc
  refine ⟨j, e, by omega, hg, ?_⟩
  cases e with
  | restart =>
    rcases k with _ | k <;> simp [exec, restart, acCall] at hk
    exact absurd ⟨_, by rw [← hk] at hc; exact hc, rfl⟩ hnr
  | _ => simp [Event.phase]

/-- **A restart call is a restart group of its own.** -/
theorem restartCall_group (h : Node.LocalRun proposer dg H sg tr ini) {y : Fin P.n}
    (hy : y ∈ H) {k : Nat}
    (hk : tr.RestartAt y k) : tr.GroupAt proposer dg y k (tr.time k) .restart := by
  obtain ⟨ℓ, hc, hr⟩ := hk
  obtain ⟨j, e, m, hg, rfl, hm⟩ := call_in_group h hy hc
  obtain rfl := exec_restart proposer dg y _ _ e (List.mem_of_getElem? hm) hr
  rcases m with _ | m
  · exact hg
  · simp [exec, restart, acCall] at hm

end Consensus.Goldilocks.Compose

end
