module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Cuts
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Model

public section

/-! # Observable cuts of the node tick pipeline

The tick starts with the AC tick, proposes before updating FG, and obtains every block's
attestations from its initial pool. The step decomposition is private to these proofs. -/

namespace Consensus.Goldilocks.Compose

open Node

variable {P : Params} {A : NodeAC P} (proposer : Nat → Fin P.n)
  (dg : Digest (List (FG.Att P.n)) A.Payload) (self : Fin P.n)

/-- The tick's cuts are the AC tick, the proposal, then the FG update when due. -/
theorem onTick_cuts (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool) :
    (onTick proposer dg self st t x fgDue).2 =
      (tickStep proposer dg self st t x .acTick).2 ++
        (tickStep proposer dg self
          (tickStep proposer dg self st t x .acTick).1 t x .proposal).2 ++
          (if fgDue then (tickStep proposer dg self (tickStep proposer dg self
            (tickStep proposer dg self st t x .acTick).1
            t x .proposal).1 t x .fgUpdate).2 else []) := by
  cases fgDue <;> simp [onTick, runSteps, tickSteps]

private theorem onTick_eq (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool) :
    (onTick proposer dg self st t x fgDue).2 =
      (acCall self st t .tick).2 ::
        ((tickStep proposer dg self (acCall self st t .tick).1 t x .proposal).2 ++
          if fgDue then (tickStep proposer dg self
            (tickStep proposer dg self (acCall self st t .tick).1 t x .proposal).1
              t x .fgUpdate).2 else []) := by
  rw [onTick_cuts]
  rfl

/-- The first cut is the actual AC tick label, including its frame and emissions. -/
theorem onTick_getElem_zero (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool) :
    (onTick proposer dg self st t x fgDue).2[0]? = some (acCall self st t .tick).2 := by
  rw [onTick_eq]; rfl

/-- A proposer calls the AC proposal immediately after the AC tick. -/
theorem onTick_getElem_one_of_proposes (st : NodeState A) (t : Time) (x : Nat)
    (fgDue : Bool) (h : Proposes proposer self t) :
    (onTick proposer dg self st t x fgDue).2[1]? =
      some (Node.acProposal (acCall self st t .tick).1 t).2.1 := by
  rw [onTick_eq]
  simp only [tickStep, h, ↓reduceIte]
  split <;> rfl

/-- A node with no proposal duty leaves the state unchanged and emits no proposal cuts. -/
theorem tickStep_proposal_of_not_proposes (st : NodeState A) (t : Time) (x : Nat)
    (h : ¬ Proposes proposer self t) :
    tickStep proposer dg self st t x .proposal = (st, []) := by
  simp [tickStep, h]

/-- The update's attestation cut records exactly the AC source and FG signing result. -/
theorem fgUpdate_attest_mem_iff (st : NodeState A) (t : Time) (x : Nat)
    (C : A.Blk) (s : Option (FG.Att P.n)) :
    Cut.fg (.attest C s) ∈ (tickStep proposer dg self st t x .fgUpdate).2 ↔
      (acToFG st t).2.2 = some C ∧
        s = ((acToFG st t).1.fg.attest (acToFG st t).1.record self C).map Prod.fst := by
  simp only [tickStep]
  split
  · rename_i h
    simp [acToFG] at h ⊢
    rw [h]; simp
  · rename_i C' h
    simp only [attest]
    split <;> simp_all [acToFG] <;>
      constructor <;> rintro ⟨rfl, hs⟩ <;> simp_all

/-- FG updating signs but does not change the FG store. -/
theorem fgUpdate_fg (st : NodeState A) (t : Time) (x : Nat) :
    (tickStep proposer dg self st t x .fgUpdate).1.fg = st.fg := by
  simp only [tickStep]
  split
  · rfl
  · simp only [attest]; split <;> rfl

/-- The FG update cannot process a block. -/
theorem fgUpdate_no_block (st : NodeState A) (t : Time) (x : Nat) (B : A.Blk) (acc : Bool) :
    Cut.fg (.block B acc) ∉ (tickStep proposer dg self st t x .fgUpdate).2 := by
  simp only [tickStep]
  split
  · simp [acToFG]
  · simp only [attest]; split <;> simp [acToFG]

/-- Every block cut of a tick belongs to its proposal duty, after the AC tick. -/
theorem onTick_block_mem (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool)
    (B : A.Blk) (acc : Bool) :
    Cut.fg (.block B acc) ∈ (onTick proposer dg self st t x fgDue).2 ↔
      Cut.fg (.block B acc) ∈
        (tickStep proposer dg self (acCall self st t .tick).1 t x .proposal).2 := by
  rw [onTick_eq]
  cases fgDue <;> simp [acCall, fgUpdate_no_block]

/-- A tick's blocks carry only attestations from the pool at the start of the tick. -/
theorem onTick_block_payload (st : NodeState A) (t : Time) (x : Nat) (fgDue : Bool)
    {B : A.Blk} {acc : Bool}
    (h : Cut.fg (.block B acc) ∈ (onTick proposer dg self st t x fgDue).2) :
    ∀ a ∈ B.fgPayload, a ∈ st.fg.atts := by
  rw [onTick_block_mem] at h
  simp only [tickStep] at h
  split_ifs at h
  · split at h
    · simp [Node.acProposal] at h
    · simp only [Node.acProposal, List.mem_cons, reduceCtorEq, false_or,
        proposeBlock] at h
      simp only [onBlock] at h
      split_ifs at h
      · simp at h
      · split at h <;> simp [acCall] at h <;> obtain ⟨rfl, _⟩ := h <;>
          exact fun a ha => (List.mem_filter.mp ha).1
  · simp at h

/-- The tick group's first cut is its AC tick, at the group's time. -/
theorem tick_first_cut {tr : RunTrace A} {j : Nat} {t : Time} {x : Nat} {fgDue : Bool}
    (hg : tr.GroupAt proposer dg self j t (.tick x fgDue)) :
    ∃ ℓ, ℓ.call = .tick ∧ tr.CallAt self j (.ac ℓ) ∧ tr.time j = t := by
  have hz := onTick_getElem_zero proposer dg self (tr.state self j) t x fgDue
  have hl := List.getElem?_eq_some_iff.mp hz
  obtain ⟨hn, ht, -, -, hc⟩ := hg.2.1 0 hl.1
  have hc' : tr.label j = some (acCall self (tr.state self j) t .tick).2 := by
    simpa only [Nat.add_zero] using hc.trans (congrArg some hl.2)
  exact ⟨_, rfl, ⟨by simpa only [Nat.add_zero] using hn, hc'⟩,
    by simpa only [Nat.add_zero] using ht⟩

end Consensus.Goldilocks.Compose

end
