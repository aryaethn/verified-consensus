import ConsensusLeanTest.Goldilocks.AC.DeclaredVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Resolution

namespace Consensus.Goldilocks.AC.Test.DeclaredVotes

/-- Arbitrary frames can put a slot-1 declaration in a slot-3 proposal. -/
theorem false_without_slot : ∃ (A : ACState sp3.n) (Φ : Frm sp3.n Unit) (v : Vote sp3.n),
    v ∈ (mergedVoteView sp3 A Φ 3).votes ∧
    ¬ (v ∈ A.pool 2 ∨ v.val ∈ equivocators {w | w ∈ A.pool 2}) := by
  let B := { prop 3 ([a], []) with slot := 3 }
  refine ⟨st [] [a], frm [B], a, Or.inr ⟨B, mem_frm (by simp), rfl, List.mem_cons_self,
    (shouldCount_st rfl).2 (Or.inl (by simp))⟩, ?_⟩
  simp [st, equivocators]

#print axioms validated_consumers
#print axioms false_without_slot

end Consensus.Goldilocks.AC.Test.DeclaredVotes
