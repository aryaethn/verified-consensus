module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.State

public section

/-! # Natural-slot access to AC pools -/

namespace Consensus.Goldilocks.AC

/-- At a natural slot, the signed pool view is the ordinary pool. -/
@[simp] theorem ACState.poolAt_natCast {n : Nat} (A : ACState n) (k : Nat) :
    A.poolAt (k : Int) = A.pool k := by
  simp [ACState.poolAt]

end Consensus.Goldilocks.AC

end
