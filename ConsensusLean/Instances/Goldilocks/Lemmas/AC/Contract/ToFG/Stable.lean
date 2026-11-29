module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Actions

public section

/-! # Stable laws of the AC source query -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-- Querying a source for FG does not write the AC state. -/
theorem acToFG_state (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (acToFG sp A Φ t).1 = A := by
  classical
  change (if ¬ joined sp A t then (A, none) else (A, fgSource sp A Φ t)).1 = A
  split <;> rfl

end Consensus.Goldilocks.AC

end
