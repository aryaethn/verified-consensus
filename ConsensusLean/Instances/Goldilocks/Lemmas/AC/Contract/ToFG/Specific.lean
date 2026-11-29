module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Actions

public section

/-! # The Goldilocks source query's join gate -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

open Classical in
/-- Goldilocks returns the selected source only after joining. -/
theorem acToFG_result (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    (acToFG sp A Φ t).2 = if ¬ joined sp A t then none else fgSource sp A Φ t := by
  change (if ¬ joined sp A t then (A, none) else (A, fgSource sp A Φ t)).2 = _
  split <;> rfl

end Consensus.Goldilocks.AC

end
