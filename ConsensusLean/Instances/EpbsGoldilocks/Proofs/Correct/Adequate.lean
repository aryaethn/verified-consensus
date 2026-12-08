module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Correct
import ConsensusLean.Lemmas.Model.Adequate

public section

namespace Consensus.EpbsGoldilocks.Correct

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- Admission, covering executions and prefix closure for the direct ePBS system. -/
theorem adequate : Adequate ep V :=
  sysOf_adequate (epbsProgress ep V) rfl

end Consensus.EpbsGoldilocks.Correct

end
