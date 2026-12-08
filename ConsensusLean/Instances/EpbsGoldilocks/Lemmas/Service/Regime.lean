module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SignedRow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SleepyService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OutageService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Admission

/-! # The network service premise from the run model

`RegimeService` from its four fields, each proved from the run model: Healthy service
(`regimeService_healthy`), pre-stop Sleepy service (`regimeService_sleepy`), outage service
(`regimeService_outage`) and HEAD admission (`admissionService`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The network service premise holds of every valid run.** -/
theorem regimeService_of_valid : RegimeService ep V :=
  ⟨regimeService_healthy, regimeService_sleepy, regimeService_outage, admissionService⟩

end Consensus.EpbsGoldilocks

end
