module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Beacon
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt

/-! # The Sleepy six-delay beacon read (G4(b), conjunct 1, Sleepy)

`Batch.SleepyBeacon` from the inputs of the Sleepy rows, by `beaconAtSix_of_hold`. Mirrors stock
`include_sleepy` (`Goldilocks/Proofs/Growing/SleepyGrowth/Main.lean`). For the lane that
assembles G4(b). -/

public section

namespace Consensus.EpbsGoldilocks.Batch

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **Sleepy beacon inclusion** (`Batch.SleepyBeacon`), from the Sleepy row inputs. -/
theorem sleepyBeacon_of (h : SleepyRowInputs ep V) (hr : SleepyReadInputs ep V) :
    SleepyBeacon (V := V) ep := by
  intro r hv hexc i b hb hready hsl hhold
  exact beaconAtSix_of_hold h hr hv hexc (relayed_of_valid hv) hb hready hsl hhold

end Consensus.EpbsGoldilocks.Batch

end
