module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inclusion
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal

/-! # The sleepy six-delay beacon read, with the proposer honest through its hold

This is the `Batch.SleepyBeacon` claim for a proposer that is still honest one delay
after its slot start. Without that hold the claim is not addressed here. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **Sleepy beacon inclusion at six delays, under hold.** -/
theorem beaconAtSix_of_hold (h : SleepyRowInputs ep V) (hr : SleepyReadInputs ep V)
    {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} (hv : (epbsSystem ep V).Valid r)
    (hexc : ¬ (epbsSystem ep V).Excuse r) (hadm : Relayed r avail)
    {i : Nat} {b : Beacon (Fintype.card V)} (hb : Proposed ep r i b)
    (hready : ReadyRead ep r (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot))
    (hsl : (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r)
    (hhold : r.2.point.HonestAt (r.2.key b.proposer) (4 * r.1.ΔAC * b.slot + r.1.ΔAC)) :
    Batch.BeaconAtSix ep r b := by
  have hrun : SleepyRun r := ⟨⟨hv, hexc⟩, ⟨avail, hadm⟩, hsl⟩
  have hte := hb.evtTime_eq
  intro v hvr
  have hinc := heldProposalCoverage h.EventSafety hr r hrun (h.service r hv hexc ⟨avail, hadm⟩ hsl)
    (h.frames r hrun) hb (by rw [hte]; exact hready) (by rw [hte]; exact hhold)
    (by rw [hte]) hvr
  exact onChain_of_runExtends ⟨hv, hexc⟩ hb hvr hinc

end Consensus.EpbsGoldilocks

end
