module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger

/-! # Sleepy inclusion with the proposer honest through its hold

This is `SleepyLayer1.ProposalCoverage`: a proposer ready at its slot start and honest one
delay later has its proposal in every confirmed read six delays on. A later regular update
of the reader adopts it into the record or finalized root (`slot_update_adopts`); that cover
persists to the read (`SleepyReadInputs.recordOrF_mono`); and a ready read is at or above
both the record (`SleepyReadInputs.record_read`) and the finalized root. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

private theorem runExtends_trans {r : (epbsSystem ep V).Run} {a b c : Node}
    (hab : RunExtends r a b) (hbc : RunExtends r b c) : RunExtends r a c := by
  obtain ⟨B, hB, hab⟩ := hab
  obtain ⟨_, _, hbc⟩ := hbc
  exact ⟨B, hB, hab.trans hbc⟩

/-- **Sleepy inclusion under hold.** -/
theorem heldProposalCoverage (h : SleepyRowInputs ep V) (hr : SleepyReadInputs ep V)
    (r : (epbsSystem ep V).Run)
    (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {u : Time} (hu : evtTime r i + 6 * r.1.ΔAC ≤ u) (hy : ReadyRead ep r y u) :
    RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y u) := by
  have hv := hrun.1.1
  obtain ⟨k, hk, hcov⟩ := slot_update_adopts h hr r hrun hsvc hfr hB hready hhold hu hy
  have hj := honestCut_endCut hv hy.1 hy.2.2.1
  have hF := F_le_confirmedRead hv hy.1 hy.2.2.1
  rcases hr.recordOrF_mono r hrun hsvc hfr y k _ _ hk hj hcov with hrec | hfin
  · rcases hr.record_read r hrun hsvc hfr y u hy with hread | hbelow
    · exact runExtends_trans hrec hread
    · exact runExtends_trans (runExtends_trans hrec hbelow) hF
  · exact runExtends_trans hfin hF

end Consensus.EpbsGoldilocks

end
