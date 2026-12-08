module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry

/-! # `SleepyLayer1Rest.ProposalCoverage` from the Sleepy read inputs

A proposer ready at its slot start and honest one delay later has its proposal in every ready
read six delays on (`heldProposalCoverage`), with event safety supplied by the Sleepy invariant
(`sleepy_eventSafety`). The only input left is `SleepyReadInputs`, which `Main` already assembles
for `sleepyLive_of`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **Proposal coverage in a Sleepy run** (`SleepyLayer1Rest.ProposalCoverage`). -/
theorem proposalCoverage_of_sleepy (hr : SleepyReadInputs ep V) :
    ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
    AnchoredFrames r → ∀ i B, Proposed ep r i B →
    let t := evtTime r i
    ReadyRead ep r (r.2.key B.proposer) t → r.2.point.HonestAt (r.2.key B.proposer) (t + r.1.ΔAC) →
    ∀ y u, t + 6*r.1.ΔAC ≤ u →
    ReadyRead ep r y u → RunExtends r ⟨B.root,.pending⟩ (confirmedRead r y u) := by
  intro r hrun hsvc hfr i B hB _ hready hhold y u hu hy
  exact heldProposalCoverage (fun _ h₁ h₂ h₃ => sleepy_eventSafety h₁ h₂ h₃) hr r hrun hsvc hfr
    hB hready hhold hu hy

end Consensus.EpbsGoldilocks

end
