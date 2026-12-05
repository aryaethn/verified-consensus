module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.HeadsSupply

/-! # HEAD targets of a warm proposal in report_follow's window

`heads_target_proposal_of_window` with its per-cast older-split readiness supplied by
`olderSplitReady_of_window`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Honest HEADs of a warm proposal's slot target it** in report_follow's frame window, from the
early seed `B`. Named inputs: the status domain input `hSD` and the beacon carry `hBeacon`. -/
theorem heads_target_proposal_of_frameWindow {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hbH : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B)
    (hcastsB : HeadsTargetProposal r B) (hBs₀ : s₀ ≤ B.slot) (hBk : B.slot ≤ s₀ + ep.k)
    (hSD : StatusDomainInput r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC))
    {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hmarg : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N)
    (hBeacon : OlderFastBeaconCarry r Q) :
    HeadsTargetProposal r Q :=
  heads_target_proposal_of_window hh hnet hbH hW hg hB hcastsB hBs₀ hBk hSD hQ hmarg hQN hBeacon
    (olderSplitReady_of_window hh hnet hbH hW hg hB hcastsB hBs₀ hBk hQ hmarg hQN)

end Consensus.EpbsGoldilocks

end
