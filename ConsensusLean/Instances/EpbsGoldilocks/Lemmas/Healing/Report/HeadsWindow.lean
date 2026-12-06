module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.HeadsSupply
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowProposerSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.RegularRead

/-! # HEAD targets of a warm proposal in report_follow's window

`heads_target_proposal_of_window` with its per-cast older-split readiness supplied by
`olderSplitReady_of_window`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Honest HEADs of a warm proposal's slot target it** in report_follow's frame window, from the
early seed (`EarlySeed`) and the kept demoted locks (`KeptDemotedLockBelow`): the status domain
input at the seed is `statusDomainInput_writtenAny` and the beacon carry
`olderFastBeaconCarry_of_earlySeed`. -/
theorem heads_target_proposal_of_frameWindow {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hbH : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hseed : EarlySeed r s₀)
    {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hmarg : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N)
    (hKept : KeptDemotedLockBelow r Q) :
    HeadsTargetProposal r Q := by
  have hSD := statusDomainInput_writtenAny hh hnet hbH hW hg
  obtain ⟨i', B, hB, hcastsB, hBs₀, hBk⟩ := earlySeed_iff.mp hseed
  exact heads_target_proposal_of_window hh hnet hbH hW hg hB hcastsB hBs₀ hBk hQ hmarg hQN
    (olderFastBeaconCarry_of_earlySeed hh hnet hbH hW hg le_rfl hseed hSD hQ hmarg (by omega))
    hKept (olderSplitReady_of_window hh hnet hbH hg hQ hmarg hQN)

/-- `NetService` up to `z` gives it up to any earlier `z'`. -/
private theorem netService_mono {g z z' : Time} (h : NetService r g z) (hz : z' ≤ z) :
    NetService r g z' :=
  ⟨h.deltaF, fun x i m hx hm y j hy hc hj hd => h.message x i m hx hm y j hy hc (hj.trans hz) hd,
    fun x i B hx hB y j hy hc hj hd hF => h.block x i B hx hB y j hy hc (hj.trans hz) hd hF,
    fun x i a hx ha y j hy hc hj hd => h.signedRow x i a hx ha y j hy hc (hj.trans hz) hd⟩

/-- **Main's healing report input from the early seed and the later fast-lock carry**
(`acHealing_report_follow` with its HEAD targets from `heads_target_proposal_of_frameWindow`).
The window fast-lock carry comes from the same seed (`windowFastCarry_of_seed`); the named
inputs are the early seed of each window (`seed`) and the kept demoted locks at each warm
proposal (`kept`, `KeptDemotedLockBelow`). -/
theorem acHealing_report_follow_of_earlySeed
    (seed : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      EarlySeed r s₀)
    (kept : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i Q, HonestProposal r i Q → s₀ + 2 * ep.k ≤ Q.slot → Q.slot + 1 ≤ N →
      KeptDemotedLockBelow r Q) :
    ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
        Goldilocks.Anc (HonestBlocks r) B R ∧
        ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
        ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
          e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
        slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
        ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
          Goldilocks.Anc (HonestBlocks r) R D :=
  acHealing_report_follow (fun r g b hh hnet hcatch hb s₀ N M top J hW hg hNb i Q hB hwarm hBN =>
    heads_target_proposal_of_frameWindow hh (netService_mono hnet hNb) (hNb.trans hb) hW hg
      (seed r g b hh hnet hcatch hb s₀ N M top J hW hg hNb) hB hwarm hBN
      (kept r g b hh hnet hcatch hb s₀ N M top J hW hg hNb i Q hB hwarm hBN))
    (fun r g b s₀ N M top J => windowFastCarry_of_seed
      (fun hh hnet hcatch hb hW hg hNb => seed r g b hh hnet hcatch hb s₀ N M top J hW hg hNb))

end Consensus.EpbsGoldilocks

end
