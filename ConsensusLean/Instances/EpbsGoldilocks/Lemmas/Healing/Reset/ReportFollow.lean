module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # `report_follow` from the same-reader midpoint and the fast-lock carry

The `ACHealing.report_follow` field (Milestones/Statements/Healing.lean) for one run and one
frame window. A reader honest at the close `ts(B.slot + 1) + 2Δ` of a warm honest proposal `B`
reports a raw source `R` above `B`, holding `B`'s PENDING fast lock of slot `B.slot` at the
report (`SameReaderReport`, the same-reader midpoint; D2's `same_reader_report_of_close_inputs`
from the close inputs). A later honest proposal then extends `R`: below its frame's finalized
block it does trivially (`proposal_head_of_report_below_floor`), and otherwise by the fast-lock
carry of the report's own source lock (`followAboveFinality_of_carry`). -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks

/-- **Named input: the same-reader midpoint.** In the window, every reader honest at the close
`ts(B.slot + 1) + 2Δ` of a warm honest proposal `B` logs, at its close tick, a report whose raw
source `R` is an honest block above `B`, with `B`'s PENDING fast lock of slot `B.slot`, unexpired
at `B.slot + 1`, in the report's pre-call state (the conclusion of D2's
`same_reader_report_of_close_inputs`). -/
def SameReaderReport (r : (epbsSystem ep V).Run) (s₀ N : Nat) : Prop :=
  ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
  ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
  ∃ j q Φ E R, ReportEntry r y j q Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
    R ∈ HonestBlocks r ∧ evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
    Anc (HonestBlocks r) B R ∧
    ∃ e expiry, (eventLog r y j)[q]? = some e ∧
      (⟨⟨B.root, .pending⟩, B.slot, true, expiry⟩ : Lock) ∈ e.acPre.locks ∧ B.slot + 1 ≤ expiry

theorem sameReaderReport_iff {s₀ N : Nat} : SameReaderReport r s₀ N ↔
    ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
    ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
    ∃ j q Φ E R, ReportEntry r y j q Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      R ∈ HonestBlocks r ∧ evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
      Anc (HonestBlocks r) B R ∧
      ∃ e expiry, (eventLog r y j)[q]? = some e ∧
        (⟨⟨B.root, .pending⟩, B.slot, true, expiry⟩ : Lock) ∈ e.acPre.locks ∧
          B.slot + 1 ≤ expiry := Iff.rfl

/-- **`report_follow` for one run and window**, from the same-reader midpoint and the
frame-window fast-lock carry: the conclusion of the `ACHealing.report_follow` field. -/
theorem reportFollow_of_parts {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hsame : SameReaderReport r s₀ N)
    (carry : WindowFastCarry r g b s₀ N M top J) :
    HealthyRun r g → NetService r g b → CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon →
    FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
    ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
    ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
    ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
      evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧ Anc (HonestBlocks r) B R ∧
      ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
      ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
        e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
      slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
      ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
        Anc (HonestBlocks r) R D := by
  intro hrun hnet hcatch hb hW hg hNb i B hB hwarm hBN y hy
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨j, q, Φ, E, R, hrep, hR, hRE, hRH, hjt, hBR, hlock⟩ := hsame i B hB hwarm hBN y hy
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  refine ⟨j, q, Φ, E, R, hrep, hR, hRE, hRH, ?_, le_of_eq hjt, hBR, ?_⟩
  · rw [hjt]
    unfold slotStart
    push_cast
    linarith only [hΔ]
  intro w k hw e he ℓ hc hcall d h hd hk hkN
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  have hf := acCall_frame_eq_replay hp hc
  by_cases hfloor : Anc (HonestBlocks r) R ℓ.frame.F
  · exact proposal_head_of_report_below_floor hrun.1.1 hw hp hc hf hfloor hd
  · exact followAboveFinality_of_carry carry hrun hnet hcatch hb hW hg hNb i B hB hwarm hBN
      y j q Φ E R hyj hjt hrep hR hRE hRH hBR hlock w k p e ℓ hw hp hc hcall hf d h hd hk hkN
      hfloor

end Consensus.EpbsGoldilocks

end
