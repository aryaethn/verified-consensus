module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

/-! # Readers of a recovered batch

A recovered batch start (`RecoveredBatchStart`) places the Healthy GST no later than the
catch-up window before the batch. An honest reader ready at any later represented read was
awake since that GST, so it is already ready at the batch start and is covered by the batch's
`AlignedStart` pin agreement. This is the reduction of D1 to the aligned pins. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Ready later, ready at the batch start.** -/
theorem readyRead_start_of_recovered {r : (epbsSystem ep V).Run} {j : Nat}
    (h : RecoveredBatchStart ep r j) {v : V} {u : Time}
    (hle : 4 * r.1.ΔAC * j ≤ u) (hu : ReadyRead ep r v u) :
    ReadyRead ep r v (4 * r.1.ΔAC * j) := by
  obtain ⟨gst, -, hH, hcover⟩ := h
  obtain ⟨hu0, huH, hHon, -⟩ := hu
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hT : (0 : Time) ≤ 4 * r.1.ΔAC * j :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg j)
  have hTH : 4 * r.1.ΔAC * j ≤ r.2.horizon := hle.trans huH
  have hHonT : r.2.point.HonestAt v (4 * r.1.ΔAC * j) :=
    fun hf => hHon (r.2.point.faultyAt_mono hle hf)
  refine ⟨hT, hTH, hHonT, fun τ hτ hτT => ?_⟩
  exact hH.2.1.2 v τ (le_trans hcover hτ) (hτT.trans hTH)
    (fun hf => hHonT (r.2.point.faultyAt_mono hτT hf))

end Consensus.EpbsGoldilocks

end
