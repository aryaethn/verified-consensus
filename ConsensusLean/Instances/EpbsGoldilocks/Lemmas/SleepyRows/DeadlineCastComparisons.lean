module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf

/-! # Network service for a deadline cast after the drain -/

public section

namespace Consensus.EpbsGoldilocks

/-- A drained slot supplies service and has its predecessor start at or after GST. -/
theorem deadline_cast_service_of_drained {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
    {r : (epbsSystem ep V).Run} {g a z : Time} {u k : Nat}
    (drained : DrainedAt ep r g a u z) (hu : u ≤ k + 1) :
    NetService r g z ∧ max g 0 ≤ slotStart r k := by
  have hk := ep.two_le_k
  have hΔ := r.1.ΔAC_pos
  refine ⟨drained.2.2.2.1.1, max_le ?_ ?_⟩
  · exact (gst_le_of_drained drained).trans
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega)) (Int.mul_nonneg (by decide) hΔ.le))
  · exact Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)

end Consensus.EpbsGoldilocks

end
