module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OldOrigin
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The post-drain opening's origin

The supplier of `FinalOpeningOrigin` (`Reductions/FinalHeight`). In a healthy run, the committee
bound from the reset cut's slot (`committeeHonestHalf_of_healthy_gst`) and the joint carry step
from the drained cast rows (`jointCarryStep_of_rowSources`, `castRowSources_of_drained`) are
available, so the old reset origin is below the opening (`oldOriginBelowUnanimous_of_joint`; the
opening's HEAD unanimity is a premise of the statement, not assumed here). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} (r : (epbsSystem ep V).Run)

/-- The committee bound and the joint carry step of a healthy run. -/
private theorem committee_and_carry {g : Time} (run : HealthyRun r g) [Nonempty V] :
    CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3) ∧
      JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g := by
  have hv := run.1.1
  have hnc := run.1.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  exact ⟨committeeHonestHalf_of_healthy_gst hv run.2.2 (g_le_floor g _ (by linarith)),
    jointCarryStep_of_rowSources hv hnc (g := g)
      (fun _ _ _ hD _ => castRowSources_of_drained hv hnc hD)⟩

/-- **The old reset origin is below the opening** (`FinalOpeningOrigin`), for every run. -/
theorem finalOpeningOrigin (g a z : Time) : FinalOpeningOrigin r g a z := by
  refine ⟨fun i Q run => ?_⟩
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  obtain ⟨hF, hK⟩ := committee_and_carry r run
  exact oldOriginBelowUnanimous_of_joint hF hK i Q run

end Consensus.EpbsGoldilocks

end
