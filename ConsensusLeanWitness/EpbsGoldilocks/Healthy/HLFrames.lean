module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.HLB13

@[expose] public section

/-! # Healthy kit: two HEAD walk frames on HL

Two tally frames the HL bundles read, checked by `kernel_rfl` in their own module because a
module's kernel evaluations add up in memory. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model
open Consensus.EpbsGoldilocks.Batch (BeaconAtSix AwakeJoined)

-- The checks run one after another: in parallel their peaks add up.
set_option Elab.async false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- `v0`'s HEAD walk tally at its receipt of `C14` has its chain frame after the event.
theorem headFrame55 :
    (talW (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2) v0)[1]?.map (·.frame) =
    some (chainFrame ((stepE (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2)).1 v0).S.c
      ((stepE (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2)).1 v0).S.F
      ((stepE (simW (worldH 55) ((evs 55).take 2)) (evAt 55 2)).1 v0).S.hr) := by
  kernel_rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- `v1`'s HEAD walk tally at its tick at `56` has its chain frame after proposing `C14`.
theorem headFrame56' : (talW W56 (.tick v1 56) v1)[2]?.map (·.frame) =
    some (chainFrame (W56' v1).S.c (W56' v1).S.F (W56' v1).S.hr) := by
  kernel_rfl

/-! ## From the facts -/

end Consensus.EpbsGoldilocks.Healthy

end
