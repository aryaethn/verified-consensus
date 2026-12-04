module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Segs
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.G1b
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.G3b
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.G4b
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.G5b

@[expose] public section

/-! # Healthy kit: HL kernel check `hlPre14`

One kernel evaluation of HL's facts (`HLCheck.lean`), in its own module because a module's kernel
evaluations add up in memory. It imports the other kernel-check modules of the kit only so that
Lake builds it after them. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL to `14`.
theorem hlPre14 : PreOk envHL (envSlots 0 14) (slotsFT 0 14) 14 := by decide +kernel

end Consensus.EpbsGoldilocks.Healthy

end
