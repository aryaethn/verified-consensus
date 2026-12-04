module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.HLC2

@[expose] public section

/-! # Healthy kit: HL kernel check `hlSeg38`

One kernel evaluation of HL's facts (`HLCheck.lean`), in its own module because a module's kernel
evaluations add up in memory. It imports the previous check module so that Lake builds the checks
one after another. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL to `38`.
theorem hlSeg38 : SegOk envHL (envSlots 30 38) (slotsFT 30 38) 30 38 := by decide +kernel

end Consensus.EpbsGoldilocks.Healthy

end
