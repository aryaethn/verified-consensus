module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.HLC5

@[expose] public section

/-! # Healthy kit: HL kernel check `hlSeg57`

One kernel evaluation of HL's facts (`HLCheck.lean`), in its own module because a module's kernel
evaluations add up in memory. It imports the previous check module so that Lake builds the checks
one after another. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL to `57`.
theorem hlSeg57 : SegOk envHL (envSlots 52 57) (slotsFT 52 57) 52 57 := by decide +kernel

end Consensus.EpbsGoldilocks.Healthy

end
