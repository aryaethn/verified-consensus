module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.HLLog1

@[expose] public section

/-! # Healthy kit: HL's log check, times `17` to `32`

`LogChk` over HL's times `17, …, 32`, from the world at the end of `16`.
Each segment of the log check has its own module, since a module's kernel evaluations add up in
memory; it imports the previous check module so that Lake builds the checks one after another. -/

namespace Consensus.EpbsGoldilocks.Healthy

set_option maxRecDepth 100000 in
-- The kernel evaluation takes far more than the default heartbeats.
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL's logs.
theorem hlLog32 : LogChk [(4, 17), (5, 21)] (worldH 16) (timesFT 16 32) := by decide +kernel

end Consensus.EpbsGoldilocks.Healthy

end
