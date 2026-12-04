module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.HLLog2

@[expose] public section

/-! # Healthy kit: HL's log check, times `33` to `48`

`LogChk` over HL's times `33, …, 48`, from the world at the end of `32`.
Each segment of the log check has its own module, since a module's kernel evaluations add up in
memory; it imports the previous check module so that Lake builds the checks one after another. -/

namespace Consensus.EpbsGoldilocks.Healthy

set_option maxRecDepth 100000 in
-- The kernel evaluation takes far more than the default heartbeats.
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL's logs.
theorem hlLog48 : LogChk [(4, 17), (5, 21)] (worldH 32) (timesFT 32 48) := by decide +kernel

end Consensus.EpbsGoldilocks.Healthy

end
