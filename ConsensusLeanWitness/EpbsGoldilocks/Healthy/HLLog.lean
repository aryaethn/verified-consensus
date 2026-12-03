module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.LogChk
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.HLCheck

@[expose] public section

/-! # Healthy kit: the log facts of HL

One kernel evaluation of `LogChk` over HL's times `0, …, 62` (about 120 s and 20 GB peak on the
box) gives HL's log facts (`LogFacts 62`) and its reset facts: the first FG signature at height
`4` is at `17` (`ResetFacts 62 4 17`), and both nodes have `h_max = 3` at the end of `16`, the
reset cut of GST `5` (`hmax16`; a separate evaluation of `worldH 16` exceeds 24 GB). This module
imports `HLCheck` so that Lake builds it after the other kernel checks: run alongside them, their
peaks add up. -/

namespace Consensus.EpbsGoldilocks.Healthy

-- The checks run one after another: in parallel their peaks add up.
set_option Elab.async false

set_option maxRecDepth 100000 in
-- The kernel evaluation takes far more than the default heartbeats.
set_option maxHeartbeats 0 in
-- A kernel evaluation of HL's logs to `62`.
theorem hlLogChk : LogChk 4 17 16 3 w0 (timesTo 62) := by decide +kernel

/-- Both nodes have `h_max = 3` at the end of `16`, the reset cut of GST `5`. -/
theorem hmax16 (v : VH) : (worldH 16 v).S.fg.hmax = 3 := hmax_of hlLogChk (by decide) v

/-- **HL's log facts.** -/
theorem hlLogFacts : LogFacts 62 := logFacts_of hlOk hlLogChk

/-- **HL's reset facts**: the first FG signature at height `4` is at `17`. -/
theorem hlResetFacts : ResetFacts 62 4 17 := resetFacts_of hlOk hlLogChk (ja := 17) (by decide) rfl

end Consensus.EpbsGoldilocks.Healthy

end
