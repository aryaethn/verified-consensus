module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.HLLog4

@[expose] public section

/-! # Healthy kit: the log facts of HL

The segment checks `HLLog1` to `HLLog4` give `LogChk` over HL's times `0, …, 62`, hence HL's log
facts (`LogFacts 62`) and its reset facts: the first FG signature at height `4` is at `17`
(`ResetFacts 62 4 17`) and at height `5` at `21` (`ResetFacts 62 5 21`). -/

namespace Consensus.EpbsGoldilocks.Healthy

/-- `LogChk` over HL's times `0, …, 62`. -/
theorem hlLogChk : LogChk [(4, 17), (5, 21)] w0 (timesTo 62) :=
  ((hlLog16.seg hlLog32 (by decide)).seg hlLog48 (by decide)).seg hlLog62 (by decide)

/-- **HL's log facts.** -/
theorem hlLogFacts : LogFacts 62 := logFacts_of hlOk hlLogChk

/-- **HL's reset facts**: the first FG signature at height `4` is at `17`. -/
theorem hlResetFacts : ResetFacts 62 4 17 :=
  resetFacts_of hlOk hlLogChk (by simp) (ja := 17) (by decide) rfl

/-- **HL's reset facts**: the first FG signature at height `5` is at `21`. -/
theorem hlResetFacts5 : ResetFacts 62 5 21 :=
  resetFacts_of hlOk hlLogChk (by simp) (ja := 21) (by decide) rfl

end Consensus.EpbsGoldilocks.Healthy

end
