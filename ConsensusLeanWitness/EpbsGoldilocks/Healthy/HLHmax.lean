module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.HLLog
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.KernelRfl

@[expose] public section

/-! # Healthy kit: HL's FG heights at `16`

Both nodes have `h_max = 4` at the end of `16`, the reset cut of GST `5`. `kernel_rfl` checks it
(about 3 GB each): `decide` on the same equality makes the kernel evaluate the FG chain states far
more often, and exceeds 20 GB. -/

namespace Consensus.EpbsGoldilocks.Healthy

-- The checks run one after another: in parallel their peaks add up.
set_option Elab.async false

theorem hmax16_v0 : (worldH 16 0).S.fg.hmax = 4 := by kernel_rfl

theorem hmax16_v1 : (worldH 16 1).S.fg.hmax = 4 := by kernel_rfl

theorem hmax16 (v : VH) : (worldH 16 v).S.fg.hmax = 4 := by
  rcases vh_cases v with rfl | rfl
  · exact hmax16_v0
  · exact hmax16_v1

end Consensus.EpbsGoldilocks.Healthy

end
