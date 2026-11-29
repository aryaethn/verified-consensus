module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks

public section

/-! # The live lock chain and its viable candidates -/

namespace Consensus.Goldilocks.AC

/-- **A0.4 (a), (b).** -/
theorem live_locks_chain (sp : ACParams) : LiveLocksChain sp := by
  intro FGP x U hU A Φ t₀ hr t
  obtain ⟨⟨hΦ, hΦU⟩, -, h⟩ := lockInv_of_reachable hU (voteStart_initial _) hr
  exact ⟨h.liveBlocks_chain hU hΦ hΦU, fun B hB => liveLockBlock_candidate hΦ hB⟩

end Consensus.Goldilocks.AC

end
