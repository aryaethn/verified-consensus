module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.UpdateFinality

public section

/-! # Goldilocks Healing: the cached `h_j` across a finality update

A store's finality update never lowers its cached `h_j` (`updateFinality_hj_le`). -/

namespace Consensus.Goldilocks.Healing

theorem updateFinality_hj_le {P : Params} {ACP : Type}
    (st : Store P ACP) (σ : FG.ChainState P.n) : st.hj ≤ (st.updateFinality σ).hj := by
  exact Consensus.ProtocolBlocks.updateFinality_hj_le st σ

end Consensus.Goldilocks.Healing

end
