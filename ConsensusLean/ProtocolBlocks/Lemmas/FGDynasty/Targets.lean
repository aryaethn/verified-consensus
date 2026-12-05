module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Accountability

public section
namespace Consensus.Goldilocks.Dynasty

theorem chain_accountability : ChainAccountabilityAll := by
  exact chainAccountability

end Consensus.Goldilocks.Dynasty
end
