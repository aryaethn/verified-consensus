module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.Client

@[expose] public section

namespace Consensus.Goldilocks.Dynasty

/-- The integer, common-captured-source accountability target for every registry.
It retains the stock slashing rule and both exact counting candidates. -/
def ChainAccountabilityAll : Prop := ∀ gp : FGParams, ChainAccountability gp

end Consensus.Goldilocks.Dynasty

end
