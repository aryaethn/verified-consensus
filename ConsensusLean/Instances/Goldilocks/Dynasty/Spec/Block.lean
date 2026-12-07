module
public import ConsensusLean.Instances.Goldilocks.Spec.Common.Block

/-! # Dynasty extension -/

@[expose] public section
namespace Consensus.Goldilocks.Dynasty

/-- Content digest shared with the stock node, without milestone dependencies. -/
abbrev Digest (FGP ACP : Type) := Option Nat → Nat → Nat → FGP → ACP → Nat

end Consensus.Goldilocks.Dynasty
end
