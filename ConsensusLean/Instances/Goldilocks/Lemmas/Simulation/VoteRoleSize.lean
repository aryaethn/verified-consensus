module
public import ConsensusLean.Instances.Goldilocks.AsChainShape
import ConsensusLean.Spec.Shape.Compile

public section

/-! # The selection size of a vote role -/

namespace Consensus.Goldilocks.AsChainShape

open Shape

/-- The selection size of a vote role is the binding's committee size. -/
theorem voteRole_size (pub : Model.Public) (B : VoteBinding) (s : Nat) :
    (match (skeleton pub B).selSpec (B.voteRole s) with
    | .fixed T => T.card
    | .sized m => min m pub.n) = B.committeeSize pub := by
  unfold VoteBinding.voteRole VoteBinding.committeeSize
  cases B.participationKind with
  | none => exact Finset.card_univ.trans (Fintype.card_fin _)
  | some k =>
    dsimp only [Skeleton.selSpec, skeleton]
    cases B.kindSel pub k <;> rfl

end Consensus.Goldilocks.AsChainShape
end
