module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Reads

public section

/-! # Waiting release counts

Release observes distinct, resolved exact-root signatures. In a fork-choice view these
signers count for the root even when they also signed a conflict, but the same wildcard
credit then counts for its rivals too. -/

namespace Consensus.EpbsGoldilocks

/-- Below one fifth, the release intersection and both payment margins are strict where
needed: a builder one short of release cannot reach payment through late faulty signatures. -/
theorem release_payment_margins {N f : Nat} (hf : 5 * f < N) :
    N + f < 2 * releaseCount N ∧ releaseCount N + f ≤ paymentCount N ∧
    paymentCount N ≤ N - f ∧ releaseCount N - 1 + f < paymentCount N := by
  simp only [releaseCount, paymentCount]
  omega

end Consensus.EpbsGoldilocks

end
