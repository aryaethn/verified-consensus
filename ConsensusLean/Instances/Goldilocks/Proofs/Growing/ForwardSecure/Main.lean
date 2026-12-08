module
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.ForwardSecure.VoteDeadline
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.ForwardSecure.Pool

public section

/-! # Forward-secure vote keys (milestone entry)

The proofs of the statements of `Results/Statements/OptimisticInclusionForwardSecure`:

* `Regimes.Growing.honest_votes_by_deadline : HonestVotesByDeadline` (`VoteDeadline`).
* `Compose.Growing.pool_vote_cast_by_deadline` (`Pool`): a forward-secure pool vote was cast by its
  validator by the deadline, the step toward `OptimisticInclusionForwardSecure`.

`OptimisticInclusionForwardSecure` is stated and not yet proved; this milestone stays out of
`proved_milestone_modules` until it is. -/
