module
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.ForwardSecure.VoteDeadline
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.ForwardSecure.Pool
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.ForwardSecure.OptimisticInclusion

public section

/-! # Forward-secure vote keys (milestone entry)

The proofs of the statements of `Results/Statements/OptimisticInclusionForwardSecure`:

* `Regimes.Growing.honest_votes_by_deadline : HonestVotesByDeadline` (`VoteDeadline`).
* `Regimes.Growing.optimistic_inclusion_forward_secure : OptimisticInclusionForwardSecure`
  (`OptimisticInclusion`), through `Compose.Growing.optimistic_record_extends_at_of_genuine`.
* `Compose.Growing.pool_vote_cast_by_deadline`, `upTo_pool_vote_cast_by_deadline` (`Pool`): a
  forward-secure pool vote was cast by its validator by the deadline.

Pinned in `ConsensusLeanTest/MilestoneAxioms`. The execution-model form is the separate milestone
`Proofs/Growing/ForwardSecureModel`. -/
