module
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.ForwardSecure.VoteDeadline
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.ForwardSecure.Pool
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.ForwardSecure.OptimisticInclusion
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.ForwardSecure.Model

public section

/-! # Forward-secure vote keys (milestone entry)

The proofs of the statements of `Results/Statements/OptimisticInclusionForwardSecure`:

* `Regimes.Growing.honest_votes_by_deadline : HonestVotesByDeadline` (`VoteDeadline`).
* `Regimes.Growing.optimistic_inclusion_forward_secure : OptimisticInclusionForwardSecure`
  (`OptimisticInclusion`), through `Compose.Growing.optimistic_record_extends_at_of_genuine`.
* `Compose.Growing.pool_vote_cast_by_deadline`, `upTo_pool_vote_cast_by_deadline` (`Pool`): a
  forward-secure pool vote was cast by its validator by the deadline.
* `ForwardSecure.forward_secure_votes_of_model : ForwardSecureVotesOfModel` (`Model`): the execution
  model's forward-secure unforgeability gives the node-level law on the canonical node trace, at a
  committee vote binding. `ForwardSecure.GoldilocksSignsByDeadline` is stated, not yet proved.

Pinned in `ConsensusLeanTest/MilestoneAxioms`. -/
