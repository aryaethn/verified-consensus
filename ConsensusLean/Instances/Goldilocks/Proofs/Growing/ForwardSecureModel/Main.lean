module
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.ForwardSecureModel.Bridge

public section

/-! # Forward-secure vote keys in the execution model (milestone entry, unfinished)

The proofs of the statements of `Results/Statements/ForwardSecureModel`:

* `ForwardSecure.forward_secure_votes_of_model : ForwardSecureVotesOfModel` (`Bridge`): the
  execution model's forward-secure unforgeability gives the node-level law on the canonical node
  trace, at a committee vote binding.
* `ForwardSecure.GoldilocksSignsByDeadline`: stated, proof open.

Unfinished: this milestone stays out of `proved_milestone_modules` and `MilestoneAxioms` until
`GoldilocksSignsByDeadline` is proved. The node-level milestone is
`Proofs/Growing/ForwardSecure`. -/
