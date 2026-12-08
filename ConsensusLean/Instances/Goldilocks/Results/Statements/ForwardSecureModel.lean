module
public import ConsensusLean.Instances.Goldilocks.Results.Spec.ForwardSecureModel
public import ConsensusLean.Instances.Goldilocks.Results.Spec.ForwardSecure
public import ConsensusLean.Instances.Goldilocks.Results.Spec.CanonicalTrace
public import ConsensusLean.Instances.Goldilocks.AsChainShape

@[expose] public section

/-! # Forward-secure vote keys in the execution model (statements)

The node-level law `Growing.ForwardSecureVotes` (`Results/Spec/ForwardSecure`) abstracts a
deployment in which a slot-`s` vote key cannot sign after `t_s + Δ`. These statements tie it to
the execution model, where Goldilocks runs as a compiled chain shape and signatures are objects
signed in roles (`Results/Spec/ForwardSecureModel`):

* `ForwardSecure.GoldilocksSignsByDeadline`: on every valid run of the Goldilocks family, at every
  setup, honest nodes sign in a committee vote role of slot `s` only by `t_s + ΔAC`
  (`Model.Run.SignsByDeadline` at `voteRoleDeadline`). The honest side: the deadline can be
  deployed, since honest code never needs the key later.
* `ForwardSecure.ForwardSecureVotesOfModel`: at a committee vote binding, on every valid run with
  forward-secure unforgeability at `voteRoleDeadline` (`Model.Run.ForwardUnforgeable`), the
  canonical node trace of the run (`Simulation.simTraceAt`) satisfies the node-level law for the
  run's honest keys. So the node-level results over `ForwardSecureVotes`
  (`Regimes.Growing.OptimisticInclusionForwardSecure`) apply to the model's runs. At the
  population binding votes are signed in the poll role, which has no slot, so no deadline binds
  them and the statement is not claimed there.

Internal results, not correctness rows: not part of the challenge or the obligations.
Statements only: no proofs here. -/

namespace Consensus.Goldilocks.ForwardSecure

open AsChainShape Shape
open Consensus.Model (pubOf)

/-- **Honest Goldilocks signing meets the vote deadline.** For every setup and every finite
validator type and environment, on every valid run of the Goldilocks family, every object an
honest node releases signed by its own key in a committee vote role of slot `s` is released by
`t_s + ΔAC`. -/
def GoldilocksSignsByDeadline : Prop :=
  ∀ (S : Setup) (V : Type) [Fintype V] [DecidableEq V] (E : Env V)
    (rho : Model.Run (compiled (goldilocks S)) E),
    rho.ExecutionValid → rho.SignsByDeadline (voteRoleDeadline E)

/-- **The model's forward-secure unforgeability gives the node-level law.** At a committee vote
binding, for every finite nonempty validator type and environment, on every valid run of the
Goldilocks family with forward-secure unforgeability at the vote deadlines, the canonical node
trace of the run has forward-secure vote keys for the run's honest keys. -/
def ForwardSecureVotesOfModel : Prop :=
  ∀ (S : Setup), S.vote.participationKind ≠ none →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Env V)
      (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V),
      rho.ExecutionValid → rho.ForwardUnforgeable (voteRoleDeadline E) →
        Growing.ForwardSecureVotes (Simulation.simTraceAt S rho hn)
          (Simulation.honestKeysAt S rho)

end Consensus.Goldilocks.ForwardSecure

end
