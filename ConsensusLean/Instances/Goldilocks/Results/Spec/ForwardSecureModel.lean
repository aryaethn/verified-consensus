module
public import ConsensusLean.Spec.Model.Conditions
public import ConsensusLean.Spec.Shape.Shape

@[expose] public section

/-! # Forward-secure keys in the execution model: vocabulary

The execution model's signatures are ordinary keys: `Model.Run.Unforgeable` binds a signer honest
at the delivery time, and a key compromised by then signs anything, including objects that claim
an earlier slot or role (`Spec/Model/Conditions`, `docs/decisions.md` §"Adversary growth"). A
**forward-secure** key gives each signing role `r` a deadline `τ r` (or none): once the deadline
has passed, the role's key can no longer sign, so a signer still honest at the deadline signed
every role-`r` object that carries its signature, and did so by the deadline.

* `Model.Run.ForwardUnforgeable rho τ`: every signed object inside an object delivered at `t`,
  signed in a role `r` with a deadline `d = τ r`, whose signer is honest at `min t d`, was released
  by that signer at an earlier event at a time `≤ d`. With every deadline `none` it says nothing
  beyond `Unforgeable`. The release is bounded by the deadline, not only by the delivery: after
  its compromise a node has no engine events, but an unbounded release time would let a later
  release stand in for an honest signature.
* `Model.Run.SignsByDeadline rho τ`: every object an honest node releases, signed by its own key
  in a role with a deadline, is released by that deadline. This is the honest side: honest code
  never needs a role's key after its deadline, so a deployment can erase it then. Without it a
  deadline could restrict the adversary below what any deployment provides (a deadline before
  time `0` would forbid every injection by a validator compromised during the run).
* `Goldilocks.ForwardSecure.voteRoleDeadline E`: the deadline of the Goldilocks vote roles: a
  committee duty of slot `s` (`.duty s k`, the role in which a committee vote binding signs its
  slot-`s` votes) has deadline `t_s + ΔAC = 4ΔAC·s + ΔAC`, the last time an honest node votes in
  slot `s`; proposals and the poll role (attestations, wrappers, and votes at the population
  binding) keep ordinary keys.

An untrusted extension of the run model, not part of the Spec, the challenge or the obligations.

Vocabulary only: no proofs here. -/

namespace Consensus.Model.Run

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
    {E : Env V}

variable (rho : Run F E)

/-- **Forward-secure unforgeability**: every signed object inside an object delivered at time
`t`, signed in a role `r` with deadline `τ r = some d`, whose signer is honest at `min t d`, was
released by that signer at an earlier event at a time `≤ d`. -/
def ForwardUnforgeable (τ : (protoOf F E).Role → Option Time) : Prop :=
  ∀ (i : Nat) (w : V) (o : (protoOf F E).Object) (t : Time),
    rho.events[i]? = some (Event.deliver w o t) →
    ∀ o', Obj.Contains o o' → ∀ k r, o'.auth = .signed k r → ∀ d, τ r = some d →
      ∀ u, rho.signerOf o' = some u → u ∉ rho.faultyAt (min t d) →
        ∃ (j : Nat) (t' : Time), j < i ∧ rho.SendsAt u j t' ∧ t' ≤ d ∧ o' ∈ rho.releasesAt j

/-- **Honest signing meets its deadline**: every object that a node honest at the time of one of
its sending events releases there, signed by its own key in a role `r` with deadline
`τ r = some d`, is released at a time `≤ d`. -/
def SignsByDeadline (τ : (protoOf F E).Role → Option Time) : Prop :=
  ∀ (j : Nat) (u : V) (t' : Time), rho.SendsAt u j t' → u ∉ rho.faultyAt t' →
    ∀ o' ∈ rho.releasesAt j, ∀ k r, o'.auth = .signed k r → rho.signerOf o' = some u →
      ∀ d, τ r = some d → t' ≤ d

end Consensus.Model.Run

namespace Consensus.Goldilocks.ForwardSecure

open Consensus.Shape (ShapeRole)

/-- The deadline of the Goldilocks vote roles in environment `E`: a committee duty of slot `s`
has deadline `t_s + ΔAC = 4ΔAC·s + ΔAC`; the proposer and poll roles have none. -/
def voteRoleDeadline {V : Type} (E : Env V) {Kind : Type} : ShapeRole Kind → Option Time
  | .duty s _ => some (4 * E.ΔAC * (s : Time) + E.ΔAC)
  | .proposer _ => none
  | .poll => none

end Consensus.Goldilocks.ForwardSecure

end
