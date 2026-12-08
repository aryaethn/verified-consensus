module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Goldilocks

@[expose] public section

/-! # Forward-secure vote keys at the node level: vocabulary

The ordinary adversary of the growing-fault runs holds a compromised validator's key and signs
anything with it, including a vote that claims an earlier slot
(`Growing.LocalRunWith.msg_unforgeable` reads the signer's honesty at the receipt time;
`docs/decisions.md` §"Adversary growth"). A
**forward-secure** vote key cannot sign for a slot once that slot's signing deadline has passed:
a validator still honest at the deadline of slot `s` never lets anyone else sign a slot-`s` vote.

* `voteDeadline sp s = t_s + Δ`: the last time an honest node votes in slot `s` (the vote check
  returns once `t > t_s + Δ`; `goldilocks-spec.tex` §"When the node votes").
* `Growing.ForwardSecureVotes tr H`: an AC vote received by a node honest at the receipt, whose
  validator is honest at the earlier of the receipt time and the vote's deadline, was emitted by
  that validator's node at an earlier cut by the deadline. The emission is bounded by the
  deadline, not only by the receipt: after its compromise a node's cuts follow no law, so an
  unbounded emission could be the adversary's own; bounded, it is at a time at which the validator
  is still honest. With the deadline replaced by the receipt time this is `msg_unforgeable` at
  `sg := Vote.val`.

The law speaks about the slot a vote claims, not about a signing role: it abstracts a deployment
in which a slot-`s` vote is signed at a key index fixed by `s` and the signer erases that index by
`t_s + Δ`. Blocks and attestations keep ordinary keys here. This is an untrusted extension of the
run model, not part of the Spec, the challenge or the obligations.

Vocabulary only: no proofs here. -/

namespace Consensus.Goldilocks.Growing

open AC (ACParams Vote)

/-- The signing deadline `t_s + Δ` of a slot-`s` vote: the last time an honest node votes in
slot `s`. -/
def voteDeadline (sp : ACParams) (s : Nat) : Time := sp.ts s + sp.Δ

/-- **Forward-secure vote keys**: an AC vote `m` received at cut `i` by a node honest at the cut's
time, whose validator is honest at the earlier of that time and the vote's deadline
`voteDeadline sp m.slot`, was emitted by that validator's node at an earlier cut whose time is at
most the deadline (so while the validator was honest). A validator compromised after the deadline
of slot `s` cannot have a slot-`s` vote it did not emit by the deadline received by an honest node;
before the deadline, or for a later slot, its key signs anything, as under ordinary keys. -/
def ForwardSecureVotes {sp : ACParams} (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) :
    Prop :=
  ∀ y i (m : Vote sp.n), y ∈ H (tr.time i) → tr.MsgCallAt y i m →
    m.val ∈ H (min (tr.time i) (voteDeadline sp m.slot)) →
      ∃ j < i, tr.time j ≤ voteDeadline sp m.slot ∧ tr.EmitAt m.val j m

end Consensus.Goldilocks.Growing

end
