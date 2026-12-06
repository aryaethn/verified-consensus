module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier

/-! # An honest EMPTY ballot is in its walk domain (the `present` guard)

`AC.tryHead` (`Spec/AC.lean:296`) publishes `AC.present x`, which maps a walk-final
`⟨X, PENDING⟩` of an old-slot beacon `X` to `⟨X, EMPTY⟩` even when `⟨X, EMPTY⟩` is outside the
recorded walk domain. Such a ballot can have no viable EMPTY witness: every viable descendant of
`X` may pass through `X`'s FULL child, with `X` itself not viable. The `present` guard (adversarial
notes §65) publishes `⟨X, EMPTY⟩` only when it is in the walk domain, which makes
`presentEmpty_resolved` true by construction. Until the guard is decided it is the single open
input on which every viable witness of an honest EMPTY target depends. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Open input (the `present` guard).** An honest HEAD's EMPTY target is in the walk domain
recorded by its tally. -/
theorem presentEmpty_resolved (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i)
    {a : HeadVote (Fintype.card V)} (hqa : q.emittedHead = some a)
    (hst : a.target.status = .empty) :
    ∃ aq dq, q.walkDomain = some (aq, dq) ∧ dq a.target := by
  sorry

end Consensus.EpbsGoldilocks

end
