module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service

public section

/-! # NetService from Healthy: the message row

`NoEarlyCopy` is the one premise beyond the regime: a copy of an object that an honest node
releases, delivered before that release, has no part that the recipient drops as of a future
slot. Without it the message row fails (a faulty ballot relayed in an unsigned wrapper that the
scheduler delivered earlier, in the slot before the ballot's). Objects signed by a node honest
at their release satisfy it outright (`noEarlyCopy_of_signed`); a fix that authenticates relay
wrappers makes it hold for every honest release.

Open obligations are stated as lemmas with `sorry` and listed in the module's sorry report. -/

namespace Consensus.EpbsGoldilocks

open Family Wire

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- An honest release has no earlier delivered copy with a part of a future slot at its
delivery. -/
def NoEarlyCopy (r : (epbsSystem ep V).Run) : Prop :=
  ∀ x i τ O, r.2.SendsAt x i τ → O ∈ r.2.releasesAt i → r.2.point.HonestAt x τ →
    ∀ y k t, r.2.events[k]? = some (.deliver y O t) → t < τ →
      ∀ o ∈ O.parts, ¬ futureSlot {Reads.atCut r y k with time := t} o

theorem noEarlyCopy_iff (r : (epbsSystem ep V).Run) : NoEarlyCopy r ↔
    ∀ x i τ O, r.2.SendsAt x i τ → O ∈ r.2.releasesAt i → r.2.point.HonestAt x τ →
      ∀ y k t, r.2.events[k]? = some (.deliver y O t) → t < τ →
        ∀ o ∈ O.parts, ¬ futureSlot {Reads.atCut r y k with time := t} o := Iff.rfl

/-- A future-slot part of a delivered copy of an object released by a node honest at its
release is impossible when the object is signed by that node: unforgeability puts an
earlier release of the same object before the delivery, and honest releases name no
slot beyond their release time. -/
theorem not_futureSlot_of_signed {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {x : V} {i : Nat} {τ : Time} {O : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hs : r.2.SendsAt x i τ) (hO : O ∈ r.2.releasesAt i) (hx : r.2.point.HonestAt x τ)
    (hsig : O.signer? = some (r.2.ownKey x)) {y : V} {k : Nat} {t : Time}
    (he : r.2.events[k]? = some (.deliver y O t)) :
    ∀ o ∈ O.parts, ¬ futureSlot {Reads.atCut r y k with time := t} o := by
  sorry

/-- An honest send or admission leaves the node in a released object at the same event: an
emission in its own signed object, an admission in the relay wrapper of the event's gossip.

Open: a HEAD emitted by a call inside `recordOwn` of the last duty of an event (the own
envelope at `.release`, or the tick's `.retry`) stays in the outbox until the node's next event.
Such an emission is believed impossible (the own envelope and its sample can only make the
current slot's FULL child selectable, which does not newly enable an early vote), but this is
not yet proved; if it were possible the release would slip to the next tick. -/
theorem released_of_sendOrAdmit {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {x : V} {i : Nat} {m : Message (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hs : SendOrAdmitAt r x i m) :
    r.2.SendsAt x i (evtTime r i) ∧ ∃ O ∈ r.2.releasesAt i, ∃ o ∈ O.parts,
      o.msg = .data (.ac m) ∧ authentic o m ∧
      ∀ y k t, r.2.events[k]? = some (.deliver y O t) → evtTime r i ≤ t →
        ¬ futureSlot {Reads.atCut r y k with time := t} o := by
  sorry

/-- **Message row of NetService from Healthy**, given `NoEarlyCopy`. -/
theorem netService_message {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g : Time} (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hne : NoEarlyCopy r) {z : Time} (hz : z ≤ r.2.horizon) :
    ∀ x i m, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i m →
    ∀ y j, r.2.point.HonestAt y (evtTime r j) → IsCall r y j → evtTime r j ≤ z →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
      ∃ k ≤ j, (MsgCallAt r y k m ∨ (epbsAC (Family.params (Reads.atCut r y k))).holdsMsg
        (Reads.atCut r y k).node.ac m) ∧
        evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC := by
  sorry

end Consensus.EpbsGoldilocks

end
