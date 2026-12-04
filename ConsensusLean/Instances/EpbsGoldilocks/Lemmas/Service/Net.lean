module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Carried
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith

public section

/-! # NetService from Healthy: the message row

`NoEarlyCopy` is the one premise beyond the regime: every honest send or admission has a
designated publication (`Designated`, as stock Goldilocks's `VotePublication`) of which no copy
delivered before the release has its part saying the message dropped as of a future slot.
Without it the message row fails (a faulty ballot relayed in an unsigned wrapper that the
scheduler delivered earlier, in the slot before the ballot's). Only the designated publication
is constrained; signed forwarding is meant to supply one.

Open obligations are stated as lemmas with `sorry` and listed in the module's sorry report. -/

namespace Consensus.EpbsGoldilocks

open Family Wire

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- A designated publication of an honest send or admission of `m` at event `i`: an object `O`
released at `i`, not an FG attestation, with a part `o` saying `m` that is the sender's own
signed emission (with its message call) or carried, and that no delivery of `O` at or after
the release drops as of a future slot. Stock Goldilocks designates the first release of the
self-signed stamped forward (`VotePublication`, Lemmas/Growing/Obligations/Network/Service.lean). -/
def Designated (r : (epbsSystem ep V).Run) (x : V) (i : Nat) (m : Message (Fintype.card V))
    (O : (Model.protoOf (epbsFamily ep) r.1).Object) (o : Object (Fintype.card V)) : Prop :=
  O ∈ r.2.releasesAt i ∧ ¬ (Model.protoOf (epbsFamily ep) r.1).isFGAtt O ∧ o ∈ O.parts ∧
    o.msg = .data (.ac m) ∧ authentic o m ∧
    (∀ y k t, r.2.events[k]? = some (.deliver y O t) → evtTime r i ≤ t →
      ¬ futureSlot {Reads.atCut r y k with time := t} o) ∧
    ((O.signer? = some (r.2.ownKey x) ∧ MsgCallAt r x i m) ∨ o ∈ O.carried)

theorem designated_iff (r : (epbsSystem ep V).Run) (x : V) (i : Nat) (m) (O) (o) :
    Designated r x i m O o ↔ O ∈ r.2.releasesAt i ∧
      ¬ (Model.protoOf (epbsFamily ep) r.1).isFGAtt O ∧ o ∈ O.parts ∧
      o.msg = .data (.ac m) ∧ authentic o m ∧
      (∀ y k t, r.2.events[k]? = some (.deliver y O t) → evtTime r i ≤ t →
        ¬ futureSlot {Reads.atCut r y k with time := t} o) ∧
      ((O.signer? = some (r.2.ownKey x) ∧ MsgCallAt r x i m) ∨ o ∈ O.carried) := Iff.rfl

/-- Every honest send or admission of `m` at event `i` has a designated publication with no
earlier delivered copy whose part saying `m` is dropped as of a future slot. Only the selected
publication is constrained: other released carriers of `m` (unsigned gossip) may have early
copies. -/
def NoEarlyCopy (r : (epbsSystem ep V).Run) : Prop :=
  ∀ x i m, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i m →
    ∃ O o, Designated r x i m O o ∧
      ∀ y k t, r.2.events[k]? = some (.deliver y O t) → t < evtTime r i →
        ¬ futureSlot {Reads.atCut r y k with time := t} o

theorem noEarlyCopy_iff (r : (epbsSystem ep V).Run) : NoEarlyCopy r ↔
    ∀ x i m, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i m →
      ∃ O o, Designated r x i m O o ∧
        ∀ y k t, r.2.events[k]? = some (.deliver y O t) → t < evtTime r i →
          ¬ futureSlot {Reads.atCut r y k with time := t} o := Iff.rfl

/-- The part saying an honestly sent or admitted message `m`, in a delivered copy of an
object signed by its honest releaser, is not of a future slot at the delivery: unforgeability
puts an earlier release of the same object before the delivery, and an honest node sends or
admits no ballot of a slot after its clock. Open. -/
theorem not_futureSlot_of_signed {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {x : V} {i : Nat} {m : Message (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hsa : SendOrAdmitAt r x i m)
    {O : (Model.protoOf (epbsFamily ep) r.1).Object} (hO : O ∈ r.2.releasesAt i)
    (hsig : O.signer? = some (r.2.ownKey x)) {o : Object (Fintype.card V)} (ho : o ∈ O.parts)
    (hm : o.msg = .data (.ac m)) {y : V} {k : Nat} {t : Time}
    (he : r.2.events[k]? = some (.deliver y O t)) :
    ¬ futureSlot {Reads.atCut r y k with time := t} o := by
  sorry

theorem honestAt_of_le {r : (epbsSystem ep V).Run} {y : V} {t u : Time} (hu : u ≤ t)
    (h : r.2.point.HonestAt y t) : r.2.point.HonestAt y u :=
  fun hf => h (r.2.faultyAt_mono hu hf)

section Times

variable {r : (epbsSystem ep V).Run}

theorem evtTime_nonneg (hv : (epbsSystem ep V).Valid r) (k : Nat) : 0 ≤ evtTime r k := by
  unfold evtTime
  simp only [Model.Run.cutTime]
  split
  · rename_i e he
    exact (hv.in_horizon e (List.mem_of_getElem? he)).1
  · exact le_refl 0

theorem evtTime_mono (hv : (epbsSystem ep V).Valid r) {k k' : Nat} (h : k ≤ k')
    (hk' : k' < r.2.events.length) : evtTime r k ≤ evtTime r k' :=
  ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono (k+1) (k'+1)
    (by omega) hk'

theorem lt_of_evtTime_lt (hv : (epbsSystem ep V).Valid r) {k k' : Nat}
    (hk' : k' < r.2.events.length) (h : evtTime r k' < evtTime r k) : k' < k := by
  by_contra hc
  exact absurd (evtTime_mono hv (Nat.le_of_not_lt hc) hk') (not_le.mpr h)

theorem evtTime_of_getElem {k : Nat} {e} (he : r.2.events[k]? = some e) :
    evtTime r k = e.time := by
  simp only [evtTime, Model.Run.cutTime, he]

end Times

/-- Under Healthy, an honest non-attestation release at `τ ≥ 0` is held by every node honest at
`max τ g + Δ − 1`, if that time is within the horizon. -/
theorem held_of_healthy {r : (epbsSystem ep V).Run} {g : Time}
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {x : V} {O : (Model.protoOf (epbsFamily ep) r.1).Object} {τ : Time}
    (hs : r.2.releases x O τ) (hx : r.2.point.HonestAt x τ)
    (hnf : ¬ (Model.protoOf (epbsFamily ep) r.1).isFGAtt O) (hτ : 0 ≤ τ) {y : V}
    (hdh : max τ g + r.1.ΔAC - 1 ≤ r.2.horizon)
    (hy : r.2.point.HonestAt y (max τ g + r.1.ΔAC - 1)) :
    CommLog.Held r.2.point r.2.log y O (max τ g + r.1.ΔAC - 1) := by
  obtain ⟨hp, ⟨-, haw⟩, -⟩ := hh
  have hd := (Model.sysOf_delivers_iff (O := epbsSchema) (F := epbsFamily ep) r.2 _ _ _).mp hp
  have := hd.msgs x O τ hs hx hnf y (max τ g) (le_max_left _ _)
    (by rw [max_eq_left (le_max_right τ g)]; exact hdh)
    (by rw [max_eq_left (le_max_right τ g)]; exact hdh)
    (by rw [max_eq_left (le_max_right τ g)]; exact hy)
    (by
      rw [max_eq_left (le_max_right τ g)]
      intro u hu hu'
      refine haw y u ?_ (hu'.trans hdh) (honestAt_of_le hu' hy)
      exact max_le ((le_max_right τ g).trans hu) (hτ.trans ((le_max_left τ g).trans hu)))
  rwa [max_eq_left (le_max_right τ g)] at this

/-- An honest send or admission leaves the node in a released object at the same event: an
emission in its own signed object, an admission in the relay wrapper of the event's gossip.

Open. Its engine step will take lane H's `final_recordOwn_outbox_stable` (a final `recordOwn`
of an event leaves the outbox unchanged) as a named hypothesis. -/
theorem released_of_sendOrAdmit {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {x : V} {i : Nat} {m : Message (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hs : SendOrAdmitAt r x i m) :
    r.2.SendsAt x i (evtTime r i) ∧ ∃ O o, Designated r x i m O o := by
  sorry

/-- A released object is signed by its releaser or unsigned (gossip). Open. -/
theorem release_signer {r : (epbsSystem ep V).Run} {y : V} {k : Nat} {t : Time}
    (hs : r.2.SendsAt y k t) {O : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hO : O ∈ r.2.releasesAt k) : O.signer? = none ∨ O.signer? = some (r.2.ownKey y) := by
  rcases hs with he | ⟨o, he⟩ <;> simp only [Model.Run.releasesAt, he] at hO
  · exact r.2.tick_signer _ y t hO
  · exact r.2.deliver_signer _ y o t hO

/-- A carried AC message of a released object is in its releaser's `seen` after the event.
Restricted to AC messages: a carried forwarding wrapper need not be in `seen`. Carried objects in
`seen` are covered by `carried_seen_of_release`. Open: the node's own signed AC emission carried
by its signed forward. It was recorded into `seen` by the release of the emission itself earlier
in the same draining duty (the outbox precedes the forwards), which needs the engine's release
order and the `releasable` check tied to the protocol's `seen`. -/
theorem release_carried_seen {r : (epbsSystem ep V).Run}
    {y : V} {k : Nat} {t : Time} (hs : r.2.SendsAt y k t)
    {O : (Model.protoOf (epbsFamily ep) r.1).Object} (hO : O ∈ r.2.releasesAt k)
    {o : Object (Fintype.card V)} (ho : o ∈ O.carried) {m : Message (Fintype.card V)}
    (_hm : o.msg = .data (.ac m)) : o ∈ (Reads.atCut r y (k+1)).seen := by
  rcases (owned_iff _ _).mp (carried_seen_of_release r hs hO o ho) with h | _
  · exact h
  · sorry

theorem sendsAt_time {r : (epbsSystem ep V).Run} {y : V} {k : Nat} {t : Time}
    (hs : r.2.SendsAt y k t) : evtTime r k = t ∧ k < r.2.events.length := by
  rcases hs with he | ⟨o, he⟩ <;>
    exact ⟨by rw [evtTime_of_getElem he]; rfl, (List.getElem?_eq_some_iff.mp he).1⟩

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
  intro x i m hx hsa y j hy hc hzj hd
  have hsend := (released_of_sendOrAdmit hv hx hsa).1
  obtain ⟨O, o, ⟨hO, hnf, ho, hm, ha, hnfut, hcase⟩, hearly⟩ :=
    (noEarlyCopy_iff r).mp hne x i m hx hsa
  have hi := (sendsAt_time hsend).2
  have hτ := evtTime_nonneg hv i
  generalize hτdef : evtTime r i = τ at hx hsend hτ hnfut hearly hd ⊢
  have hj : j < r.2.events.length := hc.1
  -- the deadline is at least `max τ g + Δ`
  have hge : ∀ k, max τ g + r.1.ΔAC ≤ deadline r y k (max τ g) r.1.ΔAC := by
    intro k
    unfold deadline
    cases lastRestart r y k with
    | none => exact le_refl _
    | some w =>
      simp only [Option.elim]
      linarith [le_max_left (max τ g) w]
  have hdj : max τ g + r.1.ΔAC - 1 < evtTime r j := by
    have := hge j
    linarith
  have hjh : evtTime r j ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (j+1) hj
  have hheld := held_of_healthy hh ⟨i, hsend, hO⟩ hx hnf hτ (by linarith)
    (honestAt_of_le hdj.le hy)
  obtain ⟨t', ht', hsr, -⟩ := hheld
  -- a call at time at most `d`, at or before `j`, meets every later deadline
  have finish : ∀ k', evtTime r k' ≤ max τ g + r.1.ΔAC - 1 → MsgCallAt r y k' m →
      ∃ k ≤ j, (MsgCallAt r y k m ∨ (epbsAC (Family.params (Reads.atCut r y k))).holdsMsg
        (Reads.atCut r y k).node.ac m) ∧ evtTime r k < deadline r y k (max τ g) r.1.ΔAC := by
    intro k' hk' hcall
    obtain ⟨_, ⟨hkl, -⟩, -⟩ := id hcall
    refine ⟨k', (lt_of_evtTime_lt hv hkl (lt_of_le_of_lt hk' hdj)).le, Or.inl hcall, ?_⟩
    have := hge k'
    linarith
  rcases hsr with ⟨k, hsk, hOk⟩ | ⟨k, hek⟩
  · obtain ⟨htk, hkl⟩ := sendsAt_time hsk
    rcases hcase with ⟨hsig, hcall⟩ | hcar
    · -- the sender's own signed object: only the sender itself releases it
      have hyx : y = x := by
        rcases release_signer hsk hOk with h | h <;> rw [hsig] at h
        · cases h
        · exact (r.2.key.symm.injective (Option.some.inj h)).symm
      subst hyx
      refine finish i ?_ hcall
      rw [hτdef]
      have h1 : (0:Int) + 1 ≤ r.1.ΔAC := Int.add_one_le_of_lt r.1.ΔAC_pos
      linarith [le_max_left τ g]
    · obtain ⟨k', hk', hcall⟩ :=
        msgCallAt_of_seen r y (release_carried_seen hsk hOk hcar hm) hm ha
      exact finish k' ((evtTime_mono hv (Nat.lt_succ_iff.mp hk') hkl).trans (htk ▸ ht')) hcall
  · have htk : evtTime r k = t' := evtTime_of_getElem hek
    have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hek).1
    rcases msgCallAt_of_deliver hv hek ho hm ha with ⟨k', hk', hcall⟩ | hfut
    · exact finish k' ((evtTime_mono hv hk' hkl).trans (htk ▸ ht')) hcall
    · exfalso
      by_cases hlt : t' < τ
      · exact hearly y k t' hek hlt hfut
      · exact hnfut y k t' hek (not_lt.mp hlt) hfut

end Consensus.EpbsGoldilocks

end
