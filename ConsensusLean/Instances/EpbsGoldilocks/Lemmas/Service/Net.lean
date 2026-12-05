module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Carried
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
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
is constrained; signed forwarding is meant to supply one. -/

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

/-- An honest send or admission is at a tick or delivery of the node: a restart's only call is
the restart call, which emits nothing. -/
theorem released_of_sendOrAdmit {r : (epbsSystem ep V).Run} {x : V} {i : Nat}
    {m : Message (Fintype.card V)} (hs : SendOrAdmitAt r x i m) :
    r.2.SendsAt x i (evtTime r i) := by
  obtain ⟨-, -, e, he, ℓ, hc, hcase⟩ := hs
  unfold eventLog at he
  cases hev : r.2.events[i]? with
  | none => rw [hev] at he; cases he
  | some ev =>
    rw [hev] at he
    have ht : evtTime r i = ev.time := evtTime_of_getElem hev
    cases ev with
    | tick v t =>
      dsimp only at he
      split_ifs at he with hxv
      · subst hxv; rw [ht]; exact Or.inl hev
      · cases he
    | deliver v o t =>
      dsimp only at he
      split_ifs at he with hxv
      · subst hxv; rw [ht]; exact Or.inr ⟨o, hev⟩
      · cases he
    | restart v t =>
      dsimp only at he
      split_ifs at he with hxv
      · exfalso
        simp only [CallLog.restartLog, CallLog.entries, Goldilocks.Node.restart, List.map_cons,
          List.map_nil, List.mem_singleton] at he
        subst he
        cases hc
        rcases hcase with ⟨em, hem, -⟩ | ⟨hne, -⟩
        · simp only [Goldilocks.ACInterface.step, epbsAC] at hem
          exact List.not_mem_nil hem
        · exact hne rfl
      · cases he

/-- A released object is signed by its releaser or unsigned (gossip). -/
theorem release_signer {r : (epbsSystem ep V).Run} {y : V} {k : Nat} {t : Time}
    (hs : r.2.SendsAt y k t) {O : (Model.protoOf (epbsFamily ep) r.1).Object}
    (hO : O ∈ r.2.releasesAt k) : O.signer? = none ∨ O.signer? = some (r.2.ownKey y) := by
  rcases hs with he | ⟨o, he⟩ <;> simp only [Model.Run.releasesAt, he] at hO
  · exact r.2.tick_signer _ y t hO
  · exact r.2.deliver_signer _ y o t hO

/-- A carried AC message of a released object is in its releaser's `seen` after the event.
Restricted to AC messages: a carried forwarding wrapper need not be in `seen`. Supplied by
`release_carried_seen_own` (Lemmas/AC/OwnCarriedRun.lean, an FG-layer module). -/
def ReleaseCarriedSeen (r : (epbsSystem ep V).Run) : Prop :=
  ∀ (y : V) (k : Nat) (t : Time), r.2.SendsAt y k t →
    ∀ O : (Model.protoOf (epbsFamily ep) r.1).Object, O ∈ r.2.releasesAt k →
    ∀ o : Object (Fintype.card V), o ∈ O.carried → ∀ m : Message (Fintype.card V),
      o.msg = .data (.ac m) → o ∈ (Reads.atCut r y (k+1)).seen

theorem releaseCarriedSeen_iff (r : (epbsSystem ep V).Run) : ReleaseCarriedSeen r ↔
    ∀ (y : V) (k : Nat) (t : Time), r.2.SendsAt y k t →
      ∀ O : (Model.protoOf (epbsFamily ep) r.1).Object, O ∈ r.2.releasesAt k →
      ∀ o : Object (Fintype.card V), o ∈ O.carried → ∀ m : Message (Fintype.card V),
        o.msg = .data (.ac m) → o ∈ (Reads.atCut r y (k+1)).seen := Iff.rfl

theorem sendsAt_time {r : (epbsSystem ep V).Run} {y : V} {k : Nat} {t : Time}
    (hs : r.2.SendsAt y k t) : evtTime r k = t ∧ k < r.2.events.length := by
  rcases hs with he | ⟨o, he⟩ <;>
    exact ⟨by rw [evtTime_of_getElem he]; rfl, (List.getElem?_eq_some_iff.mp he).1⟩

/-- Every part of an object an honest node releases that is signed by a key honest at the release
is not of a future slot at the release. To be supplied by lane H2. -/
def OwnPartsNow (r : (epbsSystem ep V).Run) : Prop :=
  ∀ x j t (O : (Model.protoOf (epbsFamily ep) r.1).Object), r.2.point.HonestAt x t →
    r.2.SendsAt x j t → O ∈ r.2.releasesAt j →
    ∀ o ∈ O.parts, ∀ k ro, o.auth = .signed k ro → r.2.key k ∉ r.2.faultyAt t →
      ¬ futureSlot {Reads.atCut r x j with time := t} o

theorem ownPartsNow_iff (r : (epbsSystem ep V).Run) : OwnPartsNow r ↔
    ∀ x j t (O : (Model.protoOf (epbsFamily ep) r.1).Object), r.2.point.HonestAt x t →
      r.2.SendsAt x j t → O ∈ r.2.releasesAt j →
      ∀ o ∈ O.parts, ∀ k ro, o.auth = .signed k ro → r.2.key k ∉ r.2.faultyAt t →
        ¬ futureSlot {Reads.atCut r x j with time := t} o := Iff.rfl

/-- No object in a node's `seen` is of a future slot at its clock. To be supplied by lane H2 or
proved here. -/
def SeenNotFuture (r : (epbsSystem ep V).Run) : Prop :=
  ∀ v k, ∀ o ∈ (Reads.atCut r v k).seen, ¬ futureSlot (Reads.atCut r v k) o

theorem seenNotFuture_iff (r : (epbsSystem ep V).Run) : SeenNotFuture r ↔
    ∀ v k, ∀ o ∈ (Reads.atCut r v k).seen, ¬ futureSlot (Reads.atCut r v k) o := Iff.rfl

/-- Not being of a future slot persists to any later clock, of any node. -/
theorem not_futureSlot_mono {p : Model.Public} {L U : Local ep p} {o : Object p.n}
    (h : ¬ futureSlot L o) (ht : L.time ≤ U.time) : ¬ futureSlot U o := by
  have hs : (params L).slot L.time ≤ (params U).slot U.time := clock_slot_mono ht
  rintro (⟨v, hv, hlt⟩ | ⟨v, hv, hlt⟩ | ⟨i, hi, hlt⟩)
  · exact h (Or.inl ⟨v, hv, lt_of_le_of_lt hs hlt⟩)
  · exact h (Or.inr (Or.inl ⟨v, hv, lt_of_le_of_lt hs hlt⟩))
  · exact h (Or.inr (Or.inr ⟨i, hi, lt_of_le_of_lt hs hlt⟩))

/-- A node's key at every cut is its own key. -/
theorem atCut_key (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    (Reads.atCut r y k).key = r.2.ownKey y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold Reads.atCut at ih ⊢
    cases he : r.2.events[k]? with
    | none =>
      have hw : r.2.stateBefore (k + 1) = r.2.stateBefore k := by
        simp [Model.Run.stateBefore, List.take_add_one, he]
      rw [hw]; exact ih
    | some e =>
      rw [r.2.stateBefore_succ he]
      cases e with
      | tick v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          cases hw : r.1.awake y t
          · rw [r.2.tick_of_asleep _ y t hw]; exact ih
          · rw [r.2.tick_of_awake _ y t hw]
            exact ((releaseAll_key r.2 _ _ _).trans (runDuties_key r.2 y _ _)).trans ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | deliver v o t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          rw [r.2.deliver_eq _ y o t]
          exact ((releaseAll_key r.2 _ _ _).trans (runDuties_key r.2 y _ _)).trans ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih
      | restart v t =>
        by_cases hy : y = v
        · subst hy
          simp only [Model.Run.step, Function.update_self]
          exact ih
        · simpa only [Model.Run.step, Function.update_of_ne hy] using ih

/-- A carried part, or the object itself, of a release by honest `x` at event `j` is not of a
future slot at the release: it is in `x`'s `seen` after the event or signed by `x`. -/
theorem not_futureSlot_at_release {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hop : OwnPartsNow r) (hsn : SeenNotFuture r) {x : V} {j : Nat} {t : Time}
    (hx : r.2.point.HonestAt x t) (hs : r.2.SendsAt x j t)
    {O : (Model.protoOf (epbsFamily ep) r.1).Object} (hO : O ∈ r.2.releasesAt j)
    (hsig : O.signer? = some (r.2.ownKey x)) {o : Object (Fintype.card V)}
    (ho : o ∈ O.carried ∨ o = O) :
    ¬ futureSlot {Reads.atCut r x j with time := t} o := by
  have hkx : r.2.key (r.2.ownKey x) = x := r.2.key.apply_symm_apply x
  have hxk : r.2.key (r.2.ownKey x) ∉ r.2.faultyAt t := by
    rw [hkx]; exact hx
  have own : ∀ o' ∈ O.parts, o'.signer? = some (r.2.ownKey x) →
      ¬ futureSlot {Reads.atCut r x j with time := t} o' := by
    intro o' ho' hs'
    rcases ha : o'.auth with ⟨k, ro⟩ | _
    · have hk : k = r.2.ownKey x := by
        simp only [Model.Obj.signer?, ha, Option.some.injEq] at hs'; exact hs'
      subst hk
      exact (ownPartsNow_iff r).mp hop x j t O hx hs hO _ ho' _ ro ha hxk
    · simp [Model.Obj.signer?, ha] at hs'
  rcases ho with ho | ho
  · rcases (owned_iff _ _).mp (carried_seen_of_release r hs hO o ho) with h | h
    · have := (seenNotFuture_iff r).mp hsn x (j + 1) o h
      refine not_futureSlot_mono this ?_
      rw [atCut_time_of_sends hv hs]
    · exact own o (Model.Obj.Contains.step ho (Model.Obj.Contains.refl o))
        (h.trans (congrArg some (atCut_key r x (j + 1))))
  · subst ho
    exact own o (Model.Obj.Contains.refl o) hsig

/-- **A carried part, or the object itself, of an honestly released signed object is not of a
future slot at any delivery.** Before the honest release, `Valid.unforgeable` gives an earlier
honest release by the signer (honest at every earlier time); at or after it, the release itself;
either is not of a later slot than the delivery (`not_futureSlot_at_release`). -/
theorem not_futureSlot_of_released {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hop : OwnPartsNow r) (hsn : SeenNotFuture r) {x : V} {i : Nat} {τ : Time}
    (hx : r.2.point.HonestAt x τ) (hsend : r.2.SendsAt x i τ)
    {O : (Model.protoOf (epbsFamily ep) r.1).Object} (hO : O ∈ r.2.releasesAt i)
    (hsig : O.signer? = some (r.2.ownKey x)) {o : Object (Fintype.card V)}
    (ho : o ∈ O.carried ∨ o = O)
    {y : V} {k : Nat} {t : Time} (he : r.2.events[k]? = some (.deliver y O t)) :
    ¬ futureSlot {Reads.atCut r y k with time := t} o := by
  by_cases hτt : τ ≤ t
  · exact not_futureSlot_mono (not_futureSlot_at_release hv hop hsn hx hsend hO hsig ho) hτt
  · have hxt : r.2.point.HonestAt x t := honestAt_of_le (le_of_lt (not_le.mp hτt)) hx
    have hsg : r.2.signerOf O = some x := by
      simp only [Model.Run.signerOf, hsig, Option.map_some]
      exact congrArg some (r.2.key.apply_symm_apply x)
    obtain ⟨j, t', hjk, hs', hO'⟩ :=
      hv.unforgeable k y O t he O (Model.Obj.Contains.refl O) x hsg hxt
    have ht' : t' ≤ t := by
      have h1 := (sendsAt_time hs').1
      have h2 : evtTime r k = t := evtTime_of_getElem he
      rw [← h1, ← h2]
      exact evtTime_mono hv hjk.le (List.getElem?_eq_some_iff.mp he).1
    exact not_futureSlot_mono (not_futureSlot_at_release hv hop hsn
      (honestAt_of_le ht' hxt) hs' hO' hsig ho) ht'

/-- **Message row of NetService from Healthy**, given `NoEarlyCopy` and `ReleaseCarriedSeen`. -/
theorem netService_message {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g : Time} (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hne : NoEarlyCopy r) (hcs : ReleaseCarriedSeen r) {z : Time} (hz : z ≤ r.2.horizon) :
    ∀ x i m, r.2.point.HonestAt x (evtTime r i) → SendOrAdmitAt r x i m →
    ∀ y j, r.2.point.HonestAt y (evtTime r j) → IsCall r y j → evtTime r j ≤ z →
      deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j →
      ∃ k ≤ j, (MsgCallAt r y k m ∨ (epbsAC (Family.params (Reads.atCut r y k))).holdsMsg
        (Reads.atCut r y k).node.ac m) ∧
        evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC := by
  intro x i m hx hsa y j hy hc hzj hd
  have hsend := released_of_sendOrAdmit hsa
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
        msgCallAt_of_seen r y ((releaseCarriedSeen_iff r).mp hcs _ _ _ hsk _ hOk _ hcar _ hm) hm ha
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
