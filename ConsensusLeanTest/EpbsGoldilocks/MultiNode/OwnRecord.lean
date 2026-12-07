module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Inv
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Store
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot

@[expose] public section

/-! # Own-object recording does not replay carried parts

A node records an object it releases itself (`Family.recordOwn`) by admitting that object alone,
then retrying, then (for its own envelope) its sample and another retry; the carried parts only
authenticate and back the object. Node-local regression tests on the two-key parameters
(`pub2`, keys `k0` and `k1`, genesis root `0`), with `k0` Byzantine:

* `own_release_skips_carried_after_restart`. Node `k1` receives a wrapper `oW` signed by `k0`
  that carries `k0`'s slot-2 item `x` whose parent, `k0`'s slot-1 item `P`, it does not hold: `x`
  waits in `pending`, `oW` is seen. A restart clears `pending`. `P` arrives and is admitted;
  nothing retries `x`. Its own slot-3 proposal carries `oW`, and recording it leaves `x`
  unadmitted although `x`'s parent is now held: `x` waits until it is served again. (Replaying
  the carried parts would accept the foreign `x` before the node's own proposal, at the time of
  that proposal: a same-time FG call ahead of the tick's own block, claims C0.4.) The
  run-level shape: two validators, `k0` faulty, `P` at slot 1, `x` at slot 2, `k1` asleep at
  time 8, restarting at 9, proposing slot 3 at 12.
* `own_sample_retries_pending`. Node `k0` has admitted its slot-1 item `P` on genesis. A pending
  slot-2 item of `k1` that binds `P` FULL waits for `P`'s envelope and its sample. Node `k0`
  (`P`'s builder) records its own envelope; the envelope alone does not unblock the item, the
  sample does, and the retry after it admits it.
* `own_sample_future_child_ignored`. The same item retried at time `4`, a slot before its own:
  receipt ignores it as of a future slot, before marking it seen, so it reaches no FG call and a
  copy delivered in its slot is processed normally.
* `future_head_ignored_then_admitted`. A HEAD ballot of the next slot is ignored on receipt,
  without being seen, and a copy delivered in its slot is seen and handled.
* `receive_skips_deferred_parts`. A slot-2 item `x` waiting for its parent carries a slot-3 item
  `f`, ignored at delivery at time `8`. The receive duty of the tick of time `12`, before `.attest`,
  does not process `x`'s parts again, so `f` stays unseen and unstored (before deferred items
  were kept apart from fresh deliveries, it was admitted there: a same-time FG call ahead of the
  tick's `.attest`).
* `deferred_item_retried_when_parent_lands`. Without a restart, the waiting `x` is taken by the
  retry after its parent `P` is delivered and admitted: it is seen and the queue is empty (no FG
  store lookup is claimed). -/

namespace Consensus.EpbsGoldilocks.MultiNode.OwnRecord

open Goldilocks Model Kit

/-! ## Store and node lemmas -/

section Store

variable {P : Goldilocks.Params} {ACP : Type}

theorem onAttestation_blocks (st : Store P ACP) (a : FG.Att P.n) :
    (st.onAttestation a).blocks = st.blocks := by
  unfold Store.onAttestation; split <;> rfl

theorem addAtts_blocks (st : Store P ACP) (l : List (FG.Att P.n)) :
    (st.addAtts l).blocks = st.blocks := by
  unfold Store.addAtts
  induction l generalizing st with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    unfold Store.onAttestation; split <;> rfl

theorem updateFinality_blocks (st : Store P ACP) (σ : FG.ChainState P.n) :
    (st.updateFinality σ).blocks = st.blocks := by
  classical
  unfold Store.updateFinality
  dsimp only
  split <;> (try split_ifs) <;> split <;> (try split_ifs) <;> rfl

theorem onBlock_blocks {st st' : Store P ACP} {B : NodeBlock P ACP} (h : st.onBlock B = some st') :
    st'.blocks = Function.update st.blocks B.root (some B) := by
  classical
  unfold Store.onBlock at h
  split at h
  · cases h
  split_ifs at h
  split at h
  · cases h
  cases h
  rw [addAtts_blocks]; exact updateFinality_blocks _ _

theorem node_onBlock_blocks {A : NodeAC P} (self : Fin P.n) (st : NodeState A) (t : Time)
    (B : A.Blk) {r : Nat} (hr : r ≠ B.root) :
    (Node.onBlock self st t B).1.fg.blocks r = st.fg.blocks r := by
  unfold Node.onBlock
  split
  · rfl
  split
  · rfl
  rename_i fg' h
  change fg'.blocks r = _
  rw [onBlock_blocks h, Function.update_of_ne hr]

/-- `on_block` of a future-slot block makes no call. -/
theorem node_onBlock_future {A : NodeAC P} (self : Fin P.n) (st : NodeState A) (t : Time)
    (B : A.Blk) (h : P.slotOf t < B.slot) : Node.onBlock self st t B = (st, []) := by
  unfold Node.onBlock
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

end Store

section Local

/-- The FG store of a node, at the run's fixed parameters (the type does not depend on the
node's key). -/
noncomputable def fgOf (L : Loc) : Store sp2.toParams (Header sp2.n) := L.node.fg

theorem blocks1_root (B : Blk) : blocks1 B B.root = some B := Function.update_self ..

theorem ite_cert {c : Prop} {_ : Decidable c} (U : Loc) (r : List (Wire.Object pub2.n))
    (x : List (Nat × PaymentEvidence pub2.n))
    (y : List (Bid pub2.n × Nat)) :
    (if c then {U with relay := r, certificates := x, reservations := y}
      else U).pending = U.pending ∧
    (if c then {U with relay := r, certificates := x, reservations := y} else U).time = U.time ∧
    (if c then {U with relay := r, certificates := x, reservations := y} else U).key = U.key ∧
    (if c then {U with relay := r, certificates := x, reservations := y} else U).seen = U.seen ∧
    fgOf (if c then {U with relay := r, certificates := x, reservations := y} else U) = fgOf U := by
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem release_eq (L : Loc) : (Family.release L).node = L.node ∧
    (Family.release L).seen = L.seen ∧ (Family.release L).pending = L.pending ∧
    (Family.release L).time = L.time ∧ (Family.release L).key = L.key := by
  classical
  unfold Family.release
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem fgOf_release (L : Loc) : fgOf (Family.release L) = fgOf L := by
  unfold fgOf; rw [(release_eq L).1]

open Classical in
theorem retry_stuck (L : Loc) (h : ∀ e ∈ L.pending, Family.missingDependency L e.1) (k : Nat) :
    Family.retry k L = L := by
  classical
  cases k with
  | zero => rfl
  | succ k =>
    unfold Family.retry
    rw [List.find?_eq_none.2 (fun e he => by simpa using h e he)]

theorem ingest_seen {L : Loc} {o : Wire.Object pub2.n} (h : o ∈ L.seen)
    (ds : List (Wire.Item pub2.n × Nat)) : Family.ingest L o ds = L := by
  classical
  by_cases hw : Wire.Forwarding o
  · exact Family.ingest_of_forwarding L ds hw
  unfold Family.ingest
  rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]

open Classical in
theorem ingest_missing {L : Loc} {o : Wire.Object pub2.n} (hn : o ∉ L.seen)
    (hf : ¬ Family.futureSlot L o) (hm : Family.missingDependency L o)
    (ds : List (Wire.Item pub2.n × Nat)) :
    Family.ingest L o ds = {L with pending :=
      if (o, ds) ∈ L.pending then L.pending else L.pending ++ [(o, ds)]} := by
  classical
  have hw : ¬ Wire.Forwarding o := by
    obtain ⟨i, hi, -⟩ := hm
    rintro ⟨_, h | ⟨_, h⟩⟩ <;> rw [hi] at h <;> cases h
  unfold Family.ingest
  rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_right_of_eq_false _ _ (eq_false hf),
    ite_eq_left_of_eq_true _ _ (eq_true hm)]

theorem ingest_forwarded {L : Loc} {o : Wire.Object pub2.n} (hn : o ∉ L.seen)
    (ho : o.msg = .data .forwarded) (ds : List (Wire.Item pub2.n × Nat)) :
    (Family.ingest L o ds).seen = o :: L.seen ∧ (Family.ingest L o ds).pending = L.pending ∧
      fgOf (Family.ingest L o ds) = fgOf L := by
  classical
  unfold Family.ingest
  rw [ite_eq_right_of_eq_false _ _
    (eq_false (by rintro ⟨_, h | ⟨_, h⟩⟩ <;> rw [ho] at h <;> cases h))]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_right_of_eq_false _ _
    (eq_false (Family.not_futureSlot_of_msg _ (by simp [ho]) (by simp [ho]) (by simp [ho]))),
    ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨i, hi, -⟩; rw [ho] at hi; cases hi))]
  dsimp only
  rw [ho]
  exact ⟨rfl, rfl, rfl⟩

open Classical in
/-- An object that is not deferred: the queue stays, and the FG store changes at most at the
root of the object's own item. -/
theorem ingest_frame (L : Loc) (o : Wire.Object pub2.n) (ds : List (Wire.Item pub2.n × Nat))
    (hm : ¬ Family.missingDependency L o) :
    (Family.ingest L o ds).pending = L.pending ∧
      (Family.ingest L o ds).time = L.time ∧ (Family.ingest L o ds).key = L.key ∧
      ((Family.ingest L o ds).seen = L.seen ∨ (Family.ingest L o ds).seen = o :: L.seen) ∧
      ∀ r, (∀ i d, o.msg = .item i → ds.lookup i = some d →
        r ≠ Wire.taggedRoot ep2.genesisRoot d) →
        (fgOf (Family.ingest L o ds)).blocks r = (fgOf L).blocks r := by
  classical
  by_cases hs : o ∈ L.seen
  · rw [ingest_seen hs]; exact ⟨rfl, rfl, rfl, Or.inl rfl, fun _ _ => rfl⟩
  by_cases hf : Family.futureSlot L o
  · rw [Family.ingest_of_futureSlot L ds hf]; exact ⟨rfl, rfl, rfl, Or.inl rfl, fun _ _ => rfl⟩
  by_cases hw : Wire.Forwarding o
  · rw [Family.ingest_of_forwarding L ds hw]; exact ⟨rfl, rfl, rfl, Or.inl rfl, fun _ _ => rfl⟩
  unfold Family.ingest
  rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hf),
    ite_eq_right_of_eq_false _ _ (eq_false hm)]
  dsimp only
  rcases hmsg : o.msg with i | (m | a | _ | t | t) <;> dsimp only
  · rcases hau : o.auth with ⟨k, (_ | _ | s | _ | _ | _)⟩ | _ <;>
      try exact ⟨rfl, rfl, rfl, Or.inr rfl, fun _ _ => rfl⟩
    rcases hd : ds.lookup i with _ | d
    · exact ⟨rfl, rfl, rfl, Or.inr rfl, fun _ _ => rfl⟩
    dsimp only
    split
    · rw [(ite_cert _ _ _ _).1, (ite_cert _ _ _ _).2.1, (ite_cert _ _ _ _).2.2.1,
        (ite_cert _ _ _ _).2.2.2.1,
        (ite_cert _ _ _ _).2.2.2.2]
      refine ⟨rfl, rfl, rfl, Or.inr rfl, fun r hr => ?_⟩
      have hr' : r ≠ (i.beacon ep2.genesisRoot d k).root := hr i d rfl hd
      exact node_onBlock_blocks (A := epbsAC (Family.params L)) _ _ _ _ hr'
    · exact ⟨rfl, rfl, rfl, Or.inr rfl, fun _ _ => rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, Or.inr rfl, fun _ _ => rfl⟩
  · split
    · refine ⟨rfl, rfl, rfl, Or.inr rfl, fun r _ => ?_⟩
      exact congrFun (onAttestation_blocks _ _) r
    · exact ⟨rfl, rfl, rfl, Or.inr rfl, fun _ _ => rfl⟩
  · exact ⟨rfl, rfl, rfl, Or.inr rfl, fun _ _ => rfl⟩
  · exact absurd ⟨t, Or.inl hmsg⟩ hw
  · exact absurd ⟨t, Or.inr ⟨_, hmsg⟩⟩ hw

theorem node_onBlock_fg {A : NodeAC sp2.toParams} (self : Fin sp2.n) (st : NodeState A) (t : Time)
    (B : A.Blk) : (Node.onBlock self st t B).1.fg =
      if sp2.toParams.slotOf t < B.slot then st.fg else (st.fg.onBlock B).getD st.fg := by
  unfold Node.onBlock
  split
  · rfl
  split
  · rename_i h; rw [h]; rfl
  · rename_i fg' h; rw [h]; rfl

open Classical in
/-- Admitting an unseen, unblocked item that passes the wire checks: it is seen, and the FG store
is that of the stock `on_block`. -/
theorem ingest_admit {L : Loc} {o : Wire.Object pub2.n} {i : Wire.Item pub2.n} {k : Fin pub2.n}
    {s d : Nat} {ds : List (Wire.Item pub2.n × Nat)}
    (hn : o ∉ L.seen) (hf : ¬ Family.futureSlot L o) (hm : ¬ Family.missingDependency L o)
    (ho : o.msg = .item i)
    (ha : o.auth = .signed k (.proposer s)) (hd : ds.lookup i = some d)
    (hc : (L.node.fg.blocks (i.beacon ep2.genesisRoot d k).root).isNone ∧ i.slot = s ∧
      i.header.bid.slot = s ∧
      (∃ P, L.node.fg.blocks (Wire.parentRoot ep2.genesisRoot i.parent) = some P ∧
        (i.header.parentPayload = none ∨ i.header.parentPayload = some P.acPayload.bid.digest)) ∧
      (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts,
        x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
      (i.header.bid.builder = k ∨ Family.backed o.parts (.bid i.header.bid))) :
    o ∈ (Family.ingest L o ds).seen ∧ fgOf (Family.ingest L o ds) =
      if sp2.toParams.slotOf L.time < i.slot then fgOf L else
        ((fgOf L).onBlock (i.beacon ep2.genesisRoot d k)).getD (fgOf L) := by
  classical
  unfold Family.ingest
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
    rintro ⟨_, hfw | ⟨_, hfw⟩⟩ <;> rw [ho] at hfw <;> cases hfw))]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_right_of_eq_false _ _ (eq_false hf),
    ite_eq_right_of_eq_false _ _ (eq_false hm)]
  dsimp only
  rw [ho]
  dsimp only
  rw [ha, hd]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
  rw [(ite_cert _ _ _ _).2.2.2.1, (ite_cert _ _ _ _).2.2.2.2]
  exact ⟨List.mem_cons_self, node_onBlock_fg (A := epbsAC (Family.params L)) _ _ _ _⟩

open Classical in
/-- Admitting an unseen authentic AC message: it is seen, the node handles it, and the queue and
the FG store stay. -/
theorem ingest_data {L : Loc} {o : Wire.Object pub2.n} {m : Message pub2.n} (hn : o ∉ L.seen)
    (hf : ¬ Family.futureSlot L o)
    (hm : o.msg = .data (.ac m)) (ha : Wire.authentic o m) (ds : List (Wire.Item pub2.n × Nat)) :
    (Family.ingest L o ds).seen = o :: L.seen ∧
      (Family.ingest L o ds).node.ac = ((epbsAC (Family.params L)).step L.key L.node.ac
        (Node.frame L.node) L.time (.message m)).1 ∧
      (Family.ingest L o ds).node.fg = L.node.fg ∧ (Family.ingest L o ds).pending = L.pending ∧
      (Family.ingest L o ds).key = L.key ∧ (Family.ingest L o ds).time = L.time := by
  classical
  unfold Family.ingest
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
    rintro ⟨_, hfw | ⟨_, hfw⟩⟩ <;>
      first | cases hfw | (simp only [hm] at hfw; cases hfw)))]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_right_of_eq_false _ _ (eq_false hf),
    ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨i, hi, -⟩; rw [hm] at hi; cases hi))]
  dsimp only
  rw [hm]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

open Classical in
theorem retry_one {L : Loc} {e : Wire.Object pub2.n × List (Wire.Item pub2.n × Nat)}
    (hp : L.pending = [e]) (hm : ¬ Family.missingDependency L e.1) (k : Nat) :
    Family.retry (k + 1) L =
      Family.retry k (Family.release (Family.ingest {L with pending := []} e.1 e.2)) := by
  classical
  rw [Family.retry.eq_2, hp]
  simp [hm]

end Local

/-! ## A restart drops the queue; the own proposal does not replay it -/

section Restart

/-- A header with no declarations, no evidence, and the bid of builder `b` for slot `s`. -/
def hdr (pp : Option Nat) (s : Nat) (b : Fin pub2.n) : Header pub2.n :=
  ⟨pp, ⟨s, b, 0, 0⟩, ⟨∅, ∅⟩, []⟩

/-- `k0`'s slot-1 item on genesis, its slot-2 item `x` on it, and `k1`'s slot-3 item on it. -/
noncomputable def itP : Wire.Item pub2.n := ⟨none, 1, 0, [], hdr none 1 k0⟩
noncomputable def itX : Wire.Item pub2.n := ⟨some (hash2 itP), 2, 0, [], hdr none 2 k0⟩
noncomputable def itY : Wire.Item pub2.n := ⟨some (hash2 itP), 3, 0, [], hdr none 3 k1⟩

noncomputable def oP : Wire.Object pub2.n := .mk (.signed k0 (.proposer 1)) (.item itP) []
noncomputable def oX : Wire.Object pub2.n := .mk (.signed k0 (.proposer 2)) (.item itX) []
/-- A wrapper signed by `k0` that carries `x`. -/
noncomputable def oW : Wire.Object pub2.n := .mk (.signed k0 .fg) (.data .forwarded) [oX]
/-- `k1`'s own proposal, carrying what it has seen. -/
noncomputable def oY : Wire.Object pub2.n := .mk (.signed k1 (.proposer 3)) (.item itY) [oW, oP]

noncomputable abbrev dg (o : Wire.Object pub2.n) : List (Wire.Item pub2.n × Nat) :=
  digests (P := P2) hash2 o

theorem itX_ne_itY : itX ≠ itY := fun h => by
  have := congrArg Wire.Item.slot h; simp [itX, itY] at this

theorem parentRoot_P : Wire.parentRoot ep2.genesisRoot (some (hash2 itP)) = (blk itP).root := by
  simp [Wire.parentRoot, Wire.taggedRoot, blk, Wire.Item.beacon, ep2]

theorem parentRoot_P' {it : Wire.Item pub2.n} (h : it.parent = some (hash2 itP)) :
    Wire.parentRoot ep2.genesisRoot it.parent = (blk itP).root := by
  rw [h]; exact parentRoot_P

theorem blkP_parent : (blk itP).parent = some 0 := by
  simp [blk, Wire.Item.beacon, itP, Wire.parentRoot, ep2]

open Classical in
theorem lookup_self (it : Wire.Item pub2.n) (a : Auth pub2.n Role)
    (cs : List (Wire.Object pub2.n)) :
    (dg (.mk a (.item it) cs)).lookup it = some (hash2 it) := by
  change List.lookup it (((Obj.parts (.mk a (.item it) cs)).filterMap Obj.item?).map
    fun x => (x, hash2 x)) = _
  rw [Obj.parts_eq]
  simp [Obj.item?]

/-- `x` waits while its parent is not held. -/
theorem missing_oX {L : Loc} (h' : (fgOf L).blocks (blk itP).root = none) :
    Family.missingDependency L oX := by
  have h : L.node.fg.blocks (blk itP).root = none := h'
  refine ⟨itX, rfl, ?_⟩
  rw [parentRoot_P' rfl, h]
  trivial

/-- `x` is unblocked once its parent is held. -/
theorem not_missing_oX {L : Loc} (h' : (fgOf L).blocks (blk itP).root = some (blk itP)) :
    ¬ Family.missingDependency L oX := by
  have h : L.node.fg.blocks (blk itP).root = some (blk itP) := h'
  rintro ⟨i, hi, hm⟩
  cases hi
  rw [parentRoot_P' rfl, h] at hm
  cases hm.1

theorem not_missing_oY {L : Loc} (h' : (fgOf L).blocks (blk itP).root = some (blk itP)) :
    ¬ Family.missingDependency L oY := by
  have h : L.node.fg.blocks (blk itP).root = some (blk itP) := h'
  rintro ⟨i, hi, hm⟩
  cases hi
  rw [parentRoot_P' rfl, h] at hm
  cases hm.1

theorem not_missing_data {L : Loc} {o : Wire.Object pub2.n} {b : Wire.Body pub2.n}
    (h : o.msg = .data b) : ¬ Family.missingDependency L o := by
  rintro ⟨i, hi, -⟩; rw [h] at hi; cases hi

/-- Node `k1` before anything happens to it, at time `8` (slot `2`). -/
noncomputable def L0 : Loc := {Family.init ep2 pub2 k1 (fun _ => false) with time := 8}

theorem L0_fg : fgOf L0 = st0 := rfl

theorem st0_blkP : st0.blocks (blk itP).root = none := by
  rw [st0_blocks, ite_eq_right_of_eq_false _ _ (eq_false (blk_root_ne itP))]

/-- Receipt of the wrapper: `x` waits, the wrapper is seen. -/
noncomputable def S1 : Loc := Family.process L0 oW (dg oW)

theorem S1_eq : fgOf S1 = st0 ∧ S1.seen = [oW] ∧ S1.pending = [(oX, dg oW)] ∧
    ∀ e ∈ S1.pending, e.1 = oX := by
  classical
  have hparts : oW.parts.reverse = [oX, oW] := by
    rw [Obj.parts_eq]; simp [oW, oX, Obj.parts_eq, Obj.carried]
  unfold S1 Family.process
  rw [hparts]
  simp only [List.foldl_cons, List.foldl_nil]
  let C := Family.noteProposals L0 oW.parts (dg oW)
  have h1 := ingest_missing (L := C) (o := oX) (List.not_mem_nil)
    (Family.not_futureSlot_item _ rfl (show 2 ≤ sp2.toParams.slotOf 8 by decide))
    (missing_oX (by change (fgOf L0).blocks _ = _; rw [L0_fg]; exact st0_blkP)) (dg oW)
  generalize hV : Family.release (Family.ingest C oX (dg oW)) = V
  have hV' := release_eq (Family.ingest C oX (dg oW))
  rw [hV, h1] at hV'
  have hpV : V.pending = [(oX, dg oW)] := by
    rw [hV'.2.2.1]
    change (if (oX, dg oW) ∈ [] then [] else [] ++ [(oX, dg oW)]) = _
    simp
  have hfV : (fgOf V).blocks (blk itP).root = none := by
    rw [← hV, fgOf_release]; rw [h1]; exact st0_blkP
  rw [retry_stuck V (fun e he => by
    rw [hpV, List.mem_singleton] at he; subst he; exact missing_oX hfV)]
  have hnW : oW ∉ V.seen := by rw [hV'.2.1]; exact List.not_mem_nil
  have hIW := ingest_forwarded hnW (show oW.msg = .data .forwarded from rfl) (dg oW)
  generalize hU : Family.release (Family.ingest V oW (dg oW)) = U
  have hU' := release_eq (Family.ingest V oW (dg oW))
  rw [hU] at hU'
  rw [retry_stuck U (fun e he => by
    rw [hU'.2.2.1, hIW.2.1, hpV, List.mem_singleton] at he; subst he
    exact missing_oX (by rw [← hU, fgOf_release, hIW.2.2]; exact hfV))]
  refine ⟨by rw [← hU, fgOf_release, hIW.2.2, ← hV, fgOf_release, h1]; rfl,
    by rw [hU'.2.1, hIW.1, hV'.2.1]; rfl, ?_, ?_⟩
  · rw [hU'.2.2.1, hIW.2.1, hpV]
  · intro e he; rw [hU'.2.2.1, hIW.2.1, hpV, List.mem_singleton] at he; rw [he]

/-- A restart at time `9` drops the queue. -/
noncomputable def S2 : Loc := P2.restore k1 S1 9

theorem S2_eq : fgOf S2 = st0 ∧ S2.seen = [oW] ∧ S2.pending = [] ∧ S2.time = 9 := by
  refine ⟨?_, S1_eq.2.1, rfl, rfl⟩
  change fgOf S1 = st0
  exact S1_eq.1

/-- Receipt of `P` at time `9`: it is admitted; nothing retries `x`. -/
noncomputable def S3 : Loc := Family.process S2 oP (dg oP)

theorem S3_eq : (fgOf S3).blocks = blocks1 (blk itP) ∧ S3.pending = [] ∧
    (S3.seen = [oW] ∨ S3.seen = [oP, oW]) := by
  classical
  have hparts : oP.parts.reverse = [oP] := by rw [Obj.parts_eq]; rfl
  unfold S3 Family.process
  rw [hparts]
  simp only [List.foldl_cons, List.foldl_nil]
  let C := Family.noteProposals S2 oP.parts (dg oP)
  have hC : fgOf C = st0 ∧ C.seen = [oW] ∧ C.pending = [] ∧ C.time = 9 := S2_eq
  obtain ⟨hf, hs, hp, ht⟩ := hC
  have hnm : ¬ Family.missingDependency C oP := by
    rintro ⟨i, hi, hm⟩
    cases hi
    have hg : C.node.fg.blocks 0 = some Gen := by
      change (fgOf C).blocks 0 = _; rw [hf]; rfl
    rw [show Wire.parentRoot ep2.genesisRoot itP.parent = 0 from rfl, hg] at hm
    cases hm.1
  have hfr := ingest_frame C oP (dg oP) hnm
  obtain ⟨st1, hon, hs1⟩ := onBlock_init (blk_root_ne itP) blkP_parent rfl rfl []
  have hadm := ingest_admit (L := C) (o := oP) (i := itP) (k := k0) (s := 1) (d := hash2 itP)
    (ds := dg oP) (by rw [hs]; simp [oP, oW])
    (Family.not_futureSlot_item _ rfl (by rw [ht]; change 1 ≤ sp2.toParams.slotOf 9; decide)) hnm
    rfl rfl (lookup_self itP _ [])
    ⟨by change ((fgOf C).blocks (blk itP).root).isNone = true; rw [hf, st0_blkP]; rfl,
      rfl, rfl, ⟨Gen, by change (fgOf C).blocks 0 = _; rw [hf]; rfl, Or.inl rfl⟩,
      by simp [itP], Or.inl rfl⟩
  generalize hV : Family.release _ = V
  have hV' := release_eq (Family.ingest C oP (dg oP))
  rw [hV] at hV'
  rw [retry_stuck V (fun e he => by rw [hV'.2.2.1, hfr.1, hp] at he; cases he)]
  refine ⟨?_, by rw [hV'.2.2.1, hfr.1, hp], ?_⟩
  · rw [← hV, fgOf_release, hadm.2, ht, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), hf]
    rw [show ({st0 with atts := []} : Store sp2.toParams (Header sp2.n)) = st0 from rfl] at hon
    change (Option.getD (Store.onBlock st0 (blk itP)) st0).blocks = _
    rw [hon]; exact hs1.1
  · rw [hV'.2.1, hs] at *
    rcases hfr.2.2.2.1 with h | h <;> rw [h, hs]
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The clock of the proposal tick at `12`. -/
noncomputable def S3' : Loc := P2.clock S3 12 []

/-- Recording the own proposal. -/
noncomputable def S4 : Loc := Family.recordOwn S3' oY (dg oY)

theorem S4_eq : (fgOf S4).blocks (blk itX).root = none ∧
    (fgOf S4).blocks (blk itP).root = some (blk itP) ∧ oX ∉ S4.seen := by
  classical
  obtain ⟨hb, -, hs⟩ := S3_eq
  let C := Family.noteProposals S3' [oY] (dg oY)
  have hb' : (fgOf C).blocks = blocks1 (blk itP) := hb
  have hnm : ¬ Family.missingDependency C oY :=
    not_missing_oY (by rw [hb']; exact blocks1_root _)
  have hfr := ingest_frame C oY (dg oY) hnm
  have hrec : S4 = Family.release (Family.ingest C oY (dg oY)) := rfl
  generalize hV : Family.release _ = V at hrec
  have hV' := release_eq (Family.ingest C oY (dg oY))
  rw [hV] at hV'
  have hroot : ∀ r, r ≠ (blk itY).root →
      (fgOf S4).blocks r = blocks1 (blk itP) r := by
    intro r hr
    have hl : (dg oY).lookup itY = some (hash2 itY) := lookup_self _ _ _
    rw [hrec, ← hV, fgOf_release, hfr.2.2.2.2 r (fun i d hi hd => by
      cases hi
      rw [hl] at hd; cases hd; exact hr), hb']
  have hXY : (blk itX).root ≠ (blk itY).root := by
    simp only [blk, Wire.Item.beacon, Wire.taggedRoot, ep2]
    simpa using fun h => itX_ne_itY (hash2_injective h)
  have hPY : (blk itP).root ≠ (blk itY).root := by
    simp only [blk, Wire.Item.beacon, Wire.taggedRoot, ep2]
    simpa using fun h => (by
      have := congrArg Wire.Item.slot (hash2_injective h); simp [itP, itY] at this)
  have hXP : (blk itX).root ≠ (blk itP).root := by
    simp only [blk, Wire.Item.beacon, Wire.taggedRoot, ep2]
    simpa using fun h => (by
      have := congrArg Wire.Item.slot (hash2_injective h); simp [itP, itX] at this)
  refine ⟨?_, ?_, ?_⟩
  · rw [hroot _ hXY, blocks1, Function.update_of_ne hXP, st0_blocks,
      ite_eq_right_of_eq_false _ _ (eq_false (blk_root_ne itX))]
  · rw [hroot _ hPY]; exact blocks1_root _
  · rw [hrec, hV'.2.1]
    have hs' : C.seen = S3.seen := rfl
    rcases hfr.2.2.2.1 with h | h <;> rw [h] <;> rcases hs with h' | h' <;>
      rw [hs', h'] <;> simp [oX, oY, oP, oW]

/-- **The own release replays nothing.** `x` waited for its parent, the restart dropped it, the
parent was then admitted, and the own proposal carries the wrapper of `x`: recording the proposal
leaves `x` unblocked but unadmitted and unseen, until it is served again. -/
theorem own_release_skips_carried_after_restart :
    oW ∈ S1.seen ∧ (oX, dg oW) ∈ S1.pending ∧ S2.pending = [] ∧
      (fgOf S3).blocks (blk itP).root = some (blk itP) ∧ oX ∈ oY.parts ∧
      ¬ Family.missingDependency S4 oX ∧ oX ∉ S4.seen ∧
      (fgOf S4).blocks (blk itX).root = none :=
  ⟨by rw [S1_eq.2.1]; exact List.mem_singleton_self _,
    by rw [S1_eq.2.2.1]; exact List.mem_singleton_self _, S2_eq.2.2.1,
    by rw [S3_eq.1]; exact blocks1_root _,
    by
      rw [Obj.parts_eq]
      refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨oW, List.mem_cons_self, ?_⟩)
      rw [Obj.parts_eq]
      refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨oX, List.mem_singleton_self _, ?_⟩)
      rw [Obj.parts_eq]; exact List.mem_cons_self,
    not_missing_oX S4_eq.2.1, S4_eq.2.2, S4_eq.1⟩

end Restart

/-! ## The own sample still retries the queue -/

section Sample

/-- `k1`'s slot-2 item on `P`, binding `P` FULL. -/
noncomputable def itC : Wire.Item pub2.n := ⟨some (hash2 itP), 2, 0, [], hdr (some 0) 2 k1⟩
noncomputable def oC : Wire.Object pub2.n := .mk (.signed k1 (.proposer 2)) (.item itC) []
/-- `P`'s envelope, signed by its builder `k0`. -/
noncomputable def eP : Envelope pub2.n := ⟨k0, 1, (blk itP).root, 0⟩
noncomputable def oE : Wire.Object pub2.n :=
  .mk (.signed k0 .builder) (.data (.ac (.envelope eP))) []

noncomputable abbrev blkC : Blk := itC.beacon ep2.genesisRoot (hash2 itC) k1

theorem eP_binds : eP.Binds (blk itP) id := ⟨rfl, rfl, rfl, rfl⟩

theorem blkC_parent : blkC.parent = some (blk itP).root := by
  change some (Wire.parentRoot ep2.genesisRoot (some (hash2 itP))) = _
  rw [parentRoot_P]

theorem blkC_root_ne : blkC.root ≠ (blk itP).root := by
  simp only [blkC, blk, Wire.Item.beacon, Wire.taggedRoot, ep2]
  simpa using fun h => (by
    have := congrArg Wire.Item.slot (hash2_injective h); simp [itC, itP] at this : False)

theorem blkC_root_ne0 : blkC.root ≠ 0 := by simp [blkC, Wire.Item.beacon, Wire.taggedRoot, ep2]

/-- The store after admitting `P` on genesis. -/
noncomputable abbrev stP : Store sp2.toParams (Header sp2.n) := (st0.onBlock (blk itP)).getD st0

theorem stP_onBlock : st0.onBlock (blk itP) = some stP ∧ Store1 (blk itP) stP := by
  obtain ⟨st1, hon, hs1⟩ := onBlock_init (blk_root_ne itP) blkP_parent rfl rfl []
  rw [show ({st0 with atts := []} : Store sp2.toParams (Header sp2.n)) = st0 from rfl] at hon
  have h : stP = st1 := by change Option.getD _ st0 = st1; rw [hon]; rfl
  exact ⟨h ▸ hon, h ▸ hs1⟩

theorem stP_blocks : stP.blocks = blocks1 (blk itP) := stP_onBlock.2.1

/-- The store holding `P` accepts the slot-2 child `C` that binds `P` FULL. -/
theorem onBlock_C : ∃ st, stP.onBlock blkC = some st ∧ st.blocks blkC.root = some blkC := by
  classical
  obtain ⟨pr, σP, hp, ht, -, hσ⟩ := onBlock_fields stP_onBlock.1 rfl
  have hpr : pr = 0 := by rw [blkP_parent] at hp; exact (Option.some.inj hp).symm
  subst hpr
  obtain ⟨σ', ht', hs'⟩ := transition_empty sp2.toParams.fg (σ := st0.σ 0) (B := (blk itP).fgView)
    (by decide) rfl
  have hσs : (stP.σ (blk itP).root).s = 1 := by
    have e := hσ.trans (Option.some.inj (ht.symm.trans ht'))
    erw [e]
    exact hs'
  obtain ⟨σC, htC, -⟩ := transition_empty sp2.toParams.fg (σ := stP.σ (blk itP).root)
    (B := blkC.fgView)
    (by rw [hσs]; decide) rfl
  have hP : stP.blocks (blk itP).root = some (blk itP) := by rw [stP_blocks]; exact blocks1_root _
  have hG : stP.blocks 0 = some Gen := by rw [stP_blocks]; exact blocks1_Gen (blk_root_ne itP)
  have hnew : stP.blocks blkC.root = none := by
    rw [stP_blocks, blocks1, Function.update_of_ne blkC_root_ne, st0_blocks,
      ite_eq_right_iff.2 (absurd · blkC_root_ne0)]
  have hF : stP.F = Gen := stP_onBlock.2.2
  have hanc : Goldilocks.Anc (insert blkC stP.tree) stP.F blkC := by
    rw [hF]
    have hGm : Gen ∈ insert blkC stP.tree := Set.mem_insert_of_mem _ hG
    have hPm : blk itP ∈ insert blkC stP.tree := Set.mem_insert_of_mem _ hP
    exact (Relation.ReflTransGen.single ⟨hGm, hPm, blkP_parent⟩).tail
      ⟨hPm, Set.mem_insert _ _, blkC_parent⟩
  unfold Store.onBlock
  rw [blkC_parent]
  dsimp only
  rw [ite_eq_right_iff.2 (fun h => absurd h (by
    simp only [hnew, hP, Option.isSome_none, Option.isNone_some, Bool.false_eq_true, false_or,
      not_not]
    exact hanc))]
  rw [show sp2.toParams.fg.stateTransition (stP.σ (blk itP).root) blkC.fgView = some σC from htC]
  refine ⟨_, rfl, ?_⟩
  simp only [Store.addAtts, show blkC.fgPayload = [] from rfl, List.foldl_nil]
  erw [(updateFinality_fields _ _).1]
  exact Function.update_self _ _ _

/-- Node `k0` at time `T`, having admitted `P` (in its store and AC block list), with `C`
queued. -/
noncomputable def Q (T : Time) : Loc :=
  let L := Family.init ep2 pub2 k0 (fun _ => false)
  {L with
    time := T
    pending := [(oC, dg oC)]
    node := {L.node with
      fg := stP
      ac := {L.node.ac with blocks := (blk itP, 4) :: L.node.ac.blocks}}}

theorem missing_oC_iff {L : Loc} (h : L.node.fg.blocks (blk itP).root = some (blk itP)) :
    Family.missingDependency L oC ↔
      ¬ ReadyPayload (blk itP) L.node.ac.holds L.node.ac.sampled id := by
  constructor
  · rintro ⟨i, hi, hm⟩
    cases hi
    rw [parentRoot_P' (show itC.parent = some (hash2 itP) from rfl), h] at hm
    exact hm.2
  · intro hr
    refine ⟨itC, rfl, ?_⟩
    rw [parentRoot_P' (show itC.parent = some (hash2 itP) from rfl), h]
    exact ⟨rfl, hr⟩

/-- Recording the own envelope at `T`: the envelope does not unblock `C`; the own sample does,
and the retry after it handles `C`: ignored before slot `2`, else admitted with the stock
`on_block`. -/
theorem recordOwn_env (T : Time) :
    let U := Family.recordOwn (Q T) oE (dg oE)
    (oC ∈ U.seen ↔ 2 ≤ sp2.toParams.slotOf T) ∧ U.pending = [] ∧ fgOf U =
      if sp2.toParams.slotOf T < 2 then stP else (stP.onBlock blkC).getD stP := by
  classical
  intro U
  -- the envelope
  have hd := ingest_data (L := Q T) (o := oE) (m := .envelope eP) List.not_mem_nil
    (Family.not_futureSlot_of_msg _ (by simp [oE]) (by simp [oE]) (by simp [oE])) rfl rfl (dg oE)
  generalize hI : Family.ingest (Q T) oE (dg oE) = I at hd
  generalize hV : Family.release I = V
  have hV' := release_eq I
  rw [hV] at hV'
  have hfV : fgOf V = stP := by
    rw [← hV, fgOf_release]; unfold fgOf; rw [hd.2.2.1]; rfl
  have hPV : V.node.fg.blocks (blk itP).root = some (blk itP) := by
    change (fgOf V).blocks _ = _; rw [hfV, stP_blocks]; exact blocks1_root _
  obtain ⟨u, hu, -⟩ := env_step (sp := sp2) k0 (Q T).node.ac (Node.frame (Q T).node) T eP
    (blk_root_ne itP)
  have hheld : V.node.ac.holds eP := ⟨u, by rw [hV'.1, hd.2.1]; exact hu⟩
  have hobs : ∀ x ∈ V.node.ac.observations, x ∈ (Q T).node.ac.observations := by
    intro x hx
    rw [hV'.1, hd.2.1] at hx
    rcases obsFrom_step (sp := sp2) k0 (Q T).node.ac (Node.frame (Q T).node) T _ x hx with h | h
    · exact h
    · cases h
  have hstuck : Family.missingDependency V oC := by
    rw [missing_oC_iff (by exact hPV)]
    rintro ⟨P, -, -, ⟨t, ht⟩⟩
    exact List.not_mem_nil (hobs _ ht)
  have hpV : V.pending = [(oC, dg oC)] := by rw [hV'.2.2.1, hd.2.2.2.1]; rfl
  have htime : V.time = T := by rw [hV'.2.2.2.1, hd.2.2.2.2.2]; rfl
  have hPb : (blk itP, (4 : Time)) ∈ V.node.ac.blocks := by
    rw [hV'.1, hd.2.1]
    exact blocks_step_mono (sp := sp2) _ _ _ _ _ _
      (List.mem_map.2 ⟨(blk itP, 4), by
        change (blk itP, (4 : Time)) ∈ (blk itP, 4) :: _; exact List.mem_cons_self, rfl⟩)
  have hrec : U = Family.recordOwn (Q T) oE (dg oE) := rfl
  unfold Family.recordOwn at hrec
  dsimp only at hrec
  simp only [show (Q T).atTick = false from rfl, Bool.false_eq_true, ↓reduceIte] at hrec
  rw [show Family.noteProposals (Q T) [oE] (dg oE) = Q T from rfl, hI, hV,
    retry_stuck V (fun e he => by
    rw [hpV, List.mem_singleton] at he; subst he; exact hstuck)] at hrec
  rw [show oE.msg = .data (.ac (.envelope eP)) from rfl] at hrec
  dsimp only at hrec
  have hrV := retry_stuck V (fun e he => by
    rw [hpV, List.mem_singleton] at he; subst he; exact hstuck)
  simp only [hrV] at hrec
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, blk itP, 4, hPb, eP_binds⟩)] at hrec
  -- the sample
  generalize hW : Family.publish V none _ = W at hrec
  have hWac : W.node.ac = ((epbsAC sp2).step V.key V.node.ac (Node.frame V.node) V.time
      (.message (.observation ⟨1, (blk itP).root, 0⟩))).1 := by rw [← hW]; rfl
  have hWfg : fgOf W = stP := by rw [← hW]; exact hfV
  have hWp : W.pending = [(oC, dg oC)] := by rw [← hW]; exact hpV
  have hWt : W.time = T := by rw [← hW]; exact htime
  have hWs : W.seen = [oE] := by
    rw [← hW]; change V.seen = _; rw [hV'.2.1, hd.1]; rfl
  have hWP : W.node.fg.blocks (blk itP).root = some (blk itP) := by
    change (fgOf W).blocks _ = _; rw [hWfg, stP_blocks]; exact blocks1_root _
  have hR : ReadyPayload (blk itP) W.node.ac.holds W.node.ac.sampled id := by
    obtain ⟨u', hu', -⟩ := obs_step (sp := sp2) V.key V.node.ac (Node.frame V.node) V.time
      ⟨1, (blk itP).root, 0⟩
    refine ⟨eP, ?_, eP_binds, ⟨u', by rw [hWac]; exact hu'⟩⟩
    obtain ⟨t0, ht0⟩ := hheld
    exact ⟨t0, by rw [hWac]; exact envKeep_step (sp := sp2) _ _ _ _ _ _ ht0⟩
  have hready : ¬ Family.missingDependency W oC := by
    rw [missing_oC_iff (by exact hWP)]
    exact not_not.2 hR
  rw [hWp, List.length_singleton, retry_one hWp hready] at hrec
  -- admitting `C`
  have hnC : oC ∉ ({W with pending := []} : Loc).seen := by
    change oC ∉ W.seen; rw [hWs]; simp [oC, oE]
  have hnmC : ¬ Family.missingDependency ({W with pending := []} : Loc) oC := by
    rw [missing_oC_iff (by exact hWP)]
    exact not_not.2 hR
  by_cases hT : sp2.toParams.slotOf T < 2
  · have hfC : Family.futureSlot ({W with pending := []} : Loc) oC :=
      Or.inr (Or.inr ⟨itC, rfl, by change sp2.toParams.slotOf W.time < 2; rw [hWt]; exact hT⟩)
    rw [Family.ingest_of_futureSlot _ _ hfC] at hrec
    have hX' := release_eq ({W with pending := []} : Loc)
    rw [show ∀ Y : Loc, Family.retry 0 Y = Y from fun _ => rfl] at hrec
    refine ⟨?_, by rw [hrec, hX'.2.2.1], ?_⟩
    · rw [hrec, hX'.2.1]
      exact iff_of_false hnC (Nat.not_le.2 hT)
    · rw [hrec, fgOf_release, ite_eq_left_of_eq_true _ _ (eq_true hT)]
      exact hWfg
  have hfC : ¬ Family.futureSlot ({W with pending := []} : Loc) oC :=
    Family.not_futureSlot_item _ rfl (by
      change 2 ≤ sp2.toParams.slotOf W.time; rw [hWt]; exact Nat.not_lt.1 hT)
  have hadm := ingest_admit (L := {W with pending := []}) (o := oC) (i := itC) (k := k1) (s := 2)
    (d := hash2 itC) (ds := dg oC) hnC hfC hnmC rfl rfl (lookup_self itC _ [])
    ⟨by
      change ((fgOf W).blocks blkC.root).isNone = true
      rw [hWfg, stP_blocks, blocks1, Function.update_of_ne blkC_root_ne, st0_blocks,
        ite_eq_right_of_eq_false _ _ (eq_false blkC_root_ne0)]
      rfl,
      rfl, rfl, ⟨blk itP, by
        change (fgOf W).blocks (Wire.parentRoot ep2.genesisRoot (some (hash2 itP))) = _
        rw [parentRoot_P, hWfg, stP_blocks]; exact blocks1_root _, Or.inr rfl⟩,
      by simp [itC], Or.inl rfl⟩
  have hfrC := ingest_frame ({W with pending := []} : Loc) oC (dg oC) hnmC
  generalize hX : Family.release (Family.ingest ({W with pending := []} : Loc) oC (dg oC)) = X
    at hrec
  have hX' := release_eq (Family.ingest ({W with pending := []} : Loc) oC (dg oC))
  rw [hX] at hX'
  rw [show Family.retry 0 X = X from rfl] at hrec
  refine ⟨iff_of_true (by rw [hrec, hX'.2.1]; exact hadm.1) (Nat.not_lt.1 hT),
    by rw [hrec, hX'.2.2.1, hfrC.1], ?_⟩
  rw [hrec, ← hX, fgOf_release, hadm.2]
  change (if sp2.toParams.slotOf W.time < 2 then fgOf W else
    ((fgOf W).onBlock blkC).getD (fgOf W)) = _
  rw [hWt, hWfg]

/-- **The own sample retries.** At time `8` the queued `C` is admitted after the own sample. -/
theorem own_sample_retries_pending :
    (fgOf (Family.recordOwn (Q 8) oE (dg oE))).blocks blkC.root = some blkC := by
  obtain ⟨-, -, h⟩ := recordOwn_env 8
  obtain ⟨st, hon, hs⟩ := onBlock_C
  rw [h, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), hon, Option.getD_some]
  exact hs

/-- **A future-slot child is ignored.** At time `4` the retried `C` (slot `2`) is ignored on
receipt as of a future slot: it is not stored, not seen and no longer queued, and a copy delivered
at time `8` (slot `2`) is not of a future slot, so it passes both checks again. -/
theorem own_sample_future_child_ignored :
    let U := Family.recordOwn (Q 4) oE (dg oE)
    (fgOf U).blocks blkC.root = none ∧ oC ∉ U.seen ∧ U.pending = [] ∧
      ¬ Family.futureSlot ({U with time := 8} : Loc) oC := by
  obtain ⟨hs, hp, h⟩ := recordOwn_env 4
  refine ⟨?_, fun hm => absurd (hs.1 hm) (by decide), hp,
    Family.not_futureSlot_item _ rfl (by decide)⟩
  rw [h, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), stP_blocks, blocks1,
    Function.update_of_ne blkC_root_ne, st0_blocks,
    ite_eq_right_of_eq_false _ _ (eq_false blkC_root_ne0)]

/-- `k1`'s slot-1 HEAD ballot for genesis, PENDING. -/
def vH : HeadVote pub2.n := ⟨k1, 1, ⟨0, .pending⟩⟩
noncomputable def oH : Wire.Object pub2.n := .mk (.signed k1 (.c1 1)) (.data (.ac (.head vH))) []

/-- **A future HEAD ballot is ignored, then admitted in its slot.** At time `0` receipt of `k1`'s
slot-1 HEAD ballot leaves node `k0` unchanged: the ballot is not seen, relayed or handled. A copy
delivered at time `4` (slot `1`) is seen and handled by the node. -/
theorem future_head_ignored_then_admitted :
    Family.ingest (Q 0) oH (dg oH) = Q 0 ∧ oH ∉ (Q 0).seen ∧
      (Family.ingest (Q 4) oH (dg oH)).seen = oH :: (Q 4).seen ∧
      (Family.ingest (Q 4) oH (dg oH)).node.ac = ((epbsAC (Family.params (Q 4))).step (Q 4).key
        (Q 4).node.ac (Node.frame (Q 4).node) (Q 4).time (.message (.head vH))).1 := by
  refine ⟨Family.ingest_of_futureSlot _ _ (Or.inl ⟨vH, rfl, by decide⟩), List.not_mem_nil, ?_⟩
  have h := ingest_data (L := Q 4) (o := oH) (m := .head vH) List.not_mem_nil
    (Family.not_futureSlot_head _ rfl (by decide)) rfl rfl (dg oH)
  exact ⟨h.1, h.2.1⟩

noncomputable def forwardedHead : Wire.Object pub2.n := .mk .none (.data .forwarded) [oH]

set_option maxHeartbeats 600000 in
-- Reduce the concrete packet ingestion and the initial-state AC guard.
/-- Obstruction to deriving `AdmissionSync` from Healthy; Agree itself is unaffected.
Receiving the exact relay before the ballot's slot leaves the pool empty. In the ballot's slot
the other reader admits the ballot and emits that same relay. A raw `Held` obligation for the
relay can count the first receipt, even though no in-window receipt occurred at the first reader.
This checks the local processing and log clauses, not a complete Healthy execution. -/
theorem pre_delivered_wrapper_held_not_admitted :
    let L : Loc := Family.init ep2 pub2 k0 (fun _ => false)
    let early := Family.process L forwardedHead (dg forwardedHead)
    let inSlot : Loc := {L with time := 4}
    let later := Family.process inSlot oH (dg oH)
    let log : CommLog V2 P2.Object :=
      ⟨fun v m t => v = 1 ∧ m = forwardedHead ∧ t = 4,
        fun v m t => v = 0 ∧ m = forwardedHead ∧ t = 0, fun _ _ => [], fun _ => False⟩
    early.node.ac.heads = [] ∧ (vH, 4) ∈ later.node.ac.heads ∧
      gossipCandidates P2 later 4 = [forwardedHead] ∧
      log.Held base2.point 0 forwardedHead 4 := by
  classical
  dsimp only
  let L : Loc := Family.init ep2 pub2 k0 (fun _ => false)
  let W := Family.release L
  have hfuture : Family.ingest L oH (dg forwardedHead) = L :=
    Family.ingest_of_futureSlot _ _ (Or.inl ⟨vH,rfl,by decide⟩)
  have hwrap (U : Loc) (hu : U.seen = []) :
      Family.ingest U forwardedHead (dg forwardedHead) = {U with seen := [forwardedHead]} := by
    have hf : ¬ Family.futureSlot U forwardedHead := by simp [Family.futureSlot,forwardedHead]
    have hd : ¬ Family.missingDependency U forwardedHead := by
      simp [Family.missingDependency,forwardedHead]
    unfold Family.ingest
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by
      rintro ⟨_, hfw | ⟨_, hfw⟩⟩ <;>
        cases hfw))]
    rw [ite_eq_right (by simp [hu]),ite_eq_right hf,ite_eq_right hd]
    simp only [forwardedHead, Model.Obj.msg, hu]
  have hW : W.pending.length = 0 := by rw [(release_eq L).2.2.1]; rfl
  have hEarly : (Family.process L forwardedHead (dg forwardedHead)).node.ac.heads = [] := by
    let f := fun (U : Loc) o => let V := Family.release (Family.ingest U o (dg forwardedHead))
      Family.retry V.pending.length V
    change (f (f L oH) forwardedHead).node.ac.heads = []
    have hfirst : f L oH = W := by
      simp only [f,hfuture,show Family.release L = W from rfl,hW,Family.retry.eq_1]
    rw [hfirst]
    have hsecond := hwrap W ((release_eq L).2.1.trans rfl)
    let X : Loc := {W with seen := [forwardedHead]}
    have hx : X.pending.length = 0 := hW
    let Z := Family.release (Family.ingest W forwardedHead (dg forwardedHead))
    change (Family.retry Z.pending.length Z).node.ac.heads = []
    dsimp only [Z]
    rw [show Family.ingest W forwardedHead (dg forwardedHead) = X from hsecond,
      (release_eq X).2.2.1,hx,Family.retry.eq_1,(release_eq X).1]
    change W.node.ac.heads = []
    rw [(release_eq L).1]
    rfl
  let T : Loc := {L with time := 4}
  let I := Family.ingest T oH (dg oH)
  have hI : I = Family.publish { T with
        seen := [oH]
        relay := if (∀ x, Message.head vH ≠ Message.observation x) then [oH] else [] } (some oH)
      (Node.onMessage T.key T.node T.time (.head vH)) := by
    unfold I Family.ingest
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by
      rintro ⟨_, hfw | ⟨_, hfw⟩⟩ <;>
        cases hfw))]
    rw [ite_eq_right (show oH ∉ T.seen from List.not_mem_nil),
      ite_eq_right (Family.not_futureSlot_head T rfl (by decide)),
      ite_eq_right (by simp [Family.missingDependency,oH])]
    rw [show oH.msg = .data (.ac (.head vH)) from rfl]
    dsimp only
    rw [ite_eq_left (show Wire.authentic oH (.head vH) from rfl)]
    rfl
  have hT : Family.process T oH (dg oH) = Family.release I := by
    change Family.retry (Family.release I).pending.length (Family.release I) = _
    rw [(release_eq I).2.2.1,show I.pending.length = 0 from by rw [hI]; rfl,Family.retry.eq_1]
  refine ⟨hEarly, ?_, ?_, ⟨0,by norm_num,Or.inr ⟨rfl,rfl,rfl⟩,?_⟩⟩
  · rw [hT,(release_eq I).1,hI]
    let A := AC.receive sp2 (eraseState T.node.ac) 4 (.head vH)
    let Φ := eraseFrame (Node.frame T.node)
    change (vH,4) ∈ (AC.tryHead sp2 (AC.optimistic sp2 A Φ 4) Φ 4 k0).1.heads
    have hreceive : A.heads = [(vH,4)] := by
      unfold A
      simp only [AC.receive, Pool.receive]
      rw [ite_eq_left ⟨trivial,by decide,by decide,List.not_mem_nil,by decide⟩]
      rfl
    have hopt : (AC.optimistic sp2 A Φ 4).heads = A.heads ∧
        (AC.optimistic sp2 A Φ 4).mayHead = fun _ => false := by
      simp only [AC.optimistic, AC.record]
      split <;> (try split) <;> (try split) <;> exact ⟨rfl,rfl⟩
    have htry : (AC.tryHead sp2 (AC.optimistic sp2 A Φ 4) Φ 4 k0).1.heads = A.heads := by
      simp only [AC.tryHead]
      split
      · exact hopt.1
      split
      · exact hopt.1
      · rw [ite_eq_left (by rw [hopt.2]; decide)]
        exact hopt.1
    rw [htry,hreceive]
    exact List.mem_cons_self
  · rw [hT]
    have hrelay : (Family.release I).relay = [oH] := by
      unfold Family.release
      dsimp only
      split <;> change I.relay = [oH] <;> rw [hI] <;>
        exact ite_eq_left (fun _ h => by cases h)
    change List.map (fun mc : Family.Candidate pub2.n =>
      (.mk .none mc.1 mc.2 : P2.Object))
      (if (Family.release I).relay.isEmpty then []
        else [(.data .forwarded,(Family.release I).relay)]) = _
    rw [hrelay]
    rfl
  · intro u _ _ h
    exact Bool.noConfusion h.2

end Sample

/-! ## Deferred items are retried alone

A dependency-blocked item waits in `pending` with the digests of its delivery; only `retry` takes
it again, alone. The receive duty processes the fresh deliveries of `inbox` once, with their
carried parts, and never revisits `pending`. -/

section Deferred

theorem inbox_ite {c : Prop} [Decidable c] (U : Loc) (r : List (Wire.Object pub2.n))
    (x : List (Nat × PaymentEvidence pub2.n))
    (y : List (Bid pub2.n × Nat)) :
    (if c then {U with relay := r, certificates := x, reservations := y}
      else U).inbox = U.inbox := by
  split <;> rfl

theorem inbox_ingest (L : Loc) (o : Wire.Object pub2.n) (ds : List (Wire.Item pub2.n × Nat)) :
    (Family.ingest L o ds).inbox = L.inbox := by
  classical
  unfold Family.ingest
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · split <;> rfl
  · split <;> rfl
  · rfl
  · split
    · split
      · exact (inbox_ite _ _ _ _).trans rfl
      · rfl
    · rfl

theorem inbox_release (L : Loc) : (Family.release L).inbox = L.inbox := by
  classical
  unfold Family.release
  dsimp only
  split <;> rfl

theorem inbox_retry (k : Nat) (L : Loc) : (Family.retry k L).inbox = L.inbox := by
  classical
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · rfl
    · rw [ih, inbox_release, inbox_ingest]

theorem inbox_process (L : Loc) (o : Wire.Object pub2.n) (ds : List (Wire.Item pub2.n × Nat)) :
    (Family.process L o ds).inbox = L.inbox := by
  unfold Family.process
  suffices h : ∀ (l : List (Wire.Object pub2.n)) (U : Loc),
      (l.foldl (fun u x => let v := Family.release (Family.ingest u x ds)
        Family.retry v.pending.length v) U).inbox = U.inbox from h _ _
  intro l
  induction l with
  | nil => intro U; rfl
  | cons x l ih =>
    intro U
    rw [List.foldl_cons, ih]
    dsimp only
    rw [inbox_retry, inbox_release, inbox_ingest]

/-- `k0`'s slot-3 item on genesis. -/
noncomputable def itF : Wire.Item pub2.n := ⟨none, 3, 0, [], hdr none 3 k0⟩
noncomputable def oF : Wire.Object pub2.n := .mk (.signed k0 (.proposer 3)) (.item itF) []
/-- `k0`'s slot-2 item `x`, carrying `f`. -/
noncomputable def oXF : Wire.Object pub2.n := .mk (.signed k0 (.proposer 2)) (.item itX) [oF]

theorem parts_oXF : oXF.parts.reverse = [oF, oXF] := by
  rw [Obj.parts_eq]; simp [oXF, oF, Obj.parts_eq, Obj.carried]

theorem missing_oXF {L : Loc} (h' : (fgOf L).blocks (blk itP).root = none) :
    Family.missingDependency L oXF := by
  have h : L.node.fg.blocks (blk itP).root = none := h'
  refine ⟨itX, rfl, ?_⟩
  rw [parentRoot_P' rfl, h]
  trivial

/-- Delivery of `x` at time `8` (slot `2`): `f` is of a future slot and ignored, `x` waits. -/
noncomputable def R1 : Loc := Family.process L0 oXF (dg oXF)

theorem R1_eq : fgOf R1 = st0 ∧ R1.seen = [] ∧ R1.pending = [(oXF, dg oXF)] ∧ R1.inbox = [] := by
  classical
  let C := Family.noteProposals L0 oXF.parts (dg oXF)
  refine ⟨?_, ?_, ?_, inbox_process _ _ _⟩ <;> unfold R1 Family.process <;> rw [parts_oXF] <;>
    simp only [List.foldl_cons, List.foldl_nil] <;>
    rw [Family.ingest_of_futureSlot C _
      (Or.inr (Or.inr ⟨itF, rfl, show sp2.toParams.slotOf 8 < 3 by decide⟩))] <;>
    generalize hV : Family.release C = V <;>
    have hV' := release_eq C <;> rw [hV] at hV' <;>
    have hpV : V.pending = [] := (by rw [hV'.2.2.1]; rfl) <;>
    rw [hpV] <;> simp only [List.length_nil, Family.retry] <;>
    have hfV : fgOf V = st0 := (by rw [← hV, fgOf_release]; rfl) <;>
    have h1 := ingest_missing (L := V) (o := oXF) (by rw [hV'.2.1]; exact List.not_mem_nil)
      (Family.not_futureSlot_item _ rfl (by
        change 2 ≤ sp2.toParams.slotOf V.time; rw [hV'.2.2.2.1]; decide))
      (missing_oXF (by rw [hfV]; exact st0_blkP)) (dg oXF) <;>
    generalize hW : Family.release (Family.ingest V oXF (dg oXF)) = W <;>
    have hW' := release_eq (Family.ingest V oXF (dg oXF)) <;> rw [hW, h1] at hW' <;>
    have hpW : W.pending = [(oXF, dg oXF)] := (by rw [hW'.2.2.1, hpV]; simp) <;>
    have hfW : fgOf W = st0 := (by rw [← hW, fgOf_release, h1]; exact hfV) <;>
    rw [retry_stuck W (fun e he => by
      rw [hpW, List.mem_singleton] at he; subst he
      exact missing_oXF (by rw [hfW]; exact st0_blkP))]
  · exact hfW
  · rw [hW'.2.1, hV'.2.1]; rfl
  · exact hpW

/-- The tick of time `12` (slot `3`): its clock, then its receive duty. -/
noncomputable def R2 : Loc := (Family.act (P2.clock R1 12 []) (.receive 12)).1

theorem R2_eq : R2.seen = R1.seen ∧ R2.pending = R1.pending ∧ fgOf R2 = fgOf R1 ∧
    R2.time = 12 := by
  have hin : (P2.clock R1 12 []).inbox = [] := R1_eq.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold R2 Family.act <;> dsimp only <;>
    rw [hin, List.foldl_nil] <;> rfl

/-- **A tick's receive does not replay a deferred item's parts.** At time `8` the future-slot `f`,
carried by the waiting `x`, is ignored: unseen and not stored, while `x` waits in `pending`. The
receive duty of the tick of time `12` (slot `3`), which runs before `.attest`, processes only fresh
deliveries: `f` is still unseen and not stored, and `x` still waits. A copy of `f` delivered at
time `12` is not of a future slot, so it is processed normally. -/
theorem receive_skips_deferred_parts :
    oF ∈ oXF.parts ∧ oF ∉ R2.seen ∧ R2.pending = [(oXF, dg oXF)] ∧
      (fgOf R2).blocks (blk itF).root = none ∧ ¬ Family.futureSlot R2 oF := by
  obtain ⟨hf, hs, hp, -⟩ := R1_eq
  obtain ⟨hs2, hp2, hf2, ht2⟩ := R2_eq
  refine ⟨?_, by rw [hs2, hs]; exact List.not_mem_nil, hp2.trans hp, ?_,
    Family.not_futureSlot_item _ rfl (by rw [ht2]; change 3 ≤ sp2.toParams.slotOf 12; decide)⟩
  · rw [Obj.parts_eq]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨oF, List.mem_singleton_self _, by
      rw [Obj.parts_eq]; exact List.mem_cons_self⟩)
  · rw [hf2, hf, st0_blocks, ite_eq_right_of_eq_false _ _ (eq_false (blk_root_ne itF))]

open Classical in
theorem lookup_oX : (dg oW).lookup itX = some (hash2 itX) := by
  change List.lookup itX (((Obj.parts oW).filterMap Obj.item?).map fun x => (x, hash2 x)) = _
  rw [Obj.parts_eq]
  simp [Obj.item?, oW, oX, Obj.parts_eq, Obj.carried, List.filterMap]

/-- The clock of time `9`, without a restart. -/
noncomputable def T0 : Loc := P2.clock S1 9 []

/-- `P` delivered at time `9`. -/
noncomputable def T1 : Loc := Family.process T0 oP (dg oP)

/-- **A deferred item is retried when its parent lands.** `x` waits for `P` after the wrapper's
delivery; when `P` is delivered and admitted, the retry after it takes `x` alone, with its
delivery's digests, past the dependency and wire checks: `x` is seen and nothing waits. (The
test does not evaluate the stock `on_block` on `x`, so it claims no FG store entry.) -/
theorem deferred_item_retried_when_parent_lands :
    oX ∈ T1.seen ∧ T1.pending = [] := by
  classical
  obtain ⟨hf, hs, hp, -⟩ := S1_eq
  let C := Family.noteProposals T0 oP.parts (dg oP)
  have hfC : fgOf C = st0 := hf
  have hsC : C.seen = [oW] := hs
  have hpC : C.pending = [(oX, dg oW)] := hp
  have htC : C.time = 9 := rfl
  have hparts : oP.parts.reverse = [oP] := by rw [Obj.parts_eq]; rfl
  unfold T1 Family.process
  rw [hparts]
  simp only [List.foldl_cons, List.foldl_nil]
  have hnm : ¬ Family.missingDependency C oP := by
    rintro ⟨i, hi, hm⟩
    cases hi
    have hg : C.node.fg.blocks 0 = some Gen := by
      change (fgOf C).blocks 0 = _; rw [hfC]; rfl
    rw [show Wire.parentRoot ep2.genesisRoot itP.parent = 0 from rfl, hg] at hm
    cases hm.1
  have hfr := ingest_frame C oP (dg oP) hnm
  obtain ⟨st1, hon, hs1⟩ := onBlock_init (blk_root_ne itP) blkP_parent rfl rfl []
  have hadm := ingest_admit (L := C) (o := oP) (i := itP) (k := k0) (s := 1) (d := hash2 itP)
    (ds := dg oP) (by rw [hsC]; simp [oP, oW])
    (Family.not_futureSlot_item _ rfl (by rw [htC]; change 1 ≤ sp2.toParams.slotOf 9; decide))
    hnm rfl rfl (lookup_self itP _ [])
    ⟨by change ((fgOf C).blocks (blk itP).root).isNone = true; rw [hfC, st0_blkP]; rfl,
      rfl, rfl, ⟨Gen, by change (fgOf C).blocks 0 = _; rw [hfC]; rfl, Or.inl rfl⟩,
      by simp [itP], Or.inl rfl⟩
  generalize hV : Family.release (Family.ingest C oP (dg oP)) = V
  have hV' := release_eq (Family.ingest C oP (dg oP))
  rw [hV] at hV'
  have hpV : V.pending = [(oX, dg oW)] := by rw [hV'.2.2.1, hfr.1, hpC]
  have hbV : (fgOf V).blocks = blocks1 (blk itP) := by
    rw [← hV, fgOf_release, hadm.2, htC, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), hfC]
    rw [show ({st0 with atts := []} : Store sp2.toParams (Header sp2.n)) = st0 from rfl] at hon
    change (Option.getD (Store.onBlock st0 (blk itP)) st0).blocks = _
    rw [hon]; exact hs1.1
  have hP : (fgOf V).blocks (blk itP).root = some (blk itP) := by
    rw [hbV]; exact blocks1_root _
  have hmX := not_missing_oX hP
  rw [hpV, List.length_singleton, retry_one hpV hmX]
  let K : Loc := {V with pending := []}
  have hfK : fgOf K = fgOf V := rfl
  have hnmK : ¬ Family.missingDependency K oX := not_missing_oX (by rw [hfK]; exact hP)
  have hXP : (blk itX).root ≠ (blk itP).root := by
    simp only [blk, Wire.Item.beacon, Wire.taggedRoot, ep2]
    simpa using fun h => (by
      have := congrArg Wire.Item.slot (hash2_injective h); simp [itP, itX] at this)
  have hadmX := ingest_admit (L := K) (o := oX) (i := itX) (k := k0) (s := 2) (d := hash2 itX)
    (ds := dg oW)
    (by
      change oX ∉ V.seen
      rw [hV'.2.1]
      rcases hfr.2.2.2.1 with h | h <;> rw [h, hsC] <;> simp [oX, oP, oW])
    (Family.not_futureSlot_item _ rfl (by
      change 2 ≤ sp2.toParams.slotOf V.time; rw [hV'.2.2.2.1, hfr.2.1, htC]; decide))
    hnmK rfl rfl lookup_oX
    ⟨by
      change ((fgOf K).blocks (blk itX).root).isNone = true
      rw [hfK, hbV, blocks1, Function.update_of_ne hXP, st0_blocks,
        ite_eq_right_of_eq_false _ _ (eq_false (blk_root_ne itX))]; rfl,
      rfl, rfl, ⟨blk itP, by
        change (fgOf K).blocks (Wire.parentRoot ep2.genesisRoot itX.parent) = _
        rw [parentRoot_P' rfl, hfK]; exact hP, Or.inl rfl⟩,
      by simp [itX], Or.inl rfl⟩
  have hfrX := ingest_frame K oX (dg oW) hnmK
  have hX' := release_eq (Family.ingest K oX (dg oW))
  exact ⟨by rw [show ∀ Y : Loc, Family.retry 0 Y = Y from fun _ => rfl, hX'.2.1]; exact hadmX.1,
    by rw [show ∀ Y : Loc, Family.retry 0 Y = Y from fun _ => rfl, hX'.2.2.1, hfrX.1]⟩

end Deferred

end Consensus.EpbsGoldilocks.MultiNode.OwnRecord

end
