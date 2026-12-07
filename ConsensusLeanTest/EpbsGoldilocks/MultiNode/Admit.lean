module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Stages
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot

@[expose] public section

/-! # The two-node run: admitting the block and releasing its envelope

`ingest_item`: a node admits `oItem` at time `4`: its store accepts `B2`, its AC records `B2` at
`4`, and the eager builder `k1` reserves `bid1` for `B2`. `release_env`: the builder step of `k1`
then queues the envelope binding `B2`, with `bid1`'s digest, which `recordOwn_env` samples. -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks Kit Model

variable {k : Fin pub2.n} {R : Req}

theorem bid1_slot : bid1.slot = 1 := rfl

/-- The envelope binding `B2`, signed by `k1` with `bid1`'s digest. -/
noncomputable def P2env : Envelope pub2.n := ⟨k1, 1, B2.root, bid1.digest⟩

theorem payloadId_B2 (hit : ItemOK bid1 it2) : payloadId B2 = ⟨1, B2.root, bid1.digest⟩ := by
  change (⟨B2.slot, B2.root, it2.header.bid.digest⟩ : PayloadId) = _
  rw [show B2.slot = it2.slot from rfl, hit.slot, hit.bid]

theorem P2env_binds (hit : ItemOK bid1 it2) (hbk : bid1.builder = k1) : P2env.Binds B2 id := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · change k1 = it2.header.bid.builder; rw [hit.bid, hbk]
  · change 1 = it2.slot; rw [hit.slot]
  · change bid1.digest = it2.header.bid.digest; rw [hit.bid]

theorem released_ite {c : Prop} [Decidable c] (U : Loc) (r : List (Wire.Object pub2.n))
    (x : List (Nat × PaymentEvidence pub2.n))
    (y : List (Bid pub2.n × Nat)) :
    (if c then {U with relay := r, certificates := x, reservations := y}
      else U).released = U.released := by
  split <;> rfl

theorem released_ingest (L : Loc) (o : Wire.Object pub2.n) (ds : List (Wire.Item pub2.n × Nat)) :
    (Family.ingest L o ds).released = L.released := by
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
      · exact (released_ite _ _ _ _).trans rfl
      · rfl
    · rfl

theorem offered_ite {c : Prop} [Decidable c] (U : Loc) (r : List (Wire.Object pub2.n))
    (x : List (Nat × PaymentEvidence pub2.n))
    (y : List (Bid pub2.n × Nat)) :
    (if c then {U with relay := r, certificates := x, reservations := y}
      else U).offered = U.offered := by
  split <;> rfl

theorem mem_blocks_ite {c : Prop} [Decidable c] {U : Loc} {r : List (Wire.Object pub2.n)}
    {x : List (Nat × PaymentEvidence pub2.n)}
    {y : List (Bid pub2.n × Nat)} {e : Blk × Time} (h : e ∈ U.node.ac.blocks) :
    e ∈ (if c then {U with relay := r, certificates := x, reservations := y}
      else U).node.ac.blocks := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact h

theorem res_ite {c : Prop} [Decidable c] {U : Loc} {r : List (Wire.Object pub2.n)}
    {x : List (Nat × PaymentEvidence pub2.n)}
    {y z : List (Bid pub2.n × Nat)} (hc : c) (hy : y = z) :
    (if c then {U with relay := r, certificates := x, reservations := y}
      else U).reservations = z := by
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact hy

theorem ite_pos_eq {α : Type} {c : Prop} [Decidable c] {a b z : α} (hc : c) (ha : a = z) :
    (if c then a else b) = z := by
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact ha

theorem release_node (L : Loc) : (Family.release L).node = L.node := by
  classical
  unfold Family.release
  dsimp only
  split <;> rfl

theorem release_seen (L : Loc) : (Family.release L).seen = L.seen := by
  classical
  unfold Family.release
  dsimp only
  split <;> rfl

theorem seen_ite {c : Prop} [Decidable c] (U : Loc) (r : List (Wire.Object pub2.n))
    (x : List (Nat × PaymentEvidence pub2.n))
    (y : List (Bid pub2.n × Nat)) :
    (if c then {U with relay := r, certificates := x, reservations := y} else U).seen = U.seen := by
  split <;> rfl

/-- Admitting an object adds at most that object to the seen log. -/
theorem seen_ingest (L : Loc) (o : Wire.Object pub2.n) (ds : List (Wire.Item pub2.n × Nat)) :
    (Family.ingest L o ds).seen = L.seen ∨ (Family.ingest L o ds).seen = o :: L.seen := by
  classical
  unfold Family.ingest
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  refine Or.inr ?_
  dsimp only
  split
  · split <;> rfl
  · split <;> rfl
  · rfl
  · split
    · split
      · exact (seen_ite _ _ _ _).trans rfl
      · rfl
    · rfl

/-- Admitting an unseen data object adds it to the seen log. -/
theorem mem_seen_ingest {L : Loc} {o : Wire.Object pub2.n} {d : Wire.Body pub2.n}
    (hm : o.msg = .data d) (hw : ¬ Wire.Forwarding o)
    (hf : ¬ Family.futureSlot L o) (ds : List (Wire.Item pub2.n × Nat)) :
    o ∈ (Family.ingest L o ds).seen := by
  classical
  by_cases hn : o ∈ L.seen
  · rcases seen_ingest L o ds with h | h <;> rw [h]
    · exact hn
    · exact List.mem_cons_self
  · suffices (Family.ingest L o ds).seen = o :: L.seen by rw [this]; exact List.mem_cons_self
    unfold Family.ingest
    rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_right_of_eq_false _ _ (eq_false hf),
      ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨i, hi, -⟩; rw [hm] at hi; cases hi))]
    dsimp only
    split
    · split <;> rfl
    · split <;> rfl
    · rfl
    · split
      · split
        · exact (seen_ite _ _ _ _).trans rfl
        · rfl
      · rfl

/-- Admitting an unseen authentic AC message: it is seen, and the node handles it. -/
theorem ingest_data {L : Loc} {o : Wire.Object pub2.n} {m : Message pub2.n} (hn : o ∉ L.seen)
    (hf : ¬ Family.futureSlot L o)
    (hm : o.msg = .data (.ac m)) (ha : Wire.authentic o m) (ds : List (Wire.Item pub2.n × Nat)) :
    (Family.ingest L o ds).seen = o :: L.seen ∧
      (Family.ingest L o ds).node.ac = ((epbsAC (Family.params L)).step L.key L.node.ac
        (Node.frame L.node) L.time (.message m)).1 := by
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
  exact ⟨rfl, rfl⟩

/-- One processing step (admission of `x`, builder step, retry) keeps "an envelope object `o` is
seen only if its envelope `P` is held". -/
theorem Inv.heldStep {ph : Bool} {T : Time} {b : Bid pub2.n} {it : Wire.Item pub2.n} {u : Loc}
    (hu : Inv b it k ph T R u) {x : Wire.Object pub2.n} (hx : ObjGood b it ph x) (hxS : x ∈ R.objs)
    {ds : List (Wire.Item pub2.n × Nat)} (hds : ∀ i d, (i, d) ∈ ds → d = hash2 i)
    (hs0 : ph = false → sp2.slot T = 0 ∨ T = 4) {o : Wire.Object pub2.n} {P : Envelope pub2.n}
    (hm : o.msg = .data (.ac (.envelope P))) (ha : Wire.authentic o (.envelope P))
    (hgP : P.root ≠ sp2.genesisRoot)
    (hsh : o ∈ u.seen → ∃ τ, (P, τ) ∈ u.node.ac.envelopes) (atTick := false) :
    let v := Family.release (Family.ingest u x ds)
    o ∈ (Family.retry (if atTick then 0 else v.pending.length) v).seen →
      ∃ τ, (P, τ) ∈
        (Family.retry (if atTick then 0 else v.pending.length) v).node.ac.envelopes := by
  have hv := (hu.ingest hx hxS hds hs0).release
  dsimp only
  rw [hv.pending, List.length_nil, ite_self, Family.retry, release_seen, release_node]
  intro hmem
  by_cases ho : o ∈ u.seen
  · obtain ⟨τ, hτ⟩ := hsh ho
    exact ⟨τ, ((hu.addEnv hτ).ingest hx hxS hds hs0).reqE _ List.mem_cons_self⟩
  · obtain rfl : o = x := by
      rcases seen_ingest u x ds with h | h <;> rw [h] at hmem
      · exact absurd hmem ho
      · exact (List.mem_cons.1 hmem).resolve_right ho
    obtain ⟨τ, hτ, -⟩ := env_step (sp := sp2) u.key u.node.ac (Node.frame u.node) u.time P
      hgP
    refine ⟨τ, ?_⟩
    erw [(ingest_data ho (Family.not_futureSlot_of_msg _ (by simp [hm]) (by simp [hm])
      (by simp [hm])) hm ha ds).2]
    exact hτ

/-- Processing any object keeps "an envelope object `o` is seen only if its envelope `P` is held";
afterwards the processed object, if it is an envelope, is seen. -/
theorem Inv.processSH {ph : Bool} {T : Time} {b : Bid pub2.n} {it : Wire.Item pub2.n} {L : Loc}
    (h : Inv b it k ph T R L) {x : Wire.Object pub2.n}
    (hx : ObjGood b it ph x) (hxS : ∀ y ∈ x.parts, y ∈ R.objs)
    {ds : List (Wire.Item pub2.n × Nat)}
    (hds : ∀ i d, (i, d) ∈ ds → d = hash2 i) (hs0 : ph = false → sp2.slot T = 0 ∨ T = 4)
    {o : Wire.Object pub2.n} {P : Envelope pub2.n} (hm : o.msg = .data (.ac (.envelope P)))
    (ha : Wire.authentic o (.envelope P))
    (hgP : P.root ≠ sp2.genesisRoot) (hsh : o ∈ L.seen → ∃ τ, (P, τ) ∈ L.node.ac.envelopes) :
    (o ∈ (Family.process L x ds).seen → ∃ τ, (P, τ) ∈ (Family.process L x ds).node.ac.envelopes) ∧
      ∀ Q, x.msg = .data (.ac (.envelope Q)) → x ∈ (Family.process L x ds).seen := by
  let f := fun (u : Loc) (y : Wire.Object pub2.n) =>
    let v := Family.release (Family.ingest u y ds)
    Family.retry v.pending.length v
  have hfold : ∀ (l : List (Wire.Object pub2.n)) (u : Loc), (∀ y ∈ l, y ∈ x.parts) →
      Inv b it k ph T R u → (o ∈ u.seen → ∃ τ, (P, τ) ∈ u.node.ac.envelopes) →
      Inv b it k ph T R (l.foldl f u) ∧
        (o ∈ (l.foldl f u).seen → ∃ τ, (P, τ) ∈ (l.foldl f u).node.ac.envelopes) := by
    intro l
    induction l with
    | nil => intro u _ hu hs; exact ⟨hu, hs⟩
    | cons y l ih =>
      intro u hl hu hs
      have hyx := hl y List.mem_cons_self
      have hv := (hu.ingest (hx.part hyx) (hxS y hyx) hds hs0).release
      refine ih _ (fun z hz => hl z (List.mem_cons_of_mem _ hz)) ?_
        (hu.heldStep (hx.part hyx) (hxS y hyx) hds hs0 hm ha hgP hs)
      simpa only [f, hv.pending, List.length_nil, Family.retry] using hv
  let U := Family.noteProposals L x.parts ds
  have hU := h.noteProposals x.parts ds
  refine ⟨(hfold x.parts.reverse U (fun y hy => List.mem_reverse.1 hy) hU hsh).2, fun Q hd => ?_⟩
  change x ∈ (x.parts.reverse.foldl f U).seen
  rw [Obj.parts_eq, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hJ := (hfold _ U (fun y hy => by
    rw [Obj.parts_eq]; exact List.mem_cons_of_mem _ (List.mem_reverse.1 hy)) hU hsh).1
  have hv := (hJ.ingest hx (hxS x (Obj.Contains.refl x)) hds hs0).release
  simp only [f, hv.pending, List.length_nil, Family.retry, release_seen]
  exact mem_seen_ingest hd (by rintro ⟨_, h | ⟨_, h⟩⟩ <;> simp [hd] at h)
    (Family.not_futureSlot_of_msg _ (by simp [hd]) (by simp [hd])
    (by simp [hd])) ds

/-- Processing an authentic envelope object holds its envelope, given that it is held if the
object was seen before. -/
theorem Inv.processHeld {ph : Bool} {T : Time} {b : Bid pub2.n} {it : Wire.Item pub2.n} {L : Loc}
    (h : Inv b it k ph T R L) {o : Wire.Object pub2.n}
    (ho : ObjGood b it ph o) (hoS : ∀ x ∈ o.parts, x ∈ R.objs)
    {ds : List (Wire.Item pub2.n × Nat)}
    (hds : ∀ i d, (i, d) ∈ ds → d = hash2 i) (hs0 : ph = false → sp2.slot T = 0 ∨ T = 4)
    {P : Envelope pub2.n} (hm : o.msg = .data (.ac (.envelope P)))
    (ha : Wire.authentic o (.envelope P))
    (hgP : P.root ≠ sp2.genesisRoot) (hsh : o ∈ L.seen → ∃ τ, (P, τ) ∈ L.node.ac.envelopes) :
    ∃ τ, (P, τ) ∈ (Family.process L o ds).node.ac.envelopes :=
  let H := h.processSH ho hoS hds hs0 hm ha hgP hsh
  H.1 (H.2 _ hm)

theorem retry_transition (U : Loc) (o) (r) (n : Nat) (hp : U.pending = []) :
    Family.retry n (Family.publish U o r) = Family.publish U o r := by
  cases n with
  | zero => rfl
  | succ k =>
    unfold Family.retry
    rw [show (Family.publish U o r).pending = U.pending from rfl, hp]
    rfl

/-- Recording an own object: the seen log is that of its admission step. -/
theorem recordOwn_seen (L : Loc) (o : Wire.Object pub2.n) (ds : List (Wire.Item pub2.n × Nat))
    (hp : let V := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
      (Family.retry (if L.atTick then 0 else V.pending.length) V).pending = []) :
    let V := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
    (Family.recordOwn L o ds).seen =
      (Family.retry (if L.atTick then 0 else V.pending.length) V).seen := by
  classical
  dsimp only at hp
  unfold Family.recordOwn
  dsimp only
  let V := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  generalize Family.retry (if L.atTick then 0 else V.pending.length) V = U at hp ⊢
  split
  next e hmo =>
    split
    next => rw [retry_transition _ _ _ _ hp]; rfl
    next => rfl
  next => rfl

theorem Inv.recordOwnSH {ph : Bool} {T : Time} {b : Bid pub2.n} {it : Wire.Item pub2.n} {L : Loc}
    (h : Inv b it k ph T R L) {x : Wire.Object pub2.n}
    (hx : ObjGood b it ph x) (hxS : ∀ y ∈ x.parts, y ∈ R.objs)
    {ds : List (Wire.Item pub2.n × Nat)}
    (hds : ∀ i d, (i, d) ∈ ds → d = hash2 i) (hs0 : ph = false → sp2.slot T = 0 ∨ T = 4)
    {o : Wire.Object pub2.n} {P : Envelope pub2.n} (hm : o.msg = .data (.ac (.envelope P)))
    (ha : Wire.authentic o (.envelope P))
    (hgP : P.root ≠ sp2.genesisRoot) (hsh : o ∈ L.seen → ∃ τ, (P, τ) ∈ L.node.ac.envelopes) :
    o ∈ (Family.recordOwn L x ds).seen →
      ∃ τ, (P, τ) ∈ (Family.recordOwn L x ds).node.ac.envelopes := by
  have hN := h.noteProposals [x] ds
  have hU := ((hN.ingest hx (hxS x (Obj.Contains.refl x)) hds hs0).release).retry L.atTick
  rw [recordOwn_seen L x ds hU.pending]
  intro hmem
  obtain ⟨τ, hτ⟩ := hN.heldStep hx (hxS x (Obj.Contains.refl x)) hds hs0 hm ha hgP hsh L.atTick hmem
  exact ⟨τ, ((hU.addEnv hτ).recordOwnOf hx hs0).reqE _ List.mem_cons_self⟩

open Classical in
theorem lookup_item :
    List.lookup it2 (digests (P := P2) hash2 oItem : List (Wire.Item pub2.n × Nat)) =
      some (hash2 it2) := by
  change List.lookup it2 (((Obj.parts oItem).filterMap Obj.item?).map fun x => (x, hash2 x)) = _
  rw [Obj.parts_eq]
  simp [oItem, Obj.item?]

theorem oBid_mem_parts (hbo : oBid ∈ cs2) : oBid ∈ oItem.parts := by
  rw [Obj.parts_eq]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨oBid, hbo, Obj.Contains.refl _⟩)

/-- A node admits `oItem` in phase `false` at time `4`: `B2` is recorded at `4`, and the eager
builder `k1` reserves `bid1` for it. -/
theorem ingest_item {L : Loc} (h : Inv bid1 it2 k false 4 R L) (hit : ItemOK bid1 it2)
    (hbk : bid1.builder = k1) (hbo : oBid ∈ cs2) (hn : oItem ∉ L.seen) :
    (B2, (4 : Time)) ∈ (Family.ingest L oItem (digests (P := P2) hash2 oItem)).node.ac.blocks ∧
      (k = k1 → (Family.ingest L oItem (digests (P := P2) hash2 oItem)).reservations =
        [(bid1, B2.root)]) := by
  classical
  have hfg := h.fg0 rfl
  have hpar : Wire.parentRoot ep2.genesisRoot it2.parent = 0 := by
    rw [hit.parent]; rfl
  unfold Family.ingest
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
    rintro ⟨_, hfw | ⟨_, hfw⟩⟩ <;>
      cases hfw))]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Family.not_futureSlot_item L rfl (by
    rw [h.now]; change it2.slot ≤ sp2.slot 4; rw [hit.slot]; decide)))]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
    rintro ⟨i, hi, hnone⟩
    cases hi
    rw [hpar, hfg, st0_blocks, ite_eq_left rfl] at hnone
    cases hit.pp.symm.trans hnone.1))]
  dsimp only
  rw [show Obj.msg oItem = Msg.item it2 from rfl,
    show Obj.auth oItem = Auth.signed k0 (.proposer 1) from rfl]
  dsimp only
  rw [lookup_item]
  dsimp only
  have hcond : (L.node.fg.blocks (it2.beacon ep2.genesisRoot (hash2 it2) k0).root).isNone = true ∧
      it2.slot = 1 ∧ it2.header.bid.slot = 1 ∧
      (∃ P, L.node.fg.blocks (Wire.parentRoot ep2.genesisRoot it2.parent) = some P ∧
        (it2.header.parentPayload = none ∨
          it2.header.parentPayload = some P.acPayload.bid.digest)) ∧
      (∀ a ∈ it2.atts, a.WellFormed ∧ ∃ x ∈ oItem.parts,
        x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
      (it2.header.bid.builder = k0 ∨ Family.backed oItem.parts (.bid it2.header.bid)) := by
    refine ⟨?_, hit.slot, by rw [hit.bid]; rfl, ⟨Gen, ?_, Or.inl hit.pp⟩, by simp [hit.atts],
      Or.inr ⟨oBid, oBid_mem_parts hbo, by rw [hit.bid]; rfl, ?_⟩⟩
    · change (L.node.fg.blocks B2.root).isNone = true
      rw [hfg, st0_blocks, ite_eq_right_of_eq_false _ _ (eq_false (blk_root_ne it2))]; rfl
    · rw [hpar, hfg]; rfl
    · change Obj.auth oBid = _; rw [hit.bid, hbk]; rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
  have hsl : ¬ (Family.params L).toParams.slotOf L.time <
      (it2.beacon ep2.genesisRoot (hash2 it2) k0).slot := by
    rw [h.now]; change ¬ sp2.toParams.slotOf 4 < it2.slot; rw [hit.slot]; decide
  obtain ⟨st1, hon, hs1⟩ := onBlock_init (blk_root_ne it2) (B := B2)
    (by simp [blk, Wire.Item.beacon, hit.parent, Wire.parentRoot, ep2])
    (by simp [blk, Wire.Item.beacon, hit.slot])
    (by rw [show B2.fgPayload = it2.atts from rfl, hit.atts]; rfl) []
  have hon2 : Store.onBlock (P := (Family.params L).toParams) L.node.fg B2 = some st1 := by
    rw [hfg]; exact hon
  -- the node after `on_block`
  have hblk : ∀ (L2 : Loc), L2.node.fg = L.node.fg → L2.time = L.time → L2.key = L.key →
      (∀ e ∈ L2.node.ac.blocks, e = (Gen, 0)) →
      (B2, (4 : Time)) ∈
        (Family.transition L2 (Node.onBlock L2.key L2.node L2.time B2)).node.ac.blocks ∧
      (Family.transition L2 (Node.onBlock L2.key L2.node L2.time B2)).node.fg.blocks B2.root =
        some B2 := by
    intro L2 hf ht hk hb
    change (B2, (4 : Time)) ∈ (Node.onBlock (A := epbsAC (Family.params L2)) _ _ _ _).1.ac.blocks ∧
      (Node.onBlock (A := epbsAC (Family.params L2)) _ _ _ _).1.fg.blocks B2.root = some B2
    unfold Node.onBlock
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [ht]; exact hsl))]
    split
    · rename_i heq
      have := heq.symm.trans (hf ▸ hon2)
      cases this
    · rename_i fg' heq
      obtain rfl : fg' = st1 := Option.some.inj (heq.symm.trans (hf ▸ hon2))
      refine ⟨?_, ?_⟩
      swap
      · change fg'.blocks B2.root = some B2
        rw [hs1.1]; exact blocks1_self _
      have hB : (B2, (4 : Time)) = (eraseBlock B2, L2.time) := by rw [ht, h.now]; rfl
      rw [hB]
      apply onBlock_adds
      intro e he
      obtain rfl := hb e he
      exact fun hr => blk_root_ne it2 hr.symm
  have hgen : ∀ e ∈ L.node.ac.blocks, e = (Gen, 0) := fun e he => by
    rcases h.blocks e he with h' | ⟨h', -⟩
    · exact h'
    · cases h'
  have hrc : k = k1 → ep2.eager L.key.val = true ∧ it2.header.bid.builder = L.key ∧
      (L.reservations.lookup it2.header.bid).isNone = true := fun hk =>
    ⟨by rw [h.key, hk]; rfl, by rw [hit.bid, hbk, h.key, hk], by rw [h.res0 rfl]; rfl⟩
  refine ⟨mem_blocks_ite (hblk _ (by rfl) (by rfl) (by rfl) (by exact hgen)).1, fun hk => ?_⟩
  refine res_ite ?_ (ite_pos_eq (hrc hk) ?_)
  · exact (hblk _ (by rfl) (by rfl) (by rfl) (by exact hgen)).2
  · change L.reservations ++ [(it2.header.bid, B2.root)] = _
    rw [h.res0 rfl, hit.bid]
    rfl

theorem lookup_head {n : Nat} {β : Type} (x : Bid n) (y : β) (l : List (Bid n × β)) :
    List.lookup x ((x, y) :: l) = some y := by
  simp [List.lookup]

/-- After admitting `B2` at time `4`, the builder step of the eager builder `k1`, which offered
`bid1` and reserved it for `B2`, queues the envelope `P2env`. -/
theorem release_env {L : Loc} (h : Inv bid1 it2 k1 true 4 R L)
    (hb : (B2, (4 : Time)) ∈ L.node.ac.blocks) (hrel : L.released = [])
    (hres : L.reservations = [(bid1, B2.root)]) (hoff : (bid1, bid1.digest) ∈ L.offered)
    (hbk : bid1.builder = k1) :
    ∃ cs : List (Wire.Object pub2.n), cs = L.seen.filter (fun o => o.auth ≠ .none) ∧
      (Model.Msg.data (.ac (.envelope P2env)), cs) ∈ (Family.release L).outbox := by
  have hit := h.item rfl
  have ht : L.time = 4 := h.now
  have hs : (Family.params L).slot L.time = 1 := by rw [ht]; exact (by decide : sp2.slot 4 = 1)
  have hbB : B2.acPayload.bid = bid1 := hit.bid
  have hmem : B2 ∈ (L.node.ac.blocks.map Prod.fst).filter fun B =>
      B.acPayload.bid.builder == L.key && B.slot == (Family.params L).slot L.time &&
        B.parent.isSome := by
    refine List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hb, rfl⟩, ?_⟩
    rw [hs, hbB, hbk, h.key]
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨trivial, hit.slot⟩, rfl⟩
  have hall : ∀ X ∈ (L.node.ac.blocks.map Prod.fst).filter (fun B =>
      B.acPayload.bid.builder == L.key && B.slot == (Family.params L).slot L.time &&
        B.parent.isSome), X = B2 := by
    intro X hX
    obtain ⟨hX1, hX2⟩ := List.mem_filter.1 hX
    obtain ⟨⟨Y, τ⟩, hY, rfl⟩ := List.mem_map.1 hX1
    have hp : Y.parent.isSome = true := by simp only [Bool.and_eq_true] at hX2; exact hX2.2
    rcases h.blocks _ hY with h' | ⟨-, h', -⟩
    · cases h'; cases hp
    · exact h'
  obtain ⟨l, hl⟩ : ∃ l, L.offered = (bid1, bid1.digest) :: l := by
    have hall' := h.offered
    generalize L.offered = l at hoff hall' ⊢
    cases l with
    | nil => cases hoff
    | cons x l => exact ⟨l, by rw [hall' x List.mem_cons_self]⟩
  unfold Family.release
  dsimp only
  rw [hrel]
  simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hnone
    exfalso
    apply List.find?_eq_none.1 hnone B2 hmem
    simp only [decide_eq_true_eq]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [blk_proposer, h.key]; exact k0_ne_k1))]
    rw [hbB, hl, h.key, hres]
    erw [lookup_head, lookup_head]
    exact ⟨rfl, by simp [ep2, k1]⟩
  · rename_i X hX
    obtain rfl := hall X (List.mem_of_find?_eq_some hX)
    refine ⟨_, rfl, List.mem_append_right _ (List.mem_singleton.2 (Prod.ext ?_ rfl))⟩
    change Msg.data (Wire.Body.ac (Message.envelope P2env)) = Msg.data (Wire.Body.ac
      (Message.envelope ⟨L.key, _, B2.root, _⟩))
    congr 3
    rw [h.key, hs, hbB, hl,
      ite_eq_right_of_eq_false _ _ (eq_false (by rw [blk_proposer]; exact k0_ne_k1))]
    erw [lookup_head]
    rfl

/-- The envelope object `k1` releases, with carried objects `cs`. -/
noncomputable def oEnv (cs : List (Wire.Object pub2.n)) : Wire.Object pub2.n :=
  .mk (.signed k1 .builder) (.data (.ac (.envelope P2env))) cs

noncomputable abbrev oEnvE (cs : List (Wire.Object pub2.n)) : P2.Object := oEnv cs

/-- Recording its own envelope, `k1` samples `B2`'s payload by time `4`. -/
theorem recordOwn_env {L : Loc} (h : Inv bid1 it2 k1 true 4 R L)
    (hR : (B2, (4 : Time)) ∈ R.blocks) (hbk : bid1.builder = k1)
    {cs : List (Wire.Object pub2.n)} (ho : ObjGood bid1 it2 true (oEnv cs))
    (hoS : ∀ x ∈ (oEnv cs).parts, x ∈ R.objs)
    (hsh : oEnv cs ∈ L.seen → ∃ τ, (P2env, τ) ∈ L.node.ac.envelopes) :
    ∃ u ≤ (4 : Time), Inv bid1 it2 k1 true 4
      {R with obs := (payloadId B2, u) :: R.obs, envReq := (P2env, 4) :: R.envReq}
      (Family.recordOwn L (oEnv cs) (digests (P := P2) hash2 (oEnv cs))) := by
  classical
  have hU := ((h.ingest ho (hoS _ (Obj.Contains.refl _)) (digests_ok (oEnv cs))
    (fun h => by cases h)).release).retry
  have hit := h.item rfl
  obtain ⟨τ, hτ⟩ := h.heldStep ho (hoS _ (Obj.Contains.refl _)) (digests_ok (oEnv cs))
    (fun h => by cases h) (o := oEnv cs) (P := P2env) rfl rfl (blk_root_ne _) hsh false (by
      have hv := (h.ingest ho (hoS _ (Obj.Contains.refl _)) (digests_ok (oEnv cs))
        (fun h => by cases h)).release
      let V := Family.release (Family.ingest L (oEnv cs) (digests (P := P2) hash2 (oEnv cs)))
      change oEnv cs ∈ (Family.retry V.pending.length V).seen
      have hp : V.pending = [] := hv.pending
      rw [hp, List.length_nil, Family.retry]
      change oEnv cs ∈ (Family.release (Family.ingest L (oEnv cs) _)).seen
      rw [release_seen]
      exact mem_seen_ingest rfl (by rintro ⟨_, h | ⟨_, h⟩⟩ <;> cases h)
        (Family.not_futureSlot_of_msg _ (by simp [oEnv])
        (by simp [oEnv]) (by simp [oEnv])) _)
  have h1 := (hU.envLe _ hτ).trans (le_of_eq hU.now)
  have h2 := (hU.env _ hτ).2.2
  obtain rfl : τ = 4 := le_antisymm h1 h2
  replace hU := hU.addEnv hτ
  unfold Family.recordOwn
  dsimp only
  rw [show Obj.msg (oEnv cs) = .data (.ac (.envelope P2env)) from rfl]
  dsimp only
  rw [show Family.noteProposals L [oEnv cs] (digests (P := P2) hash2 (oEnv cs)) = L
    from by cases L; rfl]
  have hp := (h.ingest ho (hoS _ (Obj.Contains.refl _)) (digests_ok (oEnv cs))
    (fun h => by cases h)).release.pending
  have fuel : (if L.atTick then 0 else (Family.release (Family.ingest L (oEnv cs)
      (digests (P := P2) hash2 (oEnv cs)))).pending.length) =
      (Family.release (Family.ingest L (oEnv cs)
        (digests (P := P2) hash2 (oEnv cs)))).pending.length := by
    rw [hp, List.length_nil, ite_self]
  rw [fuel]
  let V := Family.release (Family.ingest L (oEnv cs) (digests (P := P2) hash2 (oEnv cs)))
  change Inv bid1 it2 k1 true 4 _ (Family.retry V.pending.length V) at hU
  generalize Family.retry V.pending.length V = U at hU ⊢
  have hcond : P2env.signer = L.key ∧ Wire.authentic (oEnv cs) (.envelope P2env) ∧
      ∃ B u, (B, u) ∈ U.node.ac.blocks ∧ P2env.Binds B id :=
    ⟨h.key.symm, rfl, B2, 4, hU.reqB _ hR, P2env_binds hit hbk⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
  have hA := hU.acCall (c := .message (.observation ⟨P2env.slot, P2env.root, P2env.payload⟩))
    (fun m hm => by cases hm; trivial) (fun x hx => by cases hx)
    (fun p hp => by cases hp; exact ⟨rfl, (payloadId_B2 hit).symm⟩) (fun P hP => by cases hP)
    (fun hp => by cases hp)
    (fun B hB => by cases hB) (fun hp => by cases hp) (fun h => by cases h)
  obtain ⟨u, hu, hu'⟩ := obs_step (sp := Family.params U) U.key U.node.ac (Node.frame U.node) U.time
    ⟨P2env.slot, P2env.root, P2env.payload⟩
  have hob : (⟨P2env.slot, P2env.root, P2env.payload⟩ : SampleObs) = payloadId B2 :=
    (payloadId_B2 hit).symm
  refine ⟨u, ?_, ?_⟩
  · rcases hu' with hu' | rfl
    · exact (hU.obsT _ hu').trans (le_of_eq hU.now)
    · exact le_of_eq hU.now
  · rw [← hob]
    exact ((hA.addObs hu).publish (origin := none) (fun x hx => by cases hx)).retry L.atTick

/-- Releasing candidates among which is an envelope `oEnv cs`: `k1` records its sample. -/
theorem releaseAll_env (hRb : (B2, (4 : Time)) ∈ R.blocks) (hbk : bid1.builder = k1)
    {cs : List (Wire.Object pub2.n)} :
    ∀ (cands : List P2.Object) (nd : Model.Node P2), (∀ c ∈ cands, ObjGood bid1 it2 true c) →
      (∀ c ∈ cands, releasable nd.seen c = true) →
      Inv bid1 it2 k1 true 4 (Rs R nd.seen) nd.st → oEnv cs ∈ cands →
      (oEnv cs ∈ nd.st.seen → ∃ τ, (P2env, τ) ∈ nd.st.node.ac.envelopes) →
      ∃ u ≤ (4 : Time),
        Inv bid1 it2 k1 true 4
          (Rs {R with obs := (payloadId B2, u) :: R.obs, envReq := (P2env, 4) :: R.envReq}
            (releaseAll P2 hash2 (base2.ownKey 1) nd cands).1.seen)
          (releaseAll P2 hash2 (base2.ownKey 1) nd cands).1.st ∧
        oEnv cs ∈ (releaseAll P2 hash2 (base2.ownKey 1) nd cands).2 := by
  intro cands
  induction cands with
  | nil => intro _ _ _ _ hm; cases hm
  | cons c cs' ih =>
    intro nd hg hr h hm hsh
    have hrel : (releasable nd.seen c && P2.dependencies.ready (closure nd.seen) c) = true := by
      simp only [Bool.and_eq_true]; exact ⟨hr c List.mem_cons_self, rfl⟩
    simp only [Model.releaseAll]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hrel)]
    dsimp only
    have hm' : Inv bid1 it2 k1 true 4 (Rs R (nd.seen ++ [c])) nd.st :=
      h.objs_mono (closure_mono fun x hx => List.mem_append_left _ hx)
    have hg' : ∀ c' ∈ cs', ObjGood bid1 it2 true c' :=
      fun c' h' => hg c' (List.mem_cons_of_mem _ h')
    have hr' : ∀ c' ∈ cs', releasable (nd.seen ++ [c]) c' = true :=
      fun c' h' => releasable_mono (hr c' (List.mem_cons_of_mem _ h'))
    by_cases hc : c = oEnv cs
    · subst hc
      obtain ⟨u, hu, hI⟩ := recordOwn_env hm' hRb hbk (hg _ List.mem_cons_self)
        (parts_mem_closure nd.seen _) hsh
      obtain ⟨h1, -⟩ := Inv.releaseAll
        (R := {R with obs := (payloadId B2, u) :: R.obs, envReq := (P2env, 4) :: R.envReq})
        (fun h => by cases h) (base2.ownKey 1) cs' ⟨_, nd.seen ++ [_]⟩ hg' hI
      exact ⟨u, hu, h1, List.mem_cons_self⟩
    · have hm2 := List.mem_of_ne_of_mem (Ne.symm hc) hm
      obtain ⟨u, hu, h1, h2⟩ := ih ⟨_, nd.seen ++ [c]⟩ hg' hr'
        (hm'.recordOwn (hg c List.mem_cons_self) (parts_mem_closure nd.seen c) (digests_ok c)
          (fun h => by cases h)) hm2
        (hm'.recordOwnSH (hg c List.mem_cons_self) (parts_mem_closure nd.seen c) (digests_ok c)
          (fun h => by cases h) (P := P2env) rfl rfl (blk_root_ne _) hsh)
      exact ⟨u, hu, h1, List.mem_cons_of_mem _ h2⟩

end Consensus.EpbsGoldilocks.MultiNode
