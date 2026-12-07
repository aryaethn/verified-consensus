module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.LongRun.Trace
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot

@[expose] public section

/-! # The long two-validator run: the tick of time `4`

At its tick of time `4` the node proposes `it1` (`o4`), admits its beacon `blk it1` at time `4`
(`ingest_o4`), queues the envelope binding it (`release_env`), releases that envelope at its
receive duty and records its own sample (`recordOwn_env`). These facts enter the invariant as
requirements, so they hold at every later cut (`inv_event4`, `inv_event5`). -/

namespace Consensus.EpbsGoldilocks.MultiNode.LongRun

open Goldilocks Kit Model

/-- The admitted beacon. -/
noncomputable abbrev B1 : Blk := blk it1

/-- The envelope binding `B1`. -/
noncomputable def P4 : Envelope pub1.n := ⟨k0, 1, B1.root, B1.input⟩

/-- The own sample of `B1`'s payload. -/
noncomputable def obs1 : SampleObs := ⟨1, B1.root, B1.input⟩

theorem released_ite {c : Prop} [Decidable c] (U : Loc) (r : List (Wire.Object pub1.n))
    (x : List (Nat × PaymentEvidence pub1.n))
    (y : List (Bid pub1.n × Nat)) :
    (if c then {U with relay := r, certificates := x, reservations := y}
      else U).released = U.released := by
  split <;> rfl

theorem released_ingest (L : Loc) (o : Wire.Object pub1.n) (ds : List (Wire.Item pub1.n × Nat)) :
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

theorem mem_blocks_ite {c : Prop} [Decidable c] {U : Loc} {r : List (Wire.Object pub1.n)}
    {x : List (Nat × PaymentEvidence pub1.n)}
    {y : List (Bid pub1.n × Nat)} {e : Blk × Time} (h : e ∈ U.node.ac.blocks) :
    e ∈ (if c then {U with relay := r, certificates := x, reservations := y}
      else U).node.ac.blocks := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact h

/-- The proposal object with carried objects `cs`. -/
noncomputable def o4 (k : Fin pub1.n) (cs : List (Wire.Object pub1.n)) : Wire.Object pub1.n :=
  .mk (.signed k (.proposer 1)) (.item it1) cs

open Classical in
theorem lookup_o4 (k : Fin pub1.n) (cs : List (Wire.Object pub1.n)) :
    (digests (P := P1) hash1 (o4 k cs)).lookup it1 = some (hash1 it1) := by
  change List.lookup it1 ((List.filterMap Obj.item? ((o4 k cs) :: Obj.parts.partsList cs)).map
    fun x => (x, hash1 x)) = _
  rw [List.filterMap_cons_some (f := Obj.item?) rfl, List.map_cons]
  simp [List.lookup]

/-- The node admits its proposal: `B1` is recorded at time `4`. -/
theorem ingest_o4 {R : Req} {L : Loc} (h : Inv it1 false 4 R L) (hit : ItemOK it1)
    (k : Fin pub1.n) (cs : List (Wire.Object pub1.n)) (hn : o4 k cs ∉ L.seen) (hk : k = k0) :
    (B1, (4 : Time)) ∈
      (Family.ingest L (o4 k cs) (digests (P := P1) hash1 (o4 k cs))).node.ac.blocks := by
  classical
  subst hk
  have hfg := h.fg0 rfl
  have hpar : Wire.parentRoot ep1.genesisRoot it1.parent = 0 := by
    rw [hit.parent]; rfl
  unfold Family.ingest
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
    rintro ⟨_, hfw | ⟨_, hfw⟩⟩ <;>
      cases hfw))]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Family.not_futureSlot_item L rfl (by
    rw [h.now]; change it1.slot ≤ sp1.slot 4; rw [hit.slot]; decide)))]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
    rintro ⟨i, hi, hnone⟩
    cases hi
    rw [hpar, hfg, st0_blocks, ite_eq_left rfl] at hnone
    cases hit.pp.symm.trans hnone.1))]
  have hlk := lookup_o4 k0 cs
  dsimp only
  rw [show Obj.msg (o4 k0 cs) = Msg.item it1 from rfl,
    show Obj.auth (o4 k0 cs) = Auth.signed k0 (.proposer 1) from rfl]
  dsimp only
  rw [hlk]
  dsimp only
  have hcond : (L.node.fg.blocks (it1.beacon ep1.genesisRoot (hash1 it1) k0).root).isNone = true ∧
      it1.slot = 1 ∧ it1.header.bid.slot = 1 ∧
      (∃ P, L.node.fg.blocks (Wire.parentRoot ep1.genesisRoot it1.parent) = some P ∧
        (it1.header.parentPayload = none ∨
          it1.header.parentPayload = some P.acPayload.bid.digest)) ∧
      (∀ a ∈ it1.atts, a.WellFormed ∧ ∃ x ∈ (o4 k0 cs).parts,
        x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
      (it1.header.bid.builder = k0 ∨ Family.backed (o4 k0 cs).parts (.bid it1.header.bid)) := by
    refine ⟨?_, hit.slot, by rw [hit.bid], ⟨G1, ?_, Or.inl hit.pp⟩, by simp [hit.atts],
      Or.inl (by rw [hit.bid])⟩
    · change (L.node.fg.blocks B1.root).isNone = true
      rw [hfg, st0_blocks, ite_eq_right_of_eq_false _ _ (eq_false (blk_root_ne it1))]; rfl
    · rw [hpar, hfg]; rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
  apply mem_blocks_ite
  change (B1, (4 : Time)) ∈ (Node.onBlock (A := epbsAC (Family.params L)) _ _ _ _).1.ac.blocks
  unfold Node.onBlock
  have hsl : ¬ (Family.params L).toParams.slotOf L.time <
      (it1.beacon ep1.genesisRoot (hash1 it1) k0).slot := by
    rw [h.now]; change ¬ sp1.toParams.slotOf 4 < it1.slot; rw [hit.slot]; decide
  rw [ite_eq_right_of_eq_false _ _ (eq_false hsl)]
  obtain ⟨st1, hon, -⟩ := onBlock_init (blk_root_ne it1) (B := B1)
    (by simp [blk, Wire.Item.beacon, hit.parent, Wire.parentRoot, ep1])
    (by simp [blk, Wire.Item.beacon, hit.slot])
    (by rw [show B1.fgPayload = it1.atts from rfl, hit.atts]; rfl) []
  have hon0 : L.node.fg.onBlock B1 = some st1 := by rw [hfg]; exact hon
  have hon2 : Store.onBlock (P := (Family.params L).toParams) L.node.fg B1 = some st1 := hon0
  split
  · rename_i heq
    have := heq.symm.trans hon2
    cases this
  · dsimp only
    have hB : (B1, (4 : Time)) = (eraseBlock B1, L.time) := by rw [h.now]; rfl
    rw [hB]
    apply onBlock_adds
    intro e he
    rcases h.blocks e he with h' | ⟨h', -⟩
    · cases h'; exact fun hr => blk_root_ne it1 hr.symm
    · cases h'

/-- After admitting `B1` at time `4`, the builder step queues the envelope binding it. -/
theorem release_env {R : Req} {L : Loc} (h : Inv it1 true 4 R L)
    (hb : (B1, (4 : Time)) ∈ L.node.ac.blocks) (hrel : L.released = []) :
    ∃ (P : Envelope pub1.n) (cs : List (Wire.Object pub1.n)),
      cs = L.seen.filter (fun o => o.auth ≠ .none) ∧
      (Model.Msg.data (.ac (.envelope P)), cs) ∈ (Family.release L).outbox ∧
      P.slot = 1 ∧ P.root = B1.root ∧ P.payload = B1.input ∧ P.signer = k0 := by
  classical
  have ht : L.time = 4 := h.now
  have hs : (Family.params L).slot L.time = 1 := by rw [ht]; exact (by decide : sp1.slot 4 = 1)
  unfold Family.release
  dsimp only
  have hmem : B1 ∈ (L.node.ac.blocks.map Prod.fst).filter fun B =>
      B.acPayload.bid.builder == L.key && B.slot == (Family.params L).slot L.time &&
        B.parent.isSome := by
    refine List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hb, rfl⟩, ?_⟩
    rw [hs]
    simp only [Bool.and_eq_true, beq_iff_eq]
    have hbk : B1.acPayload.bid.builder = L.key := by
      rw [h.key]; change it1.header.bid.builder = k0; rw [(h.item rfl).bid]
    exact ⟨⟨beq_iff_eq.2 hbk, (h.item rfl).slot⟩, rfl⟩
  split
  · rename_i hc
    exfalso
    revert hc
    rw [hrel]
    simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte]
    intro hnone
    have := List.find?_eq_none.1 hnone B1 hmem
    let candidates := (L.node.ac.blocks.map Prod.fst).filter fun B =>
      B.acPayload.bid.builder == L.key && B.slot == (Family.params L).slot L.time && B.parent.isSome
    have hprop : B1.proposer = L.key := h.key.symm
    have hex : (candidates.reverse.find? (fun B => B.proposer == L.key)).isSome :=
      List.find?_isSome.2 ⟨B1, List.mem_reverse.2 hmem, beq_iff_eq.2 hprop⟩
    obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hex
    have hXm := List.mem_filter.1 (List.mem_reverse.1 (List.mem_of_find?_eq_some hX))
    obtain ⟨⟨Y, τ⟩, hY, rfl⟩ := List.mem_map.1 hXm.1
    obtain rfl : Y = B1 := by
      rcases h.blocks _ hY with h' | ⟨-, h', -⟩
      · have hp : Y.parent.isSome = true := by
          have := hXm.2; simp only [Bool.and_eq_true] at this; exact this.2
        cases h'; cases hp
      · exact h'
    simp only [hprop, ↓reduceIte, decide_eq_true_eq] at this
    exact this hX
  · rename_i X hX
    have hXm : X ∈ (L.node.ac.blocks.map Prod.fst).filter fun B =>
        B.acPayload.bid.builder == L.key && B.slot == (Family.params L).slot L.time &&
          B.parent.isSome := by
      split at hX
      · cases hX
      · exact List.mem_of_find?_eq_some hX
    obtain ⟨hX1, hX2⟩ := List.mem_filter.1 hXm
    obtain ⟨⟨Y, τ⟩, hY, rfl⟩ := List.mem_map.1 hX1
    have hp : Y.parent.isSome = true := by simp only [Bool.and_eq_true] at hX2; exact hX2.2
    obtain rfl : Y = B1 := by
      rcases h.blocks _ hY with h' | ⟨-, h', -⟩
      · cases h'; cases hp
      · exact h'
    refine ⟨_, _, rfl, List.mem_append_right _ (List.mem_singleton_self _), hs, rfl, ?_, h.key⟩
    dsimp only
    split
    · rfl
    · rename_i hne; exact absurd h.key.symm hne

theorem Inv.addObs {ph : Bool} {T : Time} {R : Req} {L : Loc} (h : Inv it1 ph T R L)
    {e : SampleObs × Time} (he : e ∈ L.node.ac.observations) :
    Inv it1 ph T {R with obs := e :: R.obs} L :=
  { h with
    reqO := fun e' he' => by
      rcases List.mem_cons.1 he' with rfl | he'
      · exact he
      · exact h.reqO e' he' }

theorem Inv.addBlock {ph : Bool} {T : Time} {R : Req} {L : Loc} (h : Inv it1 ph T R L)
    {e : Blk × Time} (he : e ∈ L.node.ac.blocks) (hfix : eraseBlock e.1 = e.1) :
    Inv it1 ph T {R with blocks := e :: R.blocks} L :=
  { h with
    reqFix := fun e' he' => by
      rcases List.mem_cons.1 he' with rfl | he'
      · exact hfix
      · exact h.reqFix e' he'
    reqB := fun e' he' => by
      rcases List.mem_cons.1 he' with rfl | he'
      · exact he
      · exact h.reqB e' he' }

/-- The envelope object released at the receive duty. -/
noncomputable def oEnv (P : Envelope pub1.n) (cs : List (Wire.Object pub1.n)) :
    Wire.Object pub1.n :=
  .mk (.signed k0 .builder) (.data (.ac (.envelope P))) cs

theorem Inv.addEnv {ph : Bool} {T : Time} {R : Req} {L : Loc} (h : Inv it1 ph T R L)
    {e : Envelope pub1.n × Time} (he : e ∈ L.node.ac.envelopes) :
    Inv it1 ph T {R with envReq := e :: R.envReq} L :=
  { h with
    reqE := fun e' he' => by
      rcases List.mem_cons.1 he' with rfl | he'
      · exact he
      · exact h.reqE e' he' }

/-! ## Holding an own envelope

An envelope object that is seen only with its envelope held stays so through every processing
step (`Inv.heldStep`, `Inv.processSH`, `Inv.recordOwnSH`); processing it holds its envelope
(`Inv.processHeld`). An object never carries itself (`not_mem_carried`). -/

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

theorem seen_ite {c : Prop} [Decidable c] (U : Loc) (r : List (Wire.Object pub1.n))
    (x : List (Nat × PaymentEvidence pub1.n))
    (y : List (Bid pub1.n × Nat)) :
    (if c then {U with relay := r, certificates := x, reservations := y} else U).seen = U.seen := by
  split <;> rfl

/-- Admitting an object adds at most that object to the seen log. -/
theorem seen_ingest (L : Loc) (o : Wire.Object pub1.n) (ds : List (Wire.Item pub1.n × Nat)) :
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

/-- Admitting a data object leaves it seen. -/
theorem mem_seen_ingest {L : Loc} {o : Wire.Object pub1.n} {d : Wire.Body pub1.n}
    (hm : o.msg = .data d) (hw : ¬ Wire.Forwarding o)
    (hf : ¬ Family.futureSlot L o) (ds : List (Wire.Item pub1.n × Nat)) :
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

/-- Admitting an unseen authentic AC message: the node handles it. -/
theorem ingest_data {L : Loc} {o : Wire.Object pub1.n} {m : Message pub1.n} (hn : o ∉ L.seen)
    (hf : ¬ Family.futureSlot L o)
    (hm : o.msg = .data (.ac m)) (ha : Wire.authentic o m) (ds : List (Wire.Item pub1.n × Nat)) :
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
  rfl

theorem not_mem_carried {n : Nat} {Role Item Body : Type} (o : Obj n Role Item Body) :
    o ∉ o.carried := fun h => by
  have h1 := List.sizeOf_lt_of_mem h
  have h2 := Obj.carried_size_lt o
  omega

section Held

variable {it : Wire.Item pub1.n} {ph : Bool} {T : Time} {R : Req}

/-- One processing step keeps "the envelope object `o` is seen only with `P` held". -/
theorem Inv.heldStep {u : Loc} (hu : Inv it ph T R u) {x : Wire.Object pub1.n}
    (hx : ObjGood it ph x) (hxS : x ∈ R.objs) {ds : List (Wire.Item pub1.n × Nat)}
    (hds : ∀ i d, (i, d) ∈ ds → d = hash1 i) (hs0 : ph = false → sp1.slot T = 0 ∨ T = 4)
    {o : Wire.Object pub1.n} {P : Envelope pub1.n}
    (hm : o.msg = .data (.ac (.envelope P))) (ha : Wire.authentic o (.envelope P))
    (hgP : P.root ≠ sp1.genesisRoot)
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
    have hE : Inv it ph T {R with envReq := (P, τ) :: R.envReq} u :=
      { hu with
        reqE := fun e' he' => by
          rcases List.mem_cons.1 he' with rfl | he'
          · exact hτ
          · exact hu.reqE e' he' }
    exact ⟨τ, (hE.ingest hx hxS hds hs0).reqE _ List.mem_cons_self⟩
  · obtain rfl : o = x := by
      rcases seen_ingest u x ds with h | h <;> rw [h] at hmem
      · exact absurd hmem ho
      · exact (List.mem_cons.1 hmem).resolve_right ho
    obtain ⟨τ, hτ, -⟩ := env_step (sp := sp1) u.key u.node.ac (Node.frame u.node) u.time P
      hgP
    refine ⟨τ, ?_⟩
    erw [ingest_data ho (Family.not_futureSlot_of_msg _ (by simp [hm]) (by simp [hm])
      (by simp [hm])) hm ha ds]
    exact hτ

/-- Processing any object keeps "`o` is seen only with `P` held"; a processed envelope object is
seen afterwards. -/
theorem Inv.processSH {L : Loc} (h : Inv it ph T R L) {x : Wire.Object pub1.n}
    (hx : ObjGood it ph x) (hxS : ∀ y ∈ x.parts, y ∈ R.objs) {ds : List (Wire.Item pub1.n × Nat)}
    (hds : ∀ i d, (i, d) ∈ ds → d = hash1 i) (hs0 : ph = false → sp1.slot T = 0 ∨ T = 4)
    {o : Wire.Object pub1.n} {P : Envelope pub1.n} (hm : o.msg = .data (.ac (.envelope P)))
    (ha : Wire.authentic o (.envelope P))
    (hgP : P.root ≠ sp1.genesisRoot) (hsh : o ∈ L.seen → ∃ τ, (P, τ) ∈ L.node.ac.envelopes) :
    (o ∈ (Family.process L x ds).seen → ∃ τ, (P, τ) ∈ (Family.process L x ds).node.ac.envelopes) ∧
      ∀ Q, x.msg = .data (.ac (.envelope Q)) → x ∈ (Family.process L x ds).seen := by
  let f := fun (u : Loc) (y : Wire.Object pub1.n) =>
    let v := Family.release (Family.ingest u y ds)
    Family.retry v.pending.length v
  have hfold : ∀ (l : List (Wire.Object pub1.n)) (u : Loc), (∀ y ∈ l, y ∈ x.parts) →
      Inv it ph T R u → (o ∈ u.seen → ∃ τ, (P, τ) ∈ u.node.ac.envelopes) →
      Inv it ph T R (l.foldl f u) ∧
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
theorem Inv.processHeld {L : Loc} (h : Inv it ph T R L) {o : Wire.Object pub1.n}
    (ho : ObjGood it ph o) (hoS : ∀ x ∈ o.parts, x ∈ R.objs) {ds : List (Wire.Item pub1.n × Nat)}
    (hds : ∀ i d, (i, d) ∈ ds → d = hash1 i) (hs0 : ph = false → sp1.slot T = 0 ∨ T = 4)
    {P : Envelope pub1.n} (hm : o.msg = .data (.ac (.envelope P)))
    (ha : Wire.authentic o (.envelope P))
    (hgP : P.root ≠ sp1.genesisRoot) (hsh : o ∈ L.seen → ∃ τ, (P, τ) ∈ L.node.ac.envelopes) :
    ∃ τ, (P, τ) ∈ (Family.process L o ds).node.ac.envelopes :=
  let H := h.processSH ho hoS hds hs0 hm ha hgP hsh
  H.1 (H.2 _ hm)

/-- Admitting an authentic envelope object alone (then the builder step and a retry) holds its
envelope, given that it is held if the object was seen before. -/
theorem Inv.stepHeld {L : Loc} (h : Inv it ph T R L) {o : Wire.Object pub1.n}
    (ho : ObjGood it ph o) (hoS : o ∈ R.objs) {ds : List (Wire.Item pub1.n × Nat)}
    (hds : ∀ i d, (i, d) ∈ ds → d = hash1 i) (hs0 : ph = false → sp1.slot T = 0 ∨ T = 4)
    {P : Envelope pub1.n} (hm : o.msg = .data (.ac (.envelope P)))
    (ha : Wire.authentic o (.envelope P))
    (hgP : P.root ≠ sp1.genesisRoot) (hsh : o ∈ L.seen → ∃ τ, (P, τ) ∈ L.node.ac.envelopes) :
    ∃ τ, (P, τ) ∈ (Family.retry (Family.release (Family.ingest L o ds)).pending.length
      (Family.release (Family.ingest L o ds))).node.ac.envelopes := by
  refine h.heldStep ho hoS hds hs0 hm ha hgP hsh false ?_
  change o ∈ (Family.retry (Family.release (Family.ingest L o ds)).pending.length
    (Family.release (Family.ingest L o ds))).seen
  have hv := (h.ingest ho hoS hds hs0).release
  rw [hv.pending]
  simp only [List.length_nil, Family.retry, release_seen]
  exact mem_seen_ingest hm (by rintro ⟨_, h | ⟨_, h⟩⟩ <;> simp [hm] at h)
    (Family.not_futureSlot_of_msg _ (by simp [hm]) (by simp [hm])
    (by simp [hm])) ds

theorem retry_transition (U : Loc) (o) (r) (n : Nat) (hp : U.pending = []) :
    Family.retry n (Family.publish U o r) = Family.publish U o r := by
  cases n with
  | zero => rfl
  | succ k =>
    unfold Family.retry
    rw [show (Family.publish U o r).pending = U.pending from rfl, hp]
    rfl

/-- Recording an own object: the seen log is that of its admission step. -/
theorem recordOwn_seen (L : Loc) (o : Wire.Object pub1.n) (ds : List (Wire.Item pub1.n × Nat))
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

theorem Inv.recordOwnSH {L : Loc} (h : Inv it ph T R L) {x : Wire.Object pub1.n}
    (hx : ObjGood it ph x) (hxS : ∀ y ∈ x.parts, y ∈ R.objs) {ds : List (Wire.Item pub1.n × Nat)}
    (hds : ∀ i d, (i, d) ∈ ds → d = hash1 i) (hs0 : ph = false → sp1.slot T = 0 ∨ T = 4)
    {o : Wire.Object pub1.n} {P : Envelope pub1.n} (hm : o.msg = .data (.ac (.envelope P)))
    (ha : Wire.authentic o (.envelope P))
    (hgP : P.root ≠ sp1.genesisRoot) (hsh : o ∈ L.seen → ∃ τ, (P, τ) ∈ L.node.ac.envelopes) :
    o ∈ (Family.recordOwn L x ds).seen →
      ∃ τ, (P, τ) ∈ (Family.recordOwn L x ds).node.ac.envelopes := by
  let U := Family.noteProposals L [x] ds
  have hN := h.noteProposals [x] ds
  have hU := ((hN.ingest hx (hxS x (Obj.Contains.refl x)) hds hs0).release).retry L.atTick
  rw [recordOwn_seen L x ds hU.pending]
  intro hmem
  obtain ⟨τ, hτ⟩ := hN.heldStep hx (hxS x (Obj.Contains.refl x)) hds hs0 hm ha hgP hsh L.atTick hmem
  have hE : Inv it ph T {R with envReq := (P, τ) :: R.envReq}
      (Family.retry (if L.atTick then 0 else (Family.release (Family.ingest U x ds)).pending.length)
        (Family.release (Family.ingest U x ds))) :=
    { hU with
      reqE := fun e' he' => by
        rcases List.mem_cons.1 he' with rfl | he'
        · exact hτ
        · exact hU.reqE e' he' }
  exact ⟨τ, (hE.recordOwnOf hx hs0).reqE _ List.mem_cons_self⟩

end Held

/-- Recording its own envelope, the node samples `B1`'s payload by time `4`. -/
theorem recordOwn_env {R : Req} {L : Loc} (h : Inv it1 true 4 R L)
    (hR : (B1, (4 : Time)) ∈ R.blocks)
    {P : Envelope pub1.n}
    (hP : P.slot = 1 ∧ P.root = B1.root ∧ P.payload = B1.input ∧ P.signer = k0)
    {cs : List (Wire.Object pub1.n)} (ho : ObjGood it1 true (oEnv P cs))
    (hoS : ∀ x ∈ (oEnv P cs).parts, x ∈ R.objs)
    (hsh : oEnv P cs ∈ L.seen → ∃ τ, (P, τ) ∈ L.node.ac.envelopes) :
    ∃ u ≤ (4 : Time), Inv it1 true 4
      {R with obs := (obs1, u) :: R.obs, envReq := (P4, 4) :: R.envReq}
      (Family.recordOwn L (oEnv P cs) (digests (P := P1) hash1 (oEnv P cs))) := by
  classical
  have hU := ((h.ingest ho (hoS _ (Obj.Contains.refl _)) (digests_ok (oEnv P cs))
    (fun h => by cases h)).release).retry
  have hit := h.item rfl
  have hauth : Wire.authentic (oEnv P cs) (.envelope P) := by
    change (oEnv P cs).auth = _
    rw [hP.2.2.2]; rfl
  obtain ⟨τ, hτ⟩ := h.stepHeld ho (hoS _ (Obj.Contains.refl _)) (digests_ok (oEnv P cs))
    (fun h => by cases h)
    rfl hauth (hP.2.1 ▸ blk_root_ne _) hsh
  have h1 := (hU.envLe _ hτ).trans (le_of_eq hU.now)
  have h2 := (hU.env _ hτ).2.2
  obtain rfl : τ = 4 := le_antisymm h1 h2
  have hP4 : P = P4 := by
    obtain ⟨s, sl, r, d⟩ := P
    obtain ⟨e1, e2, e3, e4⟩ := hP
    change sl = 1 at e1; change r = B1.root at e2; change d = B1.input at e3
    subst e1 e2 e3 e4
    rfl
  have hτ' : (P4, (4 : Time)) ∈ (Family.retry (Family.release (Family.ingest L (oEnv P cs)
      (digests (P := P1) hash1 (oEnv P cs)))).pending.length (Family.release
        (Family.ingest L (oEnv P cs)
          (digests (P := P1) hash1 (oEnv P cs))))).node.ac.envelopes := by
    revert hτ
    generalize (Family.retry _ _).node.ac.envelopes = E
    intro hτ; rw [hP4] at hτ; exact hτ
  replace hU := hU.addEnv hτ'
  unfold Family.recordOwn
  dsimp only
  rw [show Obj.msg (oEnv P cs) = .data (.ac (.envelope P)) from rfl]
  dsimp only
  rw [show Family.noteProposals L [oEnv P cs] (digests (P := P1) hash1 (oEnv P cs)) = L
    from by cases L; rfl]
  have hp := (h.ingest ho (hoS _ (Obj.Contains.refl _)) (digests_ok (oEnv P cs))
    (fun h => by cases h)).release.pending
  have fuel : (if L.atTick then 0 else (Family.release (Family.ingest L (oEnv P cs)
      (digests (P := P1) hash1 (oEnv P cs)))).pending.length) =
      (Family.release (Family.ingest L (oEnv P cs)
        (digests (P := P1) hash1 (oEnv P cs)))).pending.length := by
    rw [hp, List.length_nil, ite_self]
  rw [fuel]
  let V := Family.release (Family.ingest L (oEnv P cs) (digests (P := P1) hash1 (oEnv P cs)))
  change Inv it1 true 4 _ (Family.retry V.pending.length V) at hU
  generalize Family.retry V.pending.length V = U at hU ⊢
  have hcond : P.signer = L.key ∧ Wire.authentic (oEnv P cs) (.envelope P) ∧
      ∃ B u, (B, u) ∈ U.node.ac.blocks ∧ P.Binds B id := by
    refine ⟨hP.2.2.2.trans h.key.symm, hauth, B1, 4, hU.reqB _ hR, ?_⟩
    · refine ⟨hP.2.2.2.trans (by change k0 = it1.header.bid.builder; rw [hit.bid]),
        hP.1.trans hit.slot.symm, hP.2.1, ?_⟩
      change P.payload = it1.header.bid.digest
      rw [hit.bid, hP.2.2.1]; rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
  have hA := hU.acCall (c := .message (.observation ⟨P.slot, P.root, P.payload⟩))
    (fun m hm => by cases hm; trivial) (fun hp => by cases hp) (fun B hB => by cases hB)
    (fun hp => by cases hp) (fun h => by cases h)
    (fun o ho => by
      cases ho; refine ⟨?_, le_of_eq hU.now.symm⟩
      change (⟨P.slot,P.root,P.payload⟩ : PayloadId) = ⟨B1.slot,B1.root,it1.header.bid.digest⟩
      rw [hP.1, hP.2.1, hP.2.2.1, hit.bid]
      exact congrArg (fun s => (⟨s,B1.root,B1.input⟩ : PayloadId)) hit.slot.symm)
    (fun P hP => by cases hP) (fun b hb => by cases hb)
  obtain ⟨u, hu, hu'⟩ := obs_step (sp := Family.params U) U.key U.node.ac (Node.frame U.node) U.time
    ⟨P.slot, P.root, P.payload⟩
  have hob : (⟨P.slot, P.root, P.payload⟩ : SampleObs) = obs1 := by
    rw [hP.1, hP.2.1, hP.2.2.1]; rfl
  refine ⟨u, ?_, ?_⟩
  · rcases hu' with hu' | rfl
    · exact (hU.obsT _ hu').trans (le_of_eq hU.now)
    · exact le_of_eq hU.now
  · rw [← hob]
    exact ((hA.addObs hu).publish (origin := none) (fun x hx => by cases hx)).retry L.atTick

end Consensus.EpbsGoldilocks.MultiNode.LongRun
