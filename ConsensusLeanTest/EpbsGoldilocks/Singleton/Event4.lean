module
public import ConsensusLeanTest.EpbsGoldilocks.Singleton.Trace

@[expose] public section

/-! # The silent singleton run: the tick of time `4`

At its tick of time `4` the node proposes `it1` (`o4`), admits its beacon `blk it1` at time `4`
(`ingest_o4`), queues the envelope binding it (`release_env`), releases that envelope at its
receive duty and records its own sample (`recordOwn_env`). These facts enter the invariant as
requirements, so they hold at every later cut (`inv_event4`, `inv_event5`). -/

namespace Consensus.EpbsGoldilocks.Singleton

open Goldilocks Kit Model

/-- The admitted beacon. -/
noncomputable abbrev B1 : Blk := blk it1

/-- The envelope binding `B1`. -/
noncomputable def P4 : Envelope pub1.n := ⟨k0, 1, B1.root, B1.input⟩

/-- The own sample of `B1`'s payload. -/
noncomputable def obs1 : SampleObs := ⟨1, B1.root, B1.input⟩

theorem released_ite {c : Prop} [Decidable c] (U : Loc) (x : List (Nat × PaymentEvidence pub1.n))
    (y : List (Bid pub1.n × Nat)) :
    (if c then {U with certificates := x, reservations := y} else U).released = U.released := by
  split <;> rfl

theorem released_ingest (L : Loc) (o : Wire.Object pub1.n) (ds : List (Wire.Item pub1.n × Nat)) :
    (Family.ingest L o ds).released = L.released := by
  classical
  unfold Family.ingest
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
      · exact (released_ite _ _ _).trans rfl
      · rfl
    · rfl

theorem mem_blocks_ite {c : Prop} [Decidable c] {U : Loc} {x : List (Nat × PaymentEvidence pub1.n)}
    {y : List (Bid pub1.n × Nat)} {e : Blk × Time} (h : e ∈ U.node.ac.blocks) :
    e ∈ (if c then {U with certificates := x, reservations := y} else U).node.ac.blocks := by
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
    (k : Fin pub1.n) (cs : List (Wire.Object pub1.n)) (hn : o4 k cs ∉ L.seen) :
    (B1, (4 : Time)) ∈
      (Family.ingest L (o4 k cs) (digests (P := P1) hash1 (o4 k cs))).node.ac.blocks := by
  classical
  obtain rfl := fin1_eq k
  have hfg := h.fg0 rfl
  have hpar : Wire.parentRoot ep1.genesisRoot it1.parent = 0 := by
    rw [hit.parent]; rfl
  unfold Family.ingest
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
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
      (Model.Msg.data (.ac (.envelope P)), cs) ∈ (Family.release L).outbox ∧
      P.slot = 1 ∧ P.root = B1.root ∧ P.payload = B1.input := by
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
    exact ⟨⟨beq_iff_eq.2 ((fin1_eq _).trans (fin1_eq _).symm), (h.item rfl).slot⟩, rfl⟩
  split
  · rename_i hc
    exfalso
    revert hc
    rw [hrel]
    simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte]
    intro hnone
    have := List.find?_eq_none.1 hnone B1 hmem
    simp [fin1_eq B1.proposer, fin1_eq L.key] at this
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
    refine ⟨_, _, List.mem_append_right _ (List.mem_singleton_self _), hs, rfl, ?_⟩
    dsimp only
    split
    · rfl
    · rename_i hne; exact absurd ((fin1_eq _).trans (fin1_eq _).symm) hne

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

/-- Recording its own envelope, the node samples `B1`'s payload by time `4`. -/
theorem recordOwn_env {R : Req} {L : Loc} (h : Inv it1 true 4 R L)
    (hR : (B1, (4 : Time)) ∈ R.blocks)
    {P : Envelope pub1.n} (hP : P.slot = 1 ∧ P.root = B1.root ∧ P.payload = B1.input)
    {cs : List (Wire.Object pub1.n)} (ho : ObjGood it1 true (oEnv P cs))
    (hoS : ∀ x ∈ (oEnv P cs).parts, x ∈ R.objs) :
    ∃ u ≤ (4 : Time), Inv it1 true 4 {R with obs := (obs1, u) :: R.obs}
      (Family.recordOwn L (oEnv P cs) (digests (P := P1) hash1 (oEnv P cs))) := by
  classical
  have hU := h.process ho hoS (digests_ok (oEnv P cs)) (fun h => by cases h)
  have hit := h.item rfl
  unfold Family.recordOwn
  dsimp only
  rw [show Obj.msg (oEnv P cs) = .data (.ac (.envelope P)) from rfl]
  dsimp only
  generalize Family.process L (oEnv P cs) (digests (P := P1) hash1 (oEnv P cs)) = U at hU
  have hcond : P.signer = L.key ∧ Wire.authentic (oEnv P cs) (.envelope P) ∧
      ∃ B u, (B, u) ∈ U.node.ac.blocks ∧ P.Binds B id := by
    refine ⟨(fin1_eq _).trans (fin1_eq _).symm, ?_, B1, 4, hU.reqB _ hR, ?_⟩
    · change (oEnv P cs).auth = _
      rw [fin1_eq P.signer]; rfl
    · refine ⟨(fin1_eq _).trans (fin1_eq _).symm, hP.1.trans hit.slot.symm, hP.2.1, ?_⟩
      change P.payload = it1.header.bid.digest
      rw [hit.bid, hP.2.2]; rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
  have hA := hU.acCall (c := .message (.observation ⟨P.slot, P.root, P.payload⟩))
    (fun m hm => by cases hm; trivial) (fun hp => by cases hp) (fun B hB => by cases hB)
    (fun hp => by cases hp) (fun h => by cases h)
  obtain ⟨u, hu, hu'⟩ := obs_step (sp := Family.params U) U.key U.node.ac (Node.frame U.node) U.time
    ⟨P.slot, P.root, P.payload⟩
  have hob : (⟨P.slot, P.root, P.payload⟩ : SampleObs) = obs1 := by
    rw [hP.1, hP.2.1, hP.2.2]; rfl
  refine ⟨u, ?_, ?_⟩
  · rcases hu' with hu' | rfl
    · exact (hU.obsT _ hu').trans (le_of_eq hU.now)
    · exact le_of_eq hU.now
  · rw [← hob]
    exact hA.addObs hu

end Consensus.EpbsGoldilocks.Singleton
