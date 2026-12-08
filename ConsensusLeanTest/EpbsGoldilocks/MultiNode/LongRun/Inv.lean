module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.LongRun.Frames
public import ConsensusLeanTest.EpbsGoldilocks.RunKit.Offers
public import ConsensusLean.Lemmas.Model.Objects

@[expose] public section

/-! # The long two-validator run: the node invariant

`Inv it ph L`: the node `L` in phase `ph` (`false` before its slot-1 proposal, `true` after),
for the proposed item `it` with beacon `blk it`. Its AC state is `Clean` with the frame predicate
`FOK` (frames hold genesis and, from time `4`, `blk it`, which binds genesis EMPTY); its FG store is
the initial one or holds exactly genesis and `blk it`; its AC blocks are genesis at `0` and
`blk it` from `4`; no lock exists before the proposal; nothing is pending; and every object it
has seen, relays or queues is `ObjGood`: clean AC messages, envelopes only binding `blk it` after
the proposal, FG attestations only after it, and no item but `it`. Every handler and duty keeps
`Inv` (`Inv.ingest`, `Inv.release`, `Inv.process`, `Inv.recordOwn`, `Inv.act_*`). -/

namespace Consensus.EpbsGoldilocks.MultiNode.LongRun

open Goldilocks Kit

noncomputable abbrev Loc := Family.Local ep1 pub1

/-- The node's key. -/
def k0 : Fin pub1.n := ⟨0, by decide⟩

/-- The beacon of a proposed item, as the node admits it. -/
noncomputable def blk (it : Wire.Item pub1.n) : Blk :=
  it.beacon ep1.genesisRoot (hash1 it) k0

theorem blk_root_ne (it : Wire.Item pub1.n) : (blk it).root ≠ 0 := by
  simp [blk, Wire.Item.beacon, Wire.taggedRoot, ep1]

theorem eraseBlock_blk (it : Wire.Item pub1.n) : eraseBlock (blk it) = blk it := rfl

/-- The frame predicate of the run: genesis, and `B` from time `4`, binding genesis EMPTY. -/
def FOK (B : Blk) (Φ : Frame sp1.n) (t : Time) : Prop :=
  (∀ C ∈ Φ.tree, C.root = 0 → C = G1) ∧
    (∀ C ∈ Φ.tree, C.parent = some 0 → C.acPayload.parentPayload = none) ∧
    ∀ C ∈ Φ.tree, C.root ≠ 0 → C = B ∧ 4 ≤ t

theorem frame_st0 {C : Blk} (h : C ∈ (eraseFrame st0.toFrame).tree) : C = G1 := by
  obtain ⟨D, ⟨hD, -⟩, rfl⟩ := h
  rw [mem_tree_st0.1 hD]; rfl

theorem G1_mem_st0 : G1 ∈ (eraseFrame st0.toFrame).tree :=
  ⟨G1, ⟨mem_tree_st0.2 rfl, anc_refl⟩, rfl⟩

theorem fok_st0 (B : Blk) (t : Time) : FOK B (eraseFrame st0.toFrame) t := by
  refine ⟨fun C hC _ => frame_st0 hC, fun C hC hp => ?_, fun C hC hr => ?_⟩
  · rw [frame_st0 hC] at hp; cases hp
  · rw [frame_st0 hC] at hr; exact absurd rfl hr

section Block

variable {it : Wire.Item pub1.n}

theorem frame_store1 {st : Store sp1.toParams (Header sp1.n)} (hs : Store1 (blk it) st) {C : Blk}
    (h : C ∈ (eraseFrame st.toFrame).tree) : C = G1 ∨ C = blk it := by
  obtain ⟨D, ⟨hD, -⟩, rfl⟩ := h
  have : st.blocks D.root = some D := hD
  rw [hs.1] at this
  rcases blocks1_eq this with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem G1_mem_store1 {st : Store sp1.toParams (Header sp1.n)} (hs : Store1 (blk it) st) :
    G1 ∈ (eraseFrame st.toFrame).tree := by
  refine ⟨G1, ⟨?_, ?_⟩, rfl⟩
  · change st.blocks 0 = some G1; rw [hs.1]; exact blocks1_G1 (blk_root_ne it)
  · change Goldilocks.Anc st.tree st.F G1; rw [hs.2]; exact anc_refl

theorem fok_store1 (hpp : it.header.parentPayload = none) {st : Store sp1.toParams (Header sp1.n)}
    (hs : Store1 (blk it) st) {t : Time} (ht : 4 ≤ t) : FOK (blk it) (eraseFrame st.toFrame) t := by
  refine ⟨fun C hC h0 => ?_, fun C hC _ => ?_, fun C hC hr => ?_⟩
  · rcases frame_store1 hs hC with rfl | rfl
    · rfl
    · exact absurd h0 (blk_root_ne it)
  · rcases frame_store1 hs hC with rfl | rfl
    · rfl
    · exact hpp
  · rcases frame_store1 hs hC with rfl | rfl
    · exact absurd rfl hr
    · exact ⟨rfl, ht⟩

end Block


/-! ## Good objects -/

section Good

variable (it : Wire.Item pub1.n)

/-- A message the node may see in phase `ph`. -/
def MsgGood (ph : Bool) : Model.Msg (Wire.Item pub1.n) (Wire.Body pub1.n) → Prop
  | .data (.ac m) => GoodMsg 0 m ∧ (∀ P, m = .envelope P → ph = true ∧ P.root = (blk it).root) ∧
      (∀ o, m ≠ .observation o) ∧ (ph = false → ∀ v, m = .head v → v.slot = 0) ∧
      (∀ P, m = .envelope P → P.Binds (blk it) id) ∧ ∀ b, m = .bid b → b.builder = k0
  | .data (.fg _) => ph = true
  | .data .forwarded | .data (.forward _) | .data (.messageForward _ _) => True
  | .item i => ph = true ∧ i = it

/-- Every part is a good message, and an item only as signed by `k0` for slot `1`. -/
def ObjGood (ph : Bool) (o : Wire.Object pub1.n) : Prop :=
  ∀ x ∈ o.parts, MsgGood it ph x.msg ∧ ∀ i, x.msg = .item i → x.auth = .signed k0 (.proposer 1)

/-- What the run's proposed item satisfies (`itemOf_ok` proves it for the actual item). -/
structure ItemOK (it : Wire.Item pub1.n) : Prop where
  parent : it.parent = none
  slot : it.slot = 1
  atts : it.atts = []
  pp : it.header.parentPayload = none
  heads : ∀ v ∈ it.header.heads.held, GoodHead 0 v
  bid : it.header.bid = ⟨1, k0, it.input, 0⟩

/-- What a node state must still contain (blocks, observations and envelopes recorded so far),
and the objects its seen log, relay and queue may reference (at the engine: the closure of its
log). -/
structure Req where
  blocks : List (Blk × Time) := []
  obs : List (SampleObs × Time) := []
  envReq : List (Envelope pub1.n × Time) := []
  objs : Set (Wire.Object pub1.n) := Set.univ

/-- The node invariant. -/
structure Inv (ph : Bool) (T : Time) (R : Req) (L : Loc) : Prop where
  key : L.key = k0
  offk : L.node.ac.proposerKey = k0 ∧ ∀ b ∈ L.node.ac.offers, b.builder = k0
  now : L.time = T
  item : ph = true → ItemOK it
  clean : Clean 0 (FOK (blk it)) L.node.ac
  fg0 : ph = false → L.node.fg = st0
  fg1 : ph = true → Store0 L.node.fg ∨ Store1 (blk it) L.node.fg
  blocks : ∀ e ∈ L.node.ac.blocks, e = (G1, 0) ∨ (ph = true ∧ e.1 = blk it ∧ 4 ≤ e.2)
  locks : ph = false → L.node.ac.locks = []
  votes0 : ph = false → ∀ e ∈ L.node.ac.heads, e.1.slot = 0
  time : ph = true → 4 ≤ L.time ∧ L.time ≤ 14
  pending : L.pending = []
  inbox : L.inbox = []
  seen : ∀ o ∈ L.seen, ObjGood it ph o
  relay : ∀ o ∈ L.relay, ObjGood it ph o
  outbox : ∀ c ∈ L.outbox, MsgGood it ph c.1 ∧ ∀ o ∈ c.2, ObjGood it ph o
  rt : L.node.ac.restartTime = ⊥
  obsT : ∀ e ∈ L.node.ac.observations, e.2 ≤ L.time
  obs : ∀ e ∈ L.node.ac.observations, e.1 = payloadId (blk it) ∧ 4 ≤ e.2
  env : ∀ e ∈ L.node.ac.envelopes, ph = true ∧ e.1.Binds (blk it) id ∧ 4 ≤ e.2
  envLe : ∀ e ∈ L.node.ac.envelopes, e.2 ≤ L.time
  stamped : ∀ e ∈ L.node.ac.envelopes,
    ∃ u, ((⟨e.1.slot, e.1.root, e.1.payload⟩ : SampleObs), u) ∈ L.node.ac.observations
  released0 : ph = false → L.released = []
  reqFix : ∀ e ∈ R.blocks, eraseBlock e.1 = e.1
  reqB : ∀ e ∈ R.blocks, e ∈ L.node.ac.blocks
  reqO : ∀ e ∈ R.obs, e ∈ L.node.ac.observations
  reqE : ∀ e ∈ R.envReq, e ∈ L.node.ac.envelopes
  syncS : ∀ o ∈ L.seen, o ∈ R.objs
  syncR : ∀ o ∈ L.relay, o ∈ R.objs
  syncO : ∀ c ∈ L.outbox, ∀ o ∈ c.2, o ∈ R.objs
  wrappers : ∀ w ∈ L.wrappers, ObjGood it ph w.2
  forwards : ∀ f ∈ L.forwards, ∀ x ∈ f.2.2, ObjGood it ph x

end Good

end Consensus.EpbsGoldilocks.MultiNode.LongRun
