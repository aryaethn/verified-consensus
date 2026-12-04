module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Inv

@[expose] public section

/-! # The two-node run: the handlers keep the invariant -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks Kit Model

variable {b : Bid pub2.n} {it : Wire.Item pub2.n} {k : Fin pub2.n} {T : Time} {R : Req}

theorem MsgGood.mono {ph : Bool} {m : Model.Msg (Wire.Item pub2.n) (Wire.Body pub2.n)}
    (h : MsgGood b it false m) : MsgGood b it ph m := by
  match m, h with
  | .data (.ac _), ⟨h1, h2, h3, h4, h5⟩ =>
    exact ⟨h1, (fun P hP => by cases (h2 P hP).1), (fun _ => h3 rfl), h4,
      fun p hp => by cases (h5 p hp).1⟩
  | .data (.fg _), h => cases h
  | .data .forwarded, _ | .data (.forward _), _ | .data (.messageForward _ _), _ => trivial
  | .item _, h => cases h.1

theorem ObjGood.mono {ph : Bool} {o : Wire.Object pub2.n} (h : ObjGood b it false o) :
    ObjGood b it ph o := fun x hx => ⟨(h x hx).1.mono, (h x hx).2⟩

theorem ObjGood.part {ph : Bool} {o x : Wire.Object pub2.n} (h : ObjGood b it ph o)
    (hx : x ∈ o.parts) : ObjGood b it ph x := fun y hy => h y (Obj.Contains.trans hx hy)

theorem ObjGood.self {ph : Bool} {o : Wire.Object pub2.n} (h : ObjGood b it ph o) :
    MsgGood b it ph o.msg := (h o (Obj.Contains.refl o)).1

theorem ObjGood.auth {ph : Bool} {o : Wire.Object pub2.n} (h : ObjGood b it ph o) :
    ∀ i, o.msg = .item i → o.auth = .signed k0 (.proposer 1) := (h o (Obj.Contains.refl o)).2

/-- The phase changes at the block, at time `4` or `5`. -/
theorem Inv.lift {L : Loc} (h : Inv b it k false T R L) (ht : 4 ≤ L.time ∧ L.time ≤ 5)
    (hit : ItemOK b it) : Inv b it k true T R L where
  key := h.key
  now := h.now
  item _ := hit
  clean := h.clean
  fg0 := by simp
  fg1 _ := Or.inl (h.fg0 rfl ▸ store0_st0)
  blocks e he := by
    rcases h.blocks e he with h' | ⟨h', -⟩
    · exact Or.inl h'
    · cases h'
  locks := by simp
  votes0 := by simp
  time _ := ht
  pending := h.pending
  inbox := h.inbox
  seen o ho := (h.seen o ho).mono
  relay o ho := (h.relay o ho).mono
  outbox c hc := ⟨(h.outbox c hc).1.mono, fun o ho => ((h.outbox c hc).2 o ho).mono⟩
  rt := h.rt
  obsT := h.obsT
  obs e he := absurd (h.obs e he).1 (by decide)
  env e he := absurd (h.env e he).1 (by decide)
  envSnap := h.envSnap
  envT := h.envT
  envLe := h.envLe
  released0 := by simp
  res0 := by simp
  pk := h.pk
  offers := h.offers
  offered := h.offered
  reqFix := h.reqFix
  reqB := h.reqB
  reqO := h.reqO
  reqE := h.reqE
  reqOffers := h.reqOffers
  reqOffered := h.reqOffered
  reqSeen := h.reqSeen
  syncS := h.syncS
  syncR := h.syncR
  syncO := h.syncO
  wrappers w hw := (h.wrappers w hw).mono
  forwards f hf x hx := (h.forwards f hf x hx).mono

/-- The node's frame, erased, is a run frame holding genesis. -/
theorem Inv.frame {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) :
    FOK (blk it) (eraseFrame (Node.frame L.node)) L.time ∧
      Gen ∈ (eraseFrame (Node.frame L.node)).tree := by
  cases ph
  · rw [Node.frame, h.fg0 rfl]; exact ⟨fok_st0 _ _, Gen_mem_st0⟩
  · rcases h.fg1 rfl with hf | hf
    · obtain ⟨as, hf⟩ := hf
      rw [Node.frame, hf]; exact ⟨fok_st0 _ _, Gen_mem_st0⟩
    · exact ⟨fok_store1 (h.item rfl).pp hf (h.time rfl).1, Gen_mem_store1 hf⟩

/-- A node transition keeps the invariant when its new node state does and it emits only
clean AC votes. -/
theorem Inv.transition {ph : Bool} {L : Loc} (h : Inv b it k ph T R L)
    {st : NodeState (epbsAC (Family.params L))} {cuts : List (Cut (epbsAC (Family.params L)))}
    (hclean : Clean 0 (FOK (blk it)) st.ac) (hfg0 : ph = false → st.fg = st0)
    (hfg1 : ph = true → Store0 st.fg ∨ Store1 (blk it) st.fg)
    (hblocks : ∀ e ∈ st.ac.blocks, e = (Gen, 0) ∨ (ph = true ∧ e.1 = blk it ∧ 4 ≤ e.2))
    (hlocks : ph = false → st.ac.locks = [])
    (hvotes : ph = false → ∀ e ∈ st.ac.heads, e.1.slot = 0)
    (hemit : ∀ l, Cut.ac l ∈ cuts → ∀ e ∈ l.emits, GoodEmit 0 e.msg)
    (hslot : ph = false → ∀ l, Cut.ac l ∈ cuts → ∀ e ∈ l.emits, ∀ v, e.msg = .head v →
      v.slot = 0)
    (hk : ObsKeep L.time L.node.ac st.ac) (ho : OfferKeep (· = b) L.node.ac st.ac)
    (hob : ObsFrom (fun p => ph = true ∧ p = payloadId (blk it)) L.node.ac st.ac)
    (hen : EnvFrom (fun P => ph = true ∧ P.Binds (blk it) id) L.time L.node.ac st.ac)
    (hek : EnvKeep L.node.ac st.ac) (hreqB : ∀ e ∈ R.blocks, e ∈ st.ac.blocks) :
    Inv b it k ph T R (Family.transition L (st, cuts)) where
  key := h.key
  now := h.now
  item := h.item
  clean := hclean
  fg0 := hfg0
  fg1 := hfg1
  blocks := hblocks
  locks := hlocks
  votes0 := hvotes
  time := h.time
  pending := h.pending
  inbox := h.inbox
  seen := h.seen
  relay := h.relay
  outbox c hc := by
    simp only [Family.transition, List.mem_append, List.mem_flatMap] at hc
    rcases hc with hc | ⟨k, hk, hc⟩
    · exact h.outbox c hc
    · cases k with
      | fg _ => cases hc
      | ac l =>
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
        have hg := hemit l hk e he
        refine ⟨⟨hg.msg, fun P hP => ?_, (fun hp v hv => hslot hp l hk e he v hv),
          (fun x hx => ?_), fun p hp => ?_⟩, fun o ho => h.seen o (List.mem_filter.1 ho).1⟩
        · rw [hP] at hg; exact hg.elim
        · rw [hx] at hg; exact hg.elim
        · rw [hp] at hg; exact hg.elim
  rt := hk.1.trans h.rt
  obsT e he := (hk.2.2 e he).elim (h.obsT e) le_of_eq
  obs e he := by
    rcases hob e he with h' | hx
    · exact h.obs e h'
    · rcases hk.2.2 e he with h' | ht
      · exact h.obs e h'
      · exact ⟨hx.1, hx.2, ht ▸ (h.time hx.1).1⟩
  env e he := by
    rcases hen e he with h' | ⟨hx, ht⟩
    · exact h.env e h'
    · exact ⟨hx.1, hx.2, ht ▸ (h.time hx.1).1⟩
  envSnap e he hlt := by
    rcases hen e he with h' | ⟨-, ht⟩
    · exact h.envSnap e h' hlt
    · exact absurd hlt (not_lt.2 (ht ▸ h.envT))
  envT := h.envT
  envLe e he := (hen e he).elim (h.envLe e) fun hx => le_of_eq hx.2
  released0 := h.released0
  res0 := h.res0
  pk := ho.1.trans h.pk
  offers x hx := (ho.2.2 x hx).elim (h.offers x) id
  offered := h.offered
  reqFix := h.reqFix
  reqB := hreqB
  reqO e he := hk.2.1 e (h.reqO e he)
  reqE e he := hek e (h.reqE e he)
  reqOffers x hx := ho.2.1 x (h.reqOffers x hx)
  reqOffered := h.reqOffered
  reqSeen := h.reqSeen
  syncS := h.syncS
  syncR := h.syncR
  syncO c hc o ho := by
    simp only [Family.transition, List.mem_append, List.mem_flatMap] at hc
    rcases hc with hc | ⟨k, -, hc⟩
    · exact h.syncO c hc o ho
    · cases k with
      | fg _ => cases hc
      | ac l =>
        obtain ⟨e, -, rfl⟩ := List.mem_map.1 hc
        exact h.syncS o (List.mem_filter.1 ho).1
  wrappers := h.wrappers
  forwards := h.forwards

/-- A good wrapper over good objects is good. -/
theorem objGood_wrap {ph : Bool} {a : Auth pub2.n Role} {b' : Wire.Body pub2.n}
    (hb : MsgGood b it ph (.data b')) {cs : List (Wire.Object pub2.n)}
    (hcs : ∀ o ∈ cs, ObjGood b it ph o) : ObjGood b it ph (Obj.mk a (.data b') cs) := by
  intro x hx
  rw [Obj.parts_eq] at hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨hb, fun i h => by cases h⟩
  · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    exact hcs c hc x hx

/-- Queueing the signed forwarding wrappers of a transition keeps the invariant when the
processed object is good. -/
theorem Inv.publish {ph : Bool} {L : Loc} {origin : Option (Wire.Object pub2.n)}
    {r : NodeState (epbsAC (Family.params L)) × List (Cut (epbsAC (Family.params L)))}
    (h : Inv b it k ph T R (Family.transition L r))
    (ho : ∀ x, origin = some x → ObjGood b it ph x) :
    Inv b it k ph T R (Family.publish L origin r) :=
  have hc := Family.publish_closed L origin r (ObjGood b it ph)
    (fun t _ hp => objGood_wrap (b' := .forward t) trivial hp) h.wrappers h.forwards ho (by
      intro l hl e he
      have hm : ((Model.Msg.data (.ac e.msg) : Model.Msg (Wire.Item pub2.n) (Wire.Body pub2.n)),
          L.seen.filter fun o => o.auth ≠ .none) ∈ (Family.transition L r).outbox :=
        List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hl, List.mem_map.2 ⟨e, he, rfl⟩⟩)
      intro x hx
      rw [Obj.parts_eq] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨(h.outbox _ hm).1, fun i h => by cases h⟩
      · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
        exact (h.outbox _ hm).2 c hc x hx)
  { h with wrappers := hc.1, forwards := hc.2 }

theorem Inv.reqB_erase {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) :
    ∀ e ∈ R.blocks, e ∈ (eraseState L.node.ac).blocks := by
  intro e he
  have := List.mem_map_of_mem (f := Prod.map eraseBlock id) (h.reqB e he)
  rwa [show Prod.map eraseBlock id e = e from Prod.ext (h.reqFix e he) rfl] at this

/-- Required blocks persist through an AC call of the node. -/
theorem Inv.reqB_step {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {Φ : Frame sp2.n} {t : Time}
    {c : (epbsAC (Family.params L)).Call} :
    ∀ e ∈ R.blocks, e ∈ ((epbsAC (Family.params L)).step L.key L.node.ac Φ t c).1.blocks := by
  intro e he
  exact blocks_step_mono _ _ _ _ _ _ (h.reqB_erase e he)

/-- The AC blocks after one call of the node, under the invariant. -/
theorem Inv.blocks_step {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {Φ : Frame sp2.n}
    {t : Time} {c : (epbsAC (Family.params L)).Call}
    (hb : ∀ B, c = .block B → ph = true ∧ eraseBlock B = blk it ∧ 4 ≤ t) :
    ∀ e ∈ ((epbsAC (Family.params L)).step L.key L.node.ac Φ t c).1.blocks,
      e = (Gen, 0) ∨ (ph = true ∧ e.1 = blk it ∧ 4 ≤ e.2) := by
  intro e he
  rcases Kit.blocks_step _ _ _ _ _ e he with he | ⟨B, rfl, rfl⟩
  · obtain ⟨⟨X, τ⟩, hX, rfl⟩ := List.mem_map.1 he
    rcases h.blocks _ hX with h' | ⟨h1, h2, h3⟩
    · cases h'; exact Or.inl rfl
    · refine Or.inr ⟨h1, ?_, h3⟩
      change eraseBlock X = blk it
      rw [show X = blk it from h2]; rfl
  · obtain ⟨h1, h2, h3⟩ := hb B rfl
    exact Or.inr ⟨h1, h2, h3⟩

/-- At time `4`, before the block, the AC tick and message calls change neither locks nor
the pool (except by the delivered vote) and emit nothing: the walk's head is genesis. -/
theorem step_at4 {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) (hp : ph = false)
    (h4 : L.time = 4) {c : (epbsAC (Family.params L)).Call} (hc : c = .tick ∨ ∃ m, c = .message m)
    (hm : ∀ m v, c = .message m → m = .head v → v.slot = 0) :
    ((epbsAC (Family.params L)).step L.key L.node.ac (Node.frame L.node) L.time c).2 = [] ∧
    ((epbsAC (Family.params L)).step L.key L.node.ac (Node.frame L.node) L.time c).1.locks = [] ∧
    ∀ e ∈ ((epbsAC (Family.params L)).step L.key L.node.ac (Node.frame L.node) L.time c).1.heads,
      e.1.slot = 0 := by
  have hfg := h.fg0 hp
  have htree : ∀ C ∈ (eraseFrame (Node.frame L.node)).tree, C.slot = 0 := by
    intro C hC; rw [Node.frame, hfg] at hC; rw [frame_st0 hC]; rfl
  have hF : (eraseFrame (Node.frame L.node)).F.slot = 0 := by rw [Node.frame, hfg]; rfl
  rcases hc with rfl | ⟨m, rfl⟩
  · have he : (epbsAC (Family.params L)).step L.key L.node.ac (Node.frame L.node) L.time .tick =
        (eraseState L.node.ac, []) :=
      tick_idle (sp := sp2) _ _ _ _ (by rw [h4]; decide) (by rw [h4]; decide)
    rw [he]
    exact ⟨rfl, h.locks hp, h.votes0 hp⟩
  · have hw := tryHead_wait (sp := sp2) (A := AC.optimistic sp2 (AC.receive sp2
      (eraseState L.node.ac) L.time m) (eraseFrame (Node.frame L.node)) L.time) (t := L.time)
      htree hF
      (by rw [h4]; decide) (by rw [h4]; decide) L.key
    have hv : ∀ e ∈ (AC.receive sp2 (eraseState L.node.ac) L.time m).heads, e.1.slot = 0 := by
      intro e he
      rcases heads_receive he with he | he
      · exact h.votes0 hp e he
      · exact hm m e.1 rfl he
    change (AC.tryHead sp2 _ _ L.time L.key).2 = [] ∧
      (AC.tryHead sp2 _ _ L.time L.key).1.locks = [] ∧
      ∀ e ∈ (AC.tryHead sp2 _ _ L.time L.key).1.heads, e.1.slot = 0
    rw [hw]
    refine ⟨rfl, ?_, ?_⟩
    · rw [locks_optimistic' hv (by rw [h4]; decide) (by decide)]
      exact (locks_receive _ _ _).trans (h.locks hp)
    · rw [heads_optimistic]; exact hv

/-- One AC call of the node keeps the invariant. -/
theorem Inv.acCall {ph : Bool} {L : Loc} (h : Inv b it k ph T R L)
    {c : (epbsAC (Family.params L)).Call}
    (hc : ∀ m, c = .message m → GoodMsg 0 m) (hbid : ∀ x, c = .message (.bid x) → x = b)
    (hobm : ∀ p, c = .message (.observation p) → ph = true ∧ p = payloadId (blk it))
    (henm : ∀ P, c = .message (.envelope P) → ph = true ∧ P.Binds (blk it) id)
    (hm : ph = false → ∀ m v, c = .message m → m = .head v → v.slot = 0)
    (hb : ∀ B, c = .block B → ph = true ∧ eraseBlock B = blk it ∧ 4 ≤ L.time)
    (hl : ph = false → (sp2.slot L.time = 0 ∨ L.time = 4) ∧ (c = .tick ∨ ∃ m, c = .message m))
    (hr : c ≠ .restart) :
    Inv b it k ph T R (Family.transition L ((Node.acCall L.key L.node L.time c).1,
      [(Node.acCall L.key L.node L.time c).2])) := by
  have hF := h.frame
  have hs := h.clean.step hF.1 ⟨Gen, hF.2, rfl⟩ (self := L.key) (c := c) hc
  have hh := heads_step (sp := sp2) L.key L.node.ac (Node.frame L.node) L.time c
  have hnb : ph = false → ∀ B, c ≠ .block B := fun hp B hB => by
    rcases (hl hp).2 with h' | ⟨m, h'⟩ <;> rw [h'] at hB <;> cases hB
  refine h.transition hs.1 h.fg0 h.fg1 (h.blocks_step hb) (fun hp => ?_) (fun hp => ?_) ?_ ?_
    (obsKeep_step _ _ _ _ _ hr) ((offerKeep_step _ _ _ _ _).mono hbid)
    ((obsFrom_step _ _ _ _ _).mono hobm) ((envFrom_step _ _ _ _ _).mono henm)
    (envKeep_step _ _ _ _ _) h.reqB_step
  · rcases (hl hp).1 with h0 | h4
    · exact locks_step (h.locks hp) h0 _ (hnb hp)
    · exact (step_at4 h hp h4 (hl hp).2 (hm hp)).2.1
  · rcases (hl hp).1 with h0 | h4
    · intro e he
      rcases hh.1 e he with he | ⟨m, rfl, hme⟩ | ⟨em, hem, he⟩
      · exact h.votes0 hp e he
      · exact hm hp m e.1 rfl hme
      · exact (hh.2 em hem e.1 he).trans h0
    · exact (step_at4 h hp h4 (hl hp).2 (hm hp)).2.2
  · intro l hl' e he
    simp only [List.mem_singleton] at hl'
    cases hl'
    exact hs.2 e he
  · intro hp l hl' e he v hv
    simp only [List.mem_singleton] at hl'
    cases hl'
    rcases (hl hp).1 with h0 | h4
    · exact (hh.2 e he v hv).trans h0
    · rw [(step_at4 h hp h4 (hl hp).2 (hm hp)).1] at he; cases he

/-- Fields the invariant reads, other than the node. -/
theorem Inv.of_eq' {ph : Bool} {L L' : Loc} (h : Inv b it k ph T R L) (hk : L'.key = L.key)
    (hac : L'.node.ac = L.node.ac)
    (hfg : L'.node.fg = L.node.fg) (ht : L'.time = L.time) (hp : L'.pending = L.pending)
    (hs : L'.seen = L.seen) (hr : L'.relay = L.relay) (ho : L'.outbox = L.outbox)
    (hrel : L'.released = L.released) (hres : L'.reservations = L.reservations)
    (hoff : L'.offered = L.offered)
    (hi : L'.inbox = L.inbox := by rfl) (hw : L'.wrappers = L.wrappers := by rfl)
    (hf : L'.forwards = L.forwards := by rfl) : Inv b it k ph T R L' where
  key := hk.trans h.key
  now := ht ▸ h.now
  item := h.item
  clean := hac ▸ h.clean
  fg0 := hfg ▸ h.fg0
  fg1 := hfg ▸ h.fg1
  blocks := hac ▸ h.blocks
  locks := hac ▸ h.locks
  votes0 := hac ▸ h.votes0
  time := ht ▸ h.time
  pending := hp ▸ h.pending
  inbox := hi ▸ h.inbox
  seen := hs ▸ h.seen
  relay := hr ▸ h.relay
  outbox := ho ▸ h.outbox
  rt := hac ▸ h.rt
  obsT := by rw [hac, ht]; exact h.obsT
  obs := hac ▸ h.obs
  env := hac ▸ h.env
  envSnap := hac ▸ h.envSnap
  envT := ht ▸ h.envT
  envLe := by rw [hac, ht]; exact h.envLe
  released0 := hrel ▸ h.released0
  res0 := hres ▸ h.res0
  pk := hac ▸ h.pk
  offers := hac ▸ h.offers
  offered := hoff ▸ h.offered
  reqFix := h.reqFix
  reqB := hac ▸ h.reqB
  reqO := hac ▸ h.reqO
  reqE := hac ▸ h.reqE
  reqOffers := hac ▸ h.reqOffers
  reqOffered := hoff ▸ h.reqOffered
  reqSeen := hs ▸ h.reqSeen
  syncS := hs ▸ h.syncS
  syncR := hr ▸ h.syncR
  syncO := ho ▸ h.syncO
  wrappers := hw ▸ h.wrappers
  forwards := hf ▸ h.forwards

/-- Fields the invariant does not read. -/
theorem Inv.of_eq {ph : Bool} {L L' : Loc} (h : Inv b it k ph T R L) (hk : L'.key = L.key)
    (hn : L'.node = L.node) (ht : L'.time = L.time) (hp : L'.pending = L.pending)
    (hs : L'.seen = L.seen) (hr : L'.relay = L.relay) (ho : L'.outbox = L.outbox)
    (hrel : L'.released = L.released) (hres : L'.reservations = L.reservations)
    (hoff : L'.offered = L.offered)
    (hi : L'.inbox = L.inbox := by rfl) (hw : L'.wrappers = L.wrappers := by rfl)
    (hf : L'.forwards = L.forwards := by rfl) : Inv b it k ph T R L' :=
  h.of_eq' hk (by rw [hn]) (by rw [hn]) ht hp hs hr ho hrel hres hoff
    (hi := hi) (hw := hw) (hf := hf)

theorem lookup_mem {β : Type} [BEq (Wire.Item pub2.n)] [LawfulBEq (Wire.Item pub2.n)]
    {ds : List (Wire.Item pub2.n × β)} {i : Wire.Item pub2.n} {d : β}
    (h : ds.lookup i = some d) : (i, d) ∈ ds := by
  induction ds with
  | nil => cases h
  | cons p ds ih =>
    obtain ⟨j, e⟩ := p
    simp only [List.lookup] at h
    split at h
    · rename_i hj
      cases h; rw [beq_iff_eq] at hj; subst hj; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem store0_onAttestation {st : Store sp2.toParams (Header sp2.n)} (h : Store0 st)
    {a : FG.Att sp2.n} : Store0 (st.onAttestation a) := by
  obtain ⟨as, rfl⟩ := h
  unfold Store.onAttestation; split
  · exact ⟨as, rfl⟩
  · exact ⟨_, rfl⟩

theorem store1_onAttestation {B : Blk} {st : Store sp2.toParams (Header sp2.n)}
    (h : Store1 B st) {a : FG.Att sp2.n} : Store1 B (st.onAttestation a) := by
  unfold Store.onAttestation; split
  · exact h
  · exact h

/-- The store's genesis entry, which no pending check misses. -/
theorem Inv.genesis_held {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) :
    L.node.fg.blocks 0 = some Gen := by
  cases ph
  · rw [h.fg0 rfl]; rfl
  · rcases h.fg1 rfl with ⟨as, hf⟩ | hf
    · rw [hf]; rfl
    · rw [hf.1]; exact blocks1_Gen (blk_root_ne it)

/-- Accepting the item may record payment evidence and an eager reservation (phase `true`). -/
theorem Inv.ite_cert {L : Loc} (h : Inv b it k true T R L) {c : Prop} [Decidable c]
    {x : List (Nat × PaymentEvidence pub2.n)} {y : List (Bid pub2.n × Nat)} :
    Inv b it k true T R (if c then {L with certificates := x, reservations := y} else L) := by
  split
  · exact { h with res0 := by simp }
  · exact h

theorem Inv.addRelay {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {o : Wire.Object pub2.n}
    (ho : ObjGood b it ph o) (hoS : o ∈ R.objs) :
    Inv b it k ph T R ({ L with relay := o :: L.relay } : Loc) :=
  { h with
    relay := fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ ho) (h.relay x)
    syncR := fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ hoS) (h.syncR x) }

theorem Inv.relayIf {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {o : Wire.Object pub2.n}
    (ho : ObjGood b it ph o) (hoS : o ∈ R.objs) (c : Prop) [Decidable c] :
    Inv b it k ph T R ({ L with relay := if c then o :: L.relay else L.relay } : Loc) := by
  split
  · exact h.addRelay ho hoS
  · exact h

theorem Inv.ite_relay_cert {L : Loc} (h : Inv b it k true T R L) {o : Wire.Object pub2.n}
    (ho : ObjGood b it true o) (hoS : o ∈ R.objs) {c : Prop} [Decidable c]
    {x : List (Nat × PaymentEvidence pub2.n)} {y : List (Bid pub2.n × Nat)} :
    Inv b it k true T R
      (if c then {L with relay := o :: L.relay, certificates := x, reservations := y} else L) := by
  split
  · exact { h.addRelay ho hoS with res0 := by simp }
  · exact h

theorem blocks1_self (B : Blk) : blocks1 B B.root = some B := Function.update_self ..

/-- Admitting the proposed item: the store accepts its beacon (or refuses it unchanged), and
the AC records it at the current time. -/
theorem Inv.acceptItem {L : Loc} (h : Inv b it k true T R L)
    (hnone : (L.node.fg.blocks (blk it).root).isNone = true)
    {decl : Declaration pub2.n Node}
    (hdecl : ∀ v ∈ decl.held, v ∈ it.header.heads.held) :
    let L2 : Loc := {L with node := {L.node with ac := {L.node.ac with
      declarations := Function.update L.node.ac.declarations (blk it).root decl}}}
    let U := Family.transition L2 (Node.onBlock L2.key L2.node L2.time (blk it))
    Inv b it k true T R U := by
  intro L2 U
  have hL2 : Inv b it k true T R L2 :=
    { h with
      clean := ⟨h.clean.env, h.clean.heads, h.clean.ptc,
        (fun r v hv => by
          have hv' : v ∈ (Function.update L.node.ac.declarations (blk it).root decl r).held := hv
          unfold Function.update at hv'
          split at hv'
          · rename_i hr; subst hr; exact (h.item rfl).heads v (hdecl v hv')
          · exact h.clean.declH r v hv'),
        h.clean.tallies⟩ }
  have hst : Store0 L2.node.fg := by
    rcases h.fg1 rfl with h0 | h1
    · exact h0
    · exfalso; change (L.node.fg.blocks (blk it).root).isNone = true at hnone
      rw [h1.1, blocks1_self] at hnone; cases hnone
  obtain ⟨as, has⟩ := hst
  have hit := h.item rfl
  have hb := blk_root_ne it
  obtain ⟨st1, hon, hs1⟩ := onBlock_init hb (B := blk it)
    (by simp [blk, Wire.Item.beacon, hit.parent, Wire.parentRoot, ep2])
    (by simp [blk, Wire.Item.beacon, hit.slot]) (by
    rw [show (blk it).fgPayload = it.atts from rfl, hit.atts]; rfl) as
  have ht := hL2.time rfl
  change Inv b it k true T R
    (Family.transition L2 (Node.onBlock L2.key L2.node L2.time (blk it)))
  unfold Node.onBlock
  split
  · exact hL2.transition hL2.clean hL2.fg0 hL2.fg1 hL2.blocks hL2.locks hL2.votes0
      (fun _ hl => absurd hl List.not_mem_nil) (fun _ _ hl => absurd hl List.not_mem_nil)
      (.refl' rfl rfl) (.refl' rfl rfl) (.refl' rfl) (.refl' rfl) (.refl' rfl) hL2.reqB
  · rw [has]
    split
    · rename_i heq; cases heq.symm.trans hon
    rename_i fg' heq
    obtain rfl : fg' = st1 := Option.some.inj (heq.symm.trans hon)
    dsimp only
    have hF : FOK (blk it) (eraseFrame fg'.toFrame) L2.time := fok_store1 (h.item rfl).pp hs1 ht.1
    have hc := hL2.clean.step (Φ := fg'.toFrame) (t := L2.time) (self := L2.key)
      (c := .block (blk it)) hF ⟨Gen, Gen_mem_store1 hs1, rfl⟩ (fun m hm => by cases hm)
    refine hL2.transition (st := {L2.node with fg := fg', ac := _}) hc.1 (by simp)
      (fun _ => Or.inr hs1) ?_ (by simp) (by simp) ?_ (by simp)
      (obsKeep_step _ _ _ _ _ (fun h => by cases h))
      ((offerKeep_step _ _ _ _ _).mono fun x hx => by cases hx)
      ((obsFrom_step _ _ _ _ _).mono fun p hp => by cases hp)
      ((envFrom_step _ _ _ _ _).mono fun p hp => by cases hp) (envKeep_step _ _ _ _ _)
      hL2.reqB_step
    · exact hL2.blocks_step (fun B hB => by cases hB; exact ⟨rfl, rfl, ht.1⟩)
    · intro l hl e he
      rcases List.mem_cons.1 hl with hl | hl
      · cases hl
      rcases List.mem_cons.1 hl with hl | hl
      · injection hl with hl; subst hl; exact hc.2 e he
      · cases hl

/-- Admitting one object keeps the invariant. -/
theorem Inv.ingest {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {o : Wire.Object pub2.n}
    (ho : ObjGood b it ph o) (hoS : o ∈ R.objs) {ds : List (Wire.Item pub2.n × Nat)}
    (hds : ∀ i d, (i, d) ∈ ds → d = hash2 i)
    (hs0 : ph = false → sp2.slot T = 0 ∨ T = 4) : Inv b it k ph T R (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exfalso
    rename_i h2
    obtain ⟨i, hi, hn⟩ := h2
    have hm := ho.self; rw [hi] at hm
    obtain ⟨hph, rfl⟩ := hm
    rw [(h.item hph).parent] at hn
    rw [show Wire.parentRoot ep2.genesisRoot none = 0 from rfl, h.genesis_held] at hn
    cases (h.item hph).pp.symm.trans hn.1
  · have hL : Inv b it k ph T R ({ L with seen := o :: L.seen } : Loc) :=
      { h with
        seen := (fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ho
          · exact h.seen x hx)
        reqSeen := fun x hx => List.mem_cons_of_mem _ (h.reqSeen x hx)
        syncS := (fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hoS
          · exact h.syncS x hx)
        syncR := h.syncR }
    have hm := ho.self
    have hau := ho.auth
    dsimp only
    split
    next m hmo =>
      rw [hmo] at hm
      split
      · refine Inv.publish ((hL.relayIf ho hoS (∀ x, m ≠ Message.observation x)).acCall
          (fun m' hm' => by cases hm'; exact hm.1)
          (fun x hx => hm.2.2.2.1 x (ACInterface.Call.message.inj hx))
          (fun p hp => hm.2.2.2.2 p (ACInterface.Call.message.inj hp))
          (fun P hP => hm.2.1 P (ACInterface.Call.message.inj hP))
          (fun hp m' v hm' hv => by cases hm'; exact hm.2.2.1 hp v hv) (fun B hB => by cases hB)
          (fun hp => ⟨h.now ▸ hs0 hp, Or.inr ⟨m, rfl⟩⟩) (fun h => by cases h))
          (fun x hx => by cases hx; exact ho)
      · exact hL
    next a hmo =>
      rw [hmo] at hm
      split
      · refine (hL.addRelay ho hoS).transition h.clean (fun hp => by rw [hm] at hp; cases hp)
          (fun _ => ?_) h.blocks
          (fun hp => by rw [hm] at hp; cases hp) (fun hp => by rw [hm] at hp; cases hp)
          (fun l hl => by simp at hl) (fun hp => by rw [hm] at hp; cases hp)
          (.refl' rfl rfl) (.refl' rfl rfl) (.refl' rfl) (.refl' rfl) (.refl' rfl) h.reqB
        rcases h.fg1 hm with h0 | h1
        · exact Or.inl (store0_onAttestation h0)
        · exact Or.inr (store1_onAttestation h1)
      · exact hL
    next hmo => exact hL
    next i hmo =>
      rw [hmo] at hm
      obtain ⟨hph, rfl⟩ := hm
      have hauth := hau i hmo
      split
      next k' s' digest hk hd =>
        have hdig : digest = hash2 i := hds _ _ (lookup_mem hd)
        subst hdig
        rw [hauth] at hk
        obtain ⟨rfl, -⟩ : k0 = k' ∧ (1 : Nat) = s' := by
          simp only [Auth.signed.injEq, Role.proposer.injEq] at hk; exact hk
        split
        · rename_i hcond
          subst hph
          apply Inv.ite_relay_cert (ho := ho) (hoS := hoS)
          refine Inv.publish (hL.acceptItem hcond.1 ?_) (fun x hx => by cases hx; exact ho)
          exact fun _ hv => (Finset.mem_filter.mp hv).1
        · exact hL
      next => exact hL

theorem lookup_all {n : Nat} {β : Type} {inst : BEq (Bid n)} [LawfulBEq (Bid n)]
    {l : List (Bid n × β)} {a : Bid n} {y : β} (hall : ∀ x ∈ l, x = (a, y))
    (hs : (l.lookup a).isSome = true) : l.lookup a = some y := by
  cases l with
  | nil => simp at hs
  | cons x l => rw [hall x List.mem_cons_self]; simp [List.lookup]

/-- The builder step queues at most an envelope for a held block with a parent, which is
the proposed block; the envelope binds it, with the offered digest. -/
theorem Inv.release {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) :
    Inv b it k ph T R (Family.release L) := by
  classical
  unfold Family.release
  dsimp only
  split
  · exact h.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rename_i B hB
    obtain ⟨hmem, hel⟩ := (show _ ∧ _ by
      split at hB
      · cases hB
      · exact ⟨List.mem_of_find?_eq_some hB,
          of_decide_eq_true (List.find?_eq_some_iff_append.1 hB).1⟩)
    obtain ⟨hB1, hB2⟩ := List.mem_filter.1 hmem
    obtain ⟨⟨X, τ⟩, hX, rfl⟩ := List.mem_map.1 hB1
    have hp : X.parent.isSome = true := by simp only [Bool.and_eq_true] at hB2; exact hB2.2
    obtain ⟨hph, rfl, -⟩ : ph = true ∧ X = blk it ∧ 4 ≤ τ := by
      rcases h.blocks _ hX with h' | h'
      · cases h'; cases hp
      · exact h'
    have hit := h.item hph
    simp only [Bool.and_eq_true] at hB2
    obtain ⟨⟨hbk, hsl⟩, -⟩ := hB2
    have hbk' : (blk it).acPayload.bid.builder = L.key := (beq_iff_eq (α := Fin pub2.n)).1 hbk
    have hsl' : (blk it).slot = (Family.params L).slot L.time := Nat.eq_of_beq_eq_true hsl
    have hbid : (blk it).acPayload.bid = b := hit.bid
    have hne : ¬ (blk it).proposer = L.key := fun h' =>
      hit.ext (hbid.symm ▸ (hbk'.trans h'.symm))
    have hsome : (L.offered.lookup (blk it).acPayload.bid).isSome = true := by
      split at hel
      · exact absurd ‹_› hne
      · exact hel.1
    rw [hbid] at hsome
    have hlk := lookup_all h.offered hsome
    refine { h with
      outbox := fun c hc => ?_
      released0 := fun hp => by rw [hph] at hp; cases hp
      syncO := fun c hc o ho => ?_ }
    · rcases List.mem_append.1 hc with hc | hc
      · exact h.outbox c hc
      · rw [List.mem_singleton] at hc
        subst hc
        refine ⟨⟨blk_root_ne it, fun P hP => ?_, (fun _ v hv => by cases hv),
          (fun x hx => by cases hx), fun p hp => by cases hp⟩,
          fun o ho => h.seen o (List.mem_filter.1 ho).1⟩
        cases hP
        refine ⟨hph, hbk'.symm, hsl'.symm, rfl, ?_⟩
        dsimp only
        split
        · exact absurd ‹_› hne
        · erw [hbid, hlk]
          rfl
    · rcases List.mem_append.1 hc with hc | hc
      · exact h.syncO c hc o ho
      · rw [List.mem_singleton] at hc
        subst hc
        exact h.syncS o (List.mem_filter.1 ho).1

theorem Inv.noteProposals {ph : Bool} {L : Loc} (h : Inv b it k ph T R L)
    (os : List (Wire.Object pub2.n)) (ds : List (Wire.Item pub2.n × Nat)) :
    Inv b it k ph T R (Family.noteProposals L os ds) :=
  {h with clean := h.clean.same rfl rfl rfl rfl rfl}

/-- Processing an object notes proposals, then admits parts deepest first. -/
theorem Inv.process {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {o : Wire.Object pub2.n}
    (ho : ObjGood b it ph o) (hoS : ∀ x ∈ o.parts, x ∈ R.objs)
    {ds : List (Wire.Item pub2.n × Nat)}
    (hds : ∀ i d, (i, d) ∈ ds → d = hash2 i) (hs0 : ph = false → sp2.slot T = 0 ∨ T = 4) :
    Inv b it k ph T R (Family.process L o ds) := by
  unfold Family.process
  suffices ∀ (l : List (Wire.Object pub2.n)) (u : Loc), (∀ x ∈ l, x ∈ o.parts) →
      Inv b it k ph T R u →
      Inv b it k ph T R (l.foldl (fun u x => let v := Family.release (Family.ingest u x ds)
        Family.retry v.pending.length v) u) from
    this _ _ (fun x hx => List.mem_reverse.1 hx) (h.noteProposals _ _)
  intro l
  induction l with
  | nil => intro u _ hu; exact hu
  | cons x l ih =>
    intro u hl hu
    have hv := (hu.ingest (ho.part (hl x List.mem_cons_self)) (hoS x (hl x List.mem_cons_self))
      hds hs0).release
    apply ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    simpa only [hv.pending, List.length_nil, Family.retry] using hv

theorem Inv.retry {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) (atTick := false) :
    Inv b it k ph T R (Family.retry (if atTick then 0 else L.pending.length) L) := by
  rw [h.pending]
  cases atTick <;> exact h

/-- Recording an own released object, given the invariant after processing it: the own sample
of an own envelope, then a retry. -/
theorem Inv.recordOwnOf {ph : Bool} {L : Loc} {o : Wire.Object pub2.n}
    {ds : List (Wire.Item pub2.n × Nat)}
    (hU : let U := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
      Inv b it k ph T R (Family.retry (if L.atTick then 0 else U.pending.length) U))
    (ho : ObjGood b it ph o) (hs0 : ph = false → sp2.slot T = 0 ∨ T = 4) :
    Inv b it k ph T R (Family.recordOwn L o ds) := by
  classical
  have hm := ho.self
  unfold Family.recordOwn
  dsimp only
  let V := Family.release (Family.ingest (Family.noteProposals L [o] ds) o ds)
  change Inv b it k ph T R (Family.retry (if L.atTick then 0 else V.pending.length) V) at hU
  generalize Family.retry (if L.atTick then 0 else V.pending.length) V = U at hU ⊢
  split
  next e hmo =>
    rw [hmo] at hm
    obtain ⟨hph, hbind⟩ := hm.2.1 e rfl
    split
    next =>
      refine Inv.retry (Inv.publish (origin := none) (hU.acCall
        (c := .message (.observation ⟨e.slot, e.root, e.payload⟩))
        (fun m hm => by cases hm; trivial) (fun x hx => by cases hx)
        (fun p hp => ?_) (fun P hP => by cases hP) (fun _ m v hm hv => by cases hm; cases hv)
        (fun B hB => by cases hB) (fun hp => ⟨hU.now ▸ hs0 hp, Or.inr ⟨_, rfl⟩⟩)
        (fun h => by cases h)) (fun x hx => by cases hx)) L.atTick
      cases hp
      exact ⟨hph, (payloadId_of_binds hbind).symm⟩
    next => exact hU
  next => exact hU

theorem Inv.recordOwn {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {o : Wire.Object pub2.n}
    (ho : ObjGood b it ph o) (hoS : ∀ x ∈ o.parts, x ∈ R.objs)
    {ds : List (Wire.Item pub2.n × Nat)}
    (hds : ∀ i d, (i, d) ∈ ds → d = hash2 i) (hs0 : ph = false → sp2.slot T = 0 ∨ T = 4) :
    Inv b it k ph T R (Family.recordOwn L o ds) :=
  Inv.recordOwnOf
    (((h.noteProposals [o] ds).ingest ho (hoS o (Obj.Contains.refl o)) hds hs0).release.retry
      L.atTick)
    ho hs0

/-! ## Duties -/

/-- Candidates a node may release in phase `ph`. -/
def OutGood (b : Bid pub2.n) (it : Wire.Item pub2.n) (ph : Bool) (_R : Req)
    (cs : List (Family.Candidate pub2.n)) : Prop :=
  ∀ c ∈ cs, MsgGood b it ph c.1 ∧ ∀ o ∈ c.2, ObjGood b it ph o

theorem Inv.forwards_good {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) :
    OutGood b it ph R (L.forwards.map Family.forwardCandidate) := by
  intro c hc
  obtain ⟨⟨t, _ | m, cs⟩, hf, rfl⟩ := List.mem_map.1 hc
  · exact ⟨trivial, h.forwards _ hf⟩
  · exact ⟨trivial, h.forwards _ hf⟩

theorem Inv.outbox_good {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) :
    OutGood b it ph R (L.outbox ++ L.forwards.map Family.forwardCandidate) := fun c hc =>
  (List.mem_append.1 hc).elim (fun hc => ⟨(h.outbox c hc).1, (h.outbox c hc).2⟩)
    (h.forwards_good c)

theorem Inv.flush {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) :
    Inv b it k ph T R {L with outbox := [], forwards := []} :=
  { h with outbox := by simp, syncO := by simp, forwards := by simp }

theorem Inv.act_tick {ph : Bool} {L : Loc} (h : Inv b it k ph T R L)
    (hs0 : ph = false → sp2.slot T = 0 ∨ T = 4) :
    Inv b it k ph T R (Family.act L (.tick T)).1 ∧
      OutGood b it ph R (Family.act L (.tick T)).2 := by
  have hU := h.acCall (c := .tick) (fun m hm => by cases hm) (fun x hx => by cases hx)
    (fun p hp => by cases hp) (fun P hP => by cases hP) (fun _ m v hm => by cases hm)
    (fun B hB => by cases hB) (fun hp => ⟨h.now ▸ hs0 hp, Or.inl rfl⟩) (fun h => by cases h)
  rw [h.now] at hU
  have hU' := hU.publish (origin := none) (fun x hx => by cases hx)
  exact ⟨hU'.flush, hU'.outbox_good⟩

theorem Inv.act_receive {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) :
    Inv b it k ph T R (Family.act L (.receive T)).1 ∧
      OutGood b it ph R (Family.act L (.receive T)).2 := by
  have hU : Inv b it k ph T R {L with time := T, inbox := []} := h.of_eq rfl rfl h.now.symm
    rfl rfl rfl rfl rfl rfl rfl (hi := h.inbox.symm)
  simp only [Family.act]
  rw [h.inbox, List.foldl_nil]
  exact ⟨hU.flush, hU.outbox_good⟩

theorem Inv.act_release {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) :
    Inv b it k ph T R (Family.act L .release).1 ∧
      OutGood b it ph R (Family.act L .release).2 :=
  ⟨h.release.flush, h.release.outbox_good⟩

/-- The offer duty, whose bid (if within collateral) is `b`. -/
theorem Inv.act_offer {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {s : Nat}
    (hb : (⟨s, L.key, L.node.ac.input, ep2.bidValue L.key.val⟩ : Bid pub2.n).value ≤
      ep2.collateral L.key.val → ⟨s, L.key, L.node.ac.input, ep2.bidValue L.key.val⟩ = b) :
    Inv b it k ph T R (Family.act L (.offer s)).1 ∧
      OutGood b it ph R (Family.act L (.offer s)).2 := by
  simp only [Family.act]
  split
  · rename_i hv
    have hbe := hb hv
    refine ⟨{ h.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl with
      offered := fun x hx => ?_
      reqOffered := fun x hx => List.mem_cons_of_mem _ (h.reqOffered x hx) }, fun c hc => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · rw [← hbe]
      · exact h.offered x hx
    · rw [List.mem_singleton] at hc; subst hc
      exact ⟨⟨trivial, (fun P hP => by cases hP), (fun _ v hv => by cases hv),
        (fun x hx => by cases hx; exact hbe), fun p hp => by cases hp⟩, fun o ho => by cases ho⟩
  · exact ⟨h, by simp [OutGood]⟩

/-- The AC blocks after erasure. -/
theorem Inv.erase {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) :
    ∀ e ∈ (eraseState L.node.ac).blocks, e = (Gen, 0) ∨ (ph = true ∧ e.1 = blk it ∧ 4 ≤ e.2) := by
  intro e he
  obtain ⟨⟨X, τ⟩, hX, rfl⟩ := List.mem_map.1 he
  rcases h.blocks _ hX with h' | ⟨h1, h2, h3⟩
  · cases h'; exact Or.inl rfl
  · refine Or.inr ⟨h1, ?_, h3⟩
    change eraseBlock X = blk it
    rw [show X = blk it from h2]; rfl

/-- Every time is public at `Δ = 1`. -/
theorem attest_public_one (L : Loc) : (Family.params L).toParams.IsPublic L.time :=
  ⟨L.time, (one_mul _).symm⟩

theorem Inv.act_retry {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) :
    Inv b it k ph T R (Family.act L .retry).1 ∧ OutGood b it ph R (Family.act L .retry).2 :=
  ⟨h.retry.flush, h.retry.outbox_good⟩

theorem Inv.act_attest {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) :
    Inv b it k ph T R (Family.act L .attest).1 ∧ OutGood b it ph R (Family.act L .attest).2 := by
  have hN : Inv b it k ph T R {L with node := (Node.acToFG L.node L.time).1} :=
    { h with
      clean := h.clean.erase
      blocks := h.erase
      reqB := h.reqB_erase
      locks := h.locks }
  rw [Family.act_attest_of_public L (attest_public_one L)]
  dsimp only
  split
  · exact ⟨hN, by simp [OutGood]⟩
  · rename_i B hB
    have hph : ph = true := by
      cases ph
      · rw [show (Node.acToFG L.node L.time).2.2 = none from toFG_none (h.locks rfl) _ _] at hB
        cases hB
      · rfl
    split
    · exact ⟨hN, by simp [OutGood]⟩
    · refine ⟨hN.of_eq' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, fun c hc => ?_⟩
      rw [List.mem_singleton] at hc; subst hc
      exact ⟨hph, fun o ho => by cases ho⟩

end Consensus.EpbsGoldilocks.MultiNode
