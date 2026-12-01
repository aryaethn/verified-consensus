module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Handlers
public import ConsensusLean.Lemmas.Model.Candidates

@[expose] public section

/-! # The two-node run: the proposal and the engine steps

`itemOf L s`: the item a node proposes at slot `s` from state `L`; from a phase-`false` state of
key `k0` holding the external bid `b` it binds genesis EMPTY on `b` (`itemOf_ok`). The engine's
release, duty, tick and delivery steps of either node keep the invariant when every candidate is
good (`Inv.releaseAll`, `Inv.dutyStep`, `Inv.runDuties`, `Inv.tick`, `Inv.deliver`). -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks Kit Model

variable {b : Bid pub2.n} {it : Wire.Item pub2.n} {k : Fin pub2.n} {T : Time} {R : Req}

/-- Only the AC state changes. -/
theorem Inv.setAC {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {A : State sp2.n}
    (hc : Clean 0 (FOK (blk it)) A)
    (hb : ∀ e ∈ A.blocks, e = (Gen, 0) ∨ (ph = true ∧ e.1 = blk it ∧ 4 ≤ e.2))
    (hl : ph = false → A.locks = []) (hv : ph = false → ∀ e ∈ A.heads, e.1.slot = 0)
    (hk : ObsKeep L.time L.node.ac A) (ho : OfferKeep (· = b) L.node.ac A)
    (hob : ObsFrom (fun p => ph = true ∧ p = payloadId (blk it)) L.node.ac A)
    (hen : EnvFrom (fun P => ph = true ∧ P.Binds (blk it) id) L.time L.node.ac A)
    (hek : EnvKeep L.node.ac A) (hr : ∀ e ∈ R.blocks, e ∈ A.blocks) :
    Inv b it k ph T R {L with node := {L.node with ac := A}} :=
  { h with
    clean := hc
    blocks := hb
    locks := hl
    votes0 := hv
    rt := hk.1.trans h.rt
    obsT := fun e he => (hk.2.2 e he).elim (h.obsT e) le_of_eq
    obs := fun e he => by
      rcases hob e he with h' | hx
      · exact h.obs e h'
      · rcases hk.2.2 e he with h' | ht
        · exact h.obs e h'
        · exact ⟨hx.1, hx.2, ht ▸ (h.time hx.1).1⟩
    env := fun e he => by
      rcases hen e he with h' | ⟨hx, ht⟩
      · exact h.env e h'
      · exact ⟨hx.1, hx.2, ht ▸ (h.time hx.1).1⟩
    envSnap := fun e he hlt => by
      rcases hen e he with h' | ⟨-, ht⟩
      · exact h.envSnap e h' hlt
      · exact absurd hlt (not_lt.2 (ht ▸ h.envT))
    envLe := fun e he => (hen e he).elim (h.envLe e) fun hx => le_of_eq hx.2
    pk := ho.1.trans h.pk
    des := fun s => (congrFun ho.2.1 s).trans (h.des s)
    offers := fun x hx => (ho.2.2.2 x hx).elim (h.offers x) id
    reqB := hr
    reqO := fun e he => hk.2.1 e (h.reqO e he)
    reqE := fun e he => hek e (h.reqE e he)
    reqOffers := fun x hx => ho.2.2.1 x (h.reqOffers x hx) }

/-- The proposal duty's AC result. -/
noncomputable abbrev propRes (L : Loc) :=
  AC.proposal sp2 (eraseState L.node.ac) (eraseFrame (Node.frame L.node)) L.time

/-- The item proposed at slot `s` from `L` (a fixed EMPTY-binding item if there is none). -/
noncomputable def itemOf (L : Loc) (s : Nat) : Wire.Item pub2.n :=
  match (propRes L).2 with
  | some (d, hd) =>
    let evidence := AC.proposalEvidence sp2 (eraseState L.node.ac)
      (eraseFrame (Node.frame L.node)) L.time
    ⟨Wire.parentRef ep2.genesisRoot d.head.root, s, L.node.ac.input,
      L.node.fg.proposalAttestations d.head, {hd with paymentEvidence := evidence}⟩
  | none => ⟨none, 1, 0, [], ⟨none, ⟨1, k0, 0, 0⟩, ⟨∅, ∅⟩, ⟨∅, ∅⟩, []⟩⟩

/-- Without a restart the node has joined, so it proposes. -/
theorem propRes_some {L : Loc} (h : L.node.ac.restartTime = ⊥) :
    ∃ dh, (propRes L).2 = some dh := by
  unfold propRes AC.proposal
  have hj : AC.joined sp2 (eraseState L.node.ac) L.time := by
    unfold AC.joined
    rw [show (eraseState L.node.ac).restartTime = ⊥ from h]
    exact bot_le
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.2 hj))]
  dsimp only
  generalize AC.walk sp2 (eraseState L.node.ac) (eraseFrame (Node.frame L.node)) L.time true = w
  obtain ⟨sc, H, d⟩ := w
  exact ⟨_, rfl⟩

/-- From a phase-`false` state of key `k0` holding the external slot-`1` bid `b`, the slot-`1`
item binds genesis EMPTY on `b`. -/
theorem itemOf_ok {it' : Wire.Item pub2.n} {L : Loc} (h : Inv b it' k0 false T R L)
    (hs : sp2.slot L.time = 1) (hbm : b ∈ L.node.ac.offers) (hb1 : b.slot = 1)
    (hbk : b.builder = k1) : ItemOK b (itemOf L 1) := by
  obtain ⟨⟨d, hd⟩, heq⟩ := propRes_some h.rt
  unfold itemOf
  rw [heq]
  have hfg := h.fg0 rfl
  have htree : ∀ C ∈ (eraseFrame (Node.frame L.node)).tree, C.root = 0 := by
    intro C hC; rw [Node.frame, hfg] at hC; rw [frame_st0 hC]; rfl
  obtain ⟨hpp, hhead⟩ := proposal_parent (sp := sp2) h.clean.erase.env (h.locks rfl) htree heq
  have hgood := (h.clean.erase.proposal (Φ := eraseFrame (Node.frame L.node)) (t := L.time)
    (by rw [Node.frame, hfg]; exact fok_st0 _ _)).2 d hd heq
  have hroot : d.head.root = 0 := by
    rcases hhead with hm | hm
    · exact htree _ hm
    · rw [hm, Node.frame, hfg]; rfl
  have hbid := proposal_bid_offer (sp := sp2) heq
    (by rw [show (eraseState L.node.ac).designated = L.node.ac.designated from rfl, h.des]
        exact decide_eq_false k0_ne_k1)
    (b := b) h.offers hbm (by rw [hb1, hs])
    (by rw [show (eraseState L.node.ac).proposerKey = L.node.ac.proposerKey from rfl, h.pk, hbk]
        exact k0_ne_k1.symm)
  refine ⟨?_, rfl, ?_, hpp, hgood.1, hgood.2, hbid, by rw [hbk]; exact k0_ne_k1.symm⟩
  · simp [hroot, Wire.parentRef, ep2]
  · rw [hfg]; rfl

/-! ## Engine steps -/

theorem digests_ok (o : P2.Object) : ∀ i d, (i, d) ∈ digests (P := P2) hash2 o → d = hash2 i := by
  intro i d h
  obtain ⟨_, -, hx⟩ := List.mem_map.1 h
  cases hx; rfl

theorem objGood_mk {ph : Bool} {a : Auth pub2.n Role}
    {m : Model.Msg (Wire.Item pub2.n) (Wire.Body pub2.n)}
    {cs : List (Wire.Object pub2.n)} (hm : MsgGood b it ph m)
    (ha : ∀ i, m = .item i → a = .signed k0 (.proposer 1)) (hcs : ∀ o ∈ cs, ObjGood b it ph o) :
    ObjGood b it ph (Obj.mk a m cs) := by
  intro x hx
  rw [Obj.parts_eq] at hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨hm, ha⟩
  · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    exact hcs c hc x hx

/-- The objects an engine node has seen, as the sync set. -/
def Rs (R : Req) (seen : List P2.Object) : Req := {R with objs := {x | x ∈ closure seen}}

theorem Inv.objs_mono {ph : Bool} {L : Loc} (h : Inv b it k ph T R L)
    {S : Set (Wire.Object pub2.n)} (hS : R.objs ⊆ S) : Inv b it k ph T {R with objs := S} L :=
  { h with
    syncS := fun o ho => hS (h.syncS o ho)
    syncR := fun o ho => hS (h.syncR o ho)
    syncO := fun c hc o ho => hS (h.syncO c hc o ho) }

theorem closure_mono {l l' : List P2.Object} (h : ∀ x ∈ l, x ∈ l') :
    ∀ x ∈ closure l, x ∈ closure l' := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  exact List.mem_flatMap.2 ⟨y, h y hy, hx⟩

theorem parts_mem_closure (seen : List P2.Object) (c : P2.Object) :
    ∀ x ∈ c.parts, x ∈ closure (seen ++ [c]) :=
  fun _ hx => List.mem_flatMap.2 ⟨c, List.mem_append_right _ List.mem_cons_self, hx⟩

theorem mem_closure_self {seen : List P2.Object} {x : P2.Object} (h : x ∈ seen) :
    x ∈ closure seen :=
  List.mem_flatMap.2 ⟨x, h, Obj.Contains.refl x⟩

theorem releasable_mono {seen l : List P2.Object} {c : P2.Object}
    (h : releasable seen c = true) : releasable (seen ++ l) c = true :=
  List.all_eq_true.2 fun x hx => decide_eq_true
    (closure_mono (fun _ hy => List.mem_append_left _ hy) x (of_decide_eq_true
      (List.all_eq_true.1 h x hx)))

/-- Releasing good candidates keeps the invariant and releases only candidates. -/
theorem Inv.releaseAll {ph : Bool} (hs0 : ph = false → sp2.slot T = 0 ∨ T = 4) (kk : Key pub2) :
    ∀ (cs : List P2.Object) (nd : Model.Node P2), (∀ c ∈ cs, ObjGood b it ph c) →
      Inv b it k ph T (Rs R nd.seen) nd.st →
      Inv b it k ph T (Rs R (releaseAll P2 hash2 kk nd cs).1.seen)
        (releaseAll P2 hash2 kk nd cs).1.st ∧
        ∀ o ∈ (releaseAll P2 hash2 kk nd cs).2, o ∈ cs := by
  intro cs
  induction cs with
  | nil => intro nd _ h; exact ⟨h, by simp [Model.releaseAll]⟩
  | cons c cs ih =>
    intro nd hcs h
    have hc := hcs c List.mem_cons_self
    have hcs' : ∀ c ∈ cs, ObjGood b it ph c := fun c' h' => hcs c' (List.mem_cons_of_mem _ h')
    simp only [Model.releaseAll]
    split
    · have hm : Inv b it k ph T (Rs R (nd.seen ++ [c])) nd.st :=
        h.objs_mono (closure_mono fun x hx => List.mem_append_left _ hx)
      have h' : Inv b it k ph T (Rs R (nd.seen ++ [c])) (P2.recordOwn nd.st c (digests hash2 c)) :=
        hm.recordOwn hc (parts_mem_closure nd.seen c) (digests_ok c) hs0
      obtain ⟨h1, h2⟩ := ih ⟨_, nd.seen ++ [c]⟩ hcs' h'
      refine ⟨h1, fun o ho => ?_⟩
      rcases List.mem_cons.1 ho with rfl | ho
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h2 o ho)
    · obtain ⟨h1, h2⟩ := ih nd hcs' h
      exact ⟨h1, fun o ho => List.mem_cons_of_mem _ (h2 o ho)⟩

/-- A signed candidate of node `v` is good when its message and carried objects are: an item is
signed in the proposer role of its slot, which selects only `k0`. -/
theorem signed_good {ph : Bool} {v : V2} {d : P2.Duty} (hi : ph = true → ItemOK b it)
    {cs : List (Family.Candidate pub2.n)} (hcs : OutGood b it ph R cs) :
    ∀ c ∈ base2.signedCandidate v d cs, ObjGood b it ph c ∧ ∀ x ∈ c.carried, x ∈ R.objs := by
  intro c hc
  obtain ⟨m, cs', hm, -, hk, rfl⟩ := base2.mem_signedCandidate.1 hc
  refine ⟨objGood_mk (hcs _ hm).1 (fun i hmi => ?_) (fun o ho => ((hcs _ hm).2 o ho).1),
    fun x hx => ((hcs _ hm).2 x hx).2⟩
  have hmg := (hcs _ hm).1
  rw [hmi] at hmg hk ⊢
  obtain ⟨hph, hie⟩ := hmg
  change base2.ownKey v ∈ base2.sel (Role.proposer i.slot) at hk
  change Auth.signed (base2.ownKey v) (Role.proposer i.slot) = _
  rw [hie, (hi hph).slot] at hk ⊢
  rw [show base2.ownKey v = k0 from Finset.mem_singleton.1 hk]

/-- One duty of node `v`: unselected, nothing changes; selected, its `act` keeps the invariant
with good candidates. -/
theorem Inv.dutyStep {ph : Bool} (hs0 : ph = false → sp2.slot T = 0 ∨ T = 4) {v : V2}
    {nd : Model.Node P2} {d : P2.Duty}
    (hn : base2.ownKey v ∉ base2.sel (P2.role d) → Inv b it k ph T (Rs R nd.seen) nd.st)
    (hd : base2.ownKey v ∈ base2.sel (P2.role d) →
      Inv b it k ph T (Rs R nd.seen) (P2.act nd.st d).1 ∧
        OutGood b it ph (Rs R nd.seen) (P2.act nd.st d).2) :
    Inv b it k ph T (Rs R (base2.dutyStep v nd d).1.seen) (base2.dutyStep v nd d).1.st ∧
      ∀ o ∈ (base2.dutyStep v nd d).2, ObjGood b it ph o := by
  rw [Run.dutyStep_eq]
  split
  · rename_i hk
    obtain ⟨hA, hO⟩ := hd hk
    have hcs := signed_good (v := v) (d := d) hA.item hO
    obtain ⟨h1, h2⟩ := Inv.releaseAll hs0 (base2.ownKey v) _ ⟨(P2.act nd.st d).1, nd.seen⟩
      (fun c hc => (hcs c hc).1) hA
    exact ⟨h1, fun o ho => (hcs o (h2 o ho)).1⟩
  · rename_i hk; exact ⟨hn hk, by simp⟩

/-- A sequence of duties, each keeping the invariant when selected. -/
theorem Inv.runDuties {ph : Bool} (hs0 : ph = false → sp2.slot T = 0 ∨ T = 4) {v : V2}
    (ds : List P2.Duty)
    (hds : ∀ d ∈ ds, base2.ownKey v ∈ base2.sel (P2.role d) → ∀ (R : Req) (L : Loc),
      Inv b it k ph T R L → Inv b it k ph T R (P2.act L d).1 ∧ OutGood b it ph R (P2.act L d).2) :
    ∀ (nd : Model.Node P2), Inv b it k ph T (Rs R nd.seen) nd.st →
      Inv b it k ph T (Rs R (base2.runDuties v nd ds).1.seen) (base2.runDuties v nd ds).1.st ∧
      ∀ o ∈ (base2.runDuties v nd ds).2, ObjGood b it ph o := by
  induction ds with
  | nil => intro nd h; exact ⟨h, by simp [Run.runDuties_nil]⟩
  | cons d ds ih =>
    intro nd h
    rw [Run.runDuties_cons]
    obtain ⟨h1, h2⟩ := Inv.dutyStep (d := d) (v := v) hs0 (fun _ => h)
      (fun hk => hds d List.mem_cons_self hk _ _ h)
    obtain ⟨h3, h4⟩ := ih (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) _ h1
    refine ⟨h3, fun o ho => ?_⟩
    rcases List.mem_append.1 ho with ho | ho
    · exact h2 o ho
    · exact h4 o ho

theorem Inv.clock {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {t : Time} (hT : T ≤ t)
    (ht : ph = true → 4 ≤ t ∧ t ≤ 5) {tx : List Tx} : Inv b it k ph t R (P2.clock L t tx) :=
  { h with
    now := rfl
    clean := h.clean.same rfl rfl rfl rfl rfl
    time := ht
    relay := fun _ ho => absurd ho List.not_mem_nil
    obsT := fun e he => (h.obsT e he).trans (h.now ▸ hT)
    envT := h.envT.trans (h.now ▸ hT)
    envLe := fun e he => (h.envLe e he).trans (h.now ▸ hT)
    syncR := fun _ ho => absurd ho List.not_mem_nil }

/-- Record the held envelopes as the snapshot of everything stamped before the current time. -/
theorem Inv.addSnap {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) :
    Inv b it k ph T {R with envT := L.time, envs := L.node.ac.envelopes} L :=
  { h with
    envSnap := fun _ he _ => he
    envT := le_rfl }

theorem Inv.gossip {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {t : Time} :
    ∀ c ∈ gossipCandidates P2 L t, ObjGood b it ph c := by
  intro c hc
  obtain ⟨⟨m, cs⟩, hm, rfl⟩ := List.mem_map.1 hc
  change (m, cs) ∈ (if L.relay.isEmpty then [] else [(.data .forwarded, L.relay)]) at hm
  split at hm
  · cases hm
  · cases hm with
    | head => exact objGood_mk trivial (fun i hi => by cases hi) h.relay
    | tail _ hm => cases hm

/-- A tick of node `v` whose selected duties all keep the invariant in one phase. -/
theorem Inv.tick {ph : Bool} {v : V2} {nd : Model.Node P2}
    (h : Inv b it k ph T (Rs R nd.seen) nd.st)
    {t : Nat} (hT : T ≤ t) (ht : ph = true → 4 ≤ (t : Time) ∧ (t : Time) ≤ 5)
    (hs0 : ph = false → sp2.slot t = 0 ∨ (t : Int) = 4)
    (hds : ∀ d ∈ P2.duties t, base2.ownKey v ∈ base2.sel (P2.role d) → ∀ (R : Req) (L : Loc),
      Inv b it k ph t R L → Inv b it k ph t R (P2.act L d).1 ∧ OutGood b it ph R (P2.act L d).2) :
    Inv b it k ph t (Rs R (base2.tick nd v t).1.seen) (base2.tick nd v t).1.st ∧
      ∀ o ∈ (base2.tick nd v t).2, ObjGood b it ph o := by
  rw [Run.tick_of_awake _ _ _ _ rfl]
  have h1 : Inv b it k ph t (Rs R nd.seen) (P2.clock nd.st t (mempool base2.inbox v t)) :=
    h.clock hT ht
  obtain ⟨h2, h3⟩ := Inv.runDuties hs0 (P2.duties t) hds
    ⟨P2.clock nd.st t (mempool base2.inbox v t), nd.seen⟩ h1
  obtain ⟨h4, h5⟩ := Inv.releaseAll hs0 _ _ _ h2.gossip h2
  refine ⟨h4, fun o ho => ?_⟩
  rcases List.mem_append.1 ho with ho | ho
  · exact h3 o ho
  · exact h2.gossip o (h5 o ho)

/-- A tick as `Inv.tick`, recording after the clock the snapshot of the held envelopes. -/
theorem Inv.tick_snap {ph : Bool} {v : V2} {nd : Model.Node P2}
    (h : Inv b it k ph T (Rs R nd.seen) nd.st)
    {t : Nat} (hT : T ≤ t) (ht : ph = true → 4 ≤ (t : Time) ∧ (t : Time) ≤ 5)
    (hs0 : ph = false → sp2.slot t = 0 ∨ (t : Int) = 4)
    (hds : ∀ d ∈ P2.duties t, base2.ownKey v ∈ base2.sel (P2.role d) → ∀ (R : Req) (L : Loc),
      Inv b it k ph t R L → Inv b it k ph t R (P2.act L d).1 ∧ OutGood b it ph R (P2.act L d).2) :
    Inv b it k ph t (Rs {R with envT := (t : Time), envs := nd.st.node.ac.envelopes}
        (base2.tick nd v t).1.seen) (base2.tick nd v t).1.st ∧
      ∀ o ∈ (base2.tick nd v t).2, ObjGood b it ph o := by
  rw [Run.tick_of_awake _ _ _ _ rfl]
  have h1 : Inv b it k ph t (Rs {R with envT := (t : Time), envs := nd.st.node.ac.envelopes}
      nd.seen) (P2.clock nd.st t (mempool base2.inbox v t)) :=
    (h.clock hT ht).addSnap
  obtain ⟨h2, h3⟩ := Inv.runDuties hs0 (P2.duties t) hds
    ⟨P2.clock nd.st t (mempool base2.inbox v t), nd.seen⟩ h1
  obtain ⟨h4, h5⟩ := Inv.releaseAll hs0 _ _ _ h2.gossip h2
  refine ⟨h4, fun o ho => ?_⟩
  rcases List.mem_append.1 ho with ho | ho
  · exact h3 o ho
  · exact h2.gossip o (h5 o ho)

/-- The receive duty right after a delivery processes the delivered object at its time. -/
theorem act_receive_deliver (L : Loc) (hp : L.pending = []) (o : Wire.Object pub2.n)
    (ds : List (Wire.Item pub2.n × Nat)) (t : Time) :
    P2.act (P2.process L o ds) (.receive t) =
      let U := Family.process {L with relay := [], time := t, pending := []} o ds
      ({U with outbox := []}, U.outbox) := by
  change Family.act {L with relay := [], pending := L.pending ++ [(o, ds)]} (.receive t) = _
  rw [hp]; rfl

theorem deliverDuties_eq (t : Time) :
    P2.deliverDuties t = ([.receive t, .release] : List P2.Duty) := rfl

/-- The node a delivery processes the object from: relay cleared, at the delivery time. -/
abbrev deliveryState (L : Loc) (t : Time) : Loc := {L with relay := [], time := t, pending := []}

theorem Inv.atDelivery {ph : Bool} {nd : Model.Node P2} (h : Inv b it k ph T (Rs R nd.seen) nd.st)
    {o : P2.Object} {t : Time} (hT : T ≤ t) (ht : ph = true → 4 ≤ t ∧ t ≤ 5) :
    Inv b it k ph t (Rs R (nd.seen ++ [o])) (deliveryState nd.st t) :=
  { h.objs_mono (closure_mono fun _ hx => List.mem_append_left _ hx) with
    now := rfl
    time := ht
    pending := rfl
    relay := fun _ ho => absurd ho List.not_mem_nil
    obsT := fun e he => (h.obsT e he).trans (h.now ▸ hT)
    envT := h.envT.trans (h.now ▸ hT)
    envLe := fun e he => (h.envLe e he).trans (h.now ▸ hT)
    syncR := fun _ ho => absurd ho List.not_mem_nil }

/-- A delivery to node `v`, given the invariant (for requirements `R'`) after processing the
delivered object: the delivery duties and gossip keep it. -/
theorem Inv.deliver_of {ph : Bool} {v : V2} {nd : Model.Node P2} (hp : nd.st.pending = [])
    {o : P2.Object} {t : Time} {R' : Req} (hs0 : ph = false → sp2.slot t = 0 ∨ t = 4)
    (hU : Inv b it k ph t (Rs R' (nd.seen ++ [o]))
      (Family.process (deliveryState nd.st t) o (digests hash2 o))) :
    Inv b it k ph t (Rs R' (base2.deliver nd v o t).1.seen) (base2.deliver nd v o t).1.st ∧
      ∀ o' ∈ (base2.deliver nd v o t).2, ObjGood b it ph o' := by
  rw [Run.deliver_eq, deliverDuties_eq]
  erw [Run.runDuties_cons, Run.runDuties_cons, Run.runDuties_nil]
  have hsel : ∀ d : P2.Duty, P2.role d = .localDuty ∨ P2.role d = .builder →
      base2.ownKey v ∈ base2.sel (P2.role d) := fun d hd => by
    rcases hd with hd | hd <;> rw [hd] <;> exact Finset.mem_univ _
  have hrecv : Inv b it k ph t (Rs R' (nd.seen ++ [o]))
        (P2.act (P2.process nd.st o (digests base2.hash o)) (.receive t)).1 ∧
      OutGood b it ph (Rs R' (nd.seen ++ [o]))
        (P2.act (P2.process nd.st o (digests base2.hash o)) (.receive t)).2 := by
    erw [act_receive_deliver _ hp]; exact ⟨hU.flush, hU.outbox_good⟩
  obtain ⟨h1, g1⟩ := Inv.dutyStep (d := .receive t) (v := v)
    (nd := ⟨P2.process nd.st o (digests base2.hash o), nd.seen ++ [o]⟩) hs0
    (fun hk => absurd (hsel _ (Or.inl rfl)) hk) (fun _ => hrecv)
  obtain ⟨h2, g2⟩ := Inv.dutyStep (d := .release) (v := v) hs0 (fun _ => h1)
    (fun _ => h1.act_release)
  obtain ⟨h3, g3⟩ := Inv.releaseAll hs0 _ _ _ h2.gossip h2
  refine ⟨h3, fun o' ho' => ?_⟩
  simp only [List.append_nil, List.mem_append] at ho'
  rcases ho' with (ho' | ho') | ho'
  · exact g1 o' ho'
  · exact g2 o' ho'
  · exact h2.gossip o' (g3 o' ho')

/-- A delivery to node `v` of a good object keeps the invariant. -/
theorem Inv.deliver {ph : Bool} {v : V2} {nd : Model.Node P2}
    (h : Inv b it k ph T (Rs R nd.seen) nd.st) {o : P2.Object} (ho : ObjGood b it ph o) {t : Time}
    (hT : T ≤ t) (ht : ph = true → 4 ≤ t ∧ t ≤ 5) (hs0 : ph = false → sp2.slot t = 0 ∨ t = 4) :
    Inv b it k ph t (Rs R (base2.deliver nd v o t).1.seen) (base2.deliver nd v o t).1.st ∧
      ∀ o' ∈ (base2.deliver nd v o t).2, ObjGood b it ph o' :=
  Inv.deliver_of h.pending hs0
    ((h.atDelivery hT ht).process ho (parts_mem_closure nd.seen o) (digests_ok o) hs0)

/-! ## Recording more requirements -/

theorem Inv.addBlock {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {e : Blk × Time}
    (he : e ∈ L.node.ac.blocks) (hfix : eraseBlock e.1 = e.1) :
    Inv b it k ph T {R with blocks := e :: R.blocks} L :=
  { h with
    reqFix := fun e' he' => by
      rcases List.mem_cons.1 he' with rfl | he'
      · exact hfix
      · exact h.reqFix e' he'
    reqB := fun e' he' => by
      rcases List.mem_cons.1 he' with rfl | he'
      · exact he
      · exact h.reqB e' he' }

theorem Inv.addObs {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {e : SampleObs × Time}
    (he : e ∈ L.node.ac.observations) : Inv b it k ph T {R with obs := e :: R.obs} L :=
  { h with
    reqO := fun e' he' => by
      rcases List.mem_cons.1 he' with rfl | he'
      · exact he
      · exact h.reqO e' he' }

theorem Inv.addOffer {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {x : Bid pub2.n}
    (hx : x ∈ L.node.ac.offers) : Inv b it k ph T {R with offers := x :: R.offers} L :=
  { h with
    reqOffers := fun x' hx' => by
      rcases List.mem_cons.1 hx' with rfl | hx'
      · exact hx
      · exact h.reqOffers x' hx' }

theorem Inv.addOffered {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {x : Bid pub2.n × Nat}
    (hx : x ∈ L.offered) : Inv b it k ph T {R with offered := x :: R.offered} L :=
  { h with
    reqOffered := fun x' hx' => by
      rcases List.mem_cons.1 hx' with rfl | hx'
      · exact hx
      · exact h.reqOffered x' hx' }

theorem Inv.addSeen {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {o : Wire.Object pub2.n}
    (ho : o ∈ L.seen) : Inv b it k ph T {R with seen := o :: R.seen} L :=
  { h with
    reqSeen := fun o' ho' => by
      rcases List.mem_cons.1 ho' with rfl | ho'
      · exact ho
      · exact h.reqSeen o' ho' }

theorem Inv.addEnv {ph : Bool} {L : Loc} (h : Inv b it k ph T R L) {e : Envelope pub2.n × Time}
    (he : e ∈ L.node.ac.envelopes) : Inv b it k ph T {R with envReq := e :: R.envReq} L :=
  { h with
    reqE := fun e' he' => by
      rcases List.mem_cons.1 he' with rfl | he'
      · exact he
      · exact h.reqE e' he' }

end Consensus.EpbsGoldilocks.MultiNode
