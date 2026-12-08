module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.LongRun.Handlers

@[expose] public section

/-! # The long two-validator run: the proposal and the engine steps

`itemOf L s`: the item the node proposes at slot `s` from state `L`; from a phase-0 state it
binds genesis EMPTY with the empty attestation list (`itemOf_ok`). The engine's release, duty,
gossip and tick steps keep the invariant when every candidate is good (`Inv.releaseAll`,
`Inv.dutyStep`, `Inv.runDuties`). -/

namespace Consensus.EpbsGoldilocks.MultiNode.LongRun

open Goldilocks Kit Model

variable {it : Wire.Item pub1.n} {T : Time} {R : Req}

/-- Only the AC state changes. -/
theorem Inv.setAC {ph : Bool} {L : Loc} (h : Inv it ph T R L) {A : State sp1.n}
    (hc : Clean 0 (FOK (blk it)) A)
    (hb : ∀ e ∈ A.blocks, e = (G1, 0) ∨ (ph = true ∧ e.1 = blk it ∧ 4 ≤ e.2))
    (hl : ph = false → A.locks = []) (hv : ph = false → ∀ e ∈ A.heads, e.1.slot = 0)
    (hk : ObsKeep L.time L.node.ac A) (hr : ∀ e ∈ R.blocks, e ∈ A.blocks)
    (hob : ObsFrom (fun _ => False) L.node.ac A) (hen : EnvFrom (fun _ => False) L.time L.node.ac A)
    (hek : EnvKeep L.node.ac A) (hof : OfferKeep (fun b => b.builder = k0) L.node.ac A) :
    Inv it ph T R {L with node := {L.node with ac := A}} :=
  { h with
    offk := ⟨hof.1.trans h.offk.1, fun b hb => (hof.2.2 b hb).elim (h.offk.2 b) id⟩
    clean := hc
    blocks := hb
    locks := hl
    votes0 := hv
    rt := hk.1.trans h.rt
    obsT := fun e he => (hk.2.2 e he).elim (h.obsT e) le_of_eq
    obs := fun e he => (hob e he).elim (h.obs e) False.elim
    env := fun e he => (hen e he).elim (h.env e) fun hx => hx.1.elim
    envLe := fun e he => (hen e he).elim (h.envLe e) fun hx => hx.1.elim
    stamped := fun e he => (hen e he).elim (fun h' => (h.stamped e h').imp fun _ hu => hk.2.1 _ hu)
      fun hx => hx.1.elim
    reqB := hr
    reqO := fun e he => hk.2.1 e (h.reqO e he)
    reqE := fun e he => hek e (h.reqE e he) }

/-- The proposal duty's AC result. -/
noncomputable abbrev propRes (L : Loc) :=
  AC.proposal sp1 (eraseState L.node.ac) (eraseFrame (Node.frame L.node)) L.time

/-- The item proposed at slot `s` from `L` (a fixed EMPTY-binding item if there is none). -/
noncomputable def itemOf (L : Loc) (s : Nat) : Wire.Item pub1.n :=
  match (propRes L).2 with
  | some (d, hd) =>
    let evidence := AC.proposalEvidence sp1 (eraseState L.node.ac)
      (eraseFrame (Node.frame L.node)) L.time
    ⟨Wire.parentRef ep1.genesisRoot d.head.root, s, L.node.ac.input,
      L.node.fg.proposalAttestations d.head, {hd with paymentEvidence := evidence}⟩
  | none => ⟨none, 1, 0, [], ⟨none, ⟨1, k0, 0, 0⟩, ⟨∅, ∅⟩, []⟩⟩

/-- From a phase-0 state, the slot-1 item binds genesis EMPTY. -/
theorem itemOf_ok {it' : Wire.Item pub1.n} {L : Loc} (h : Inv it' false T R L)
    (hs : sp1.slot L.time = 1) : ItemOK (itemOf L 1) := by
  unfold itemOf
  split
  · rename_i d hd heq
    have hfg := h.fg0 rfl
    have htree : ∀ C ∈ (eraseFrame (Node.frame L.node)).tree, C.root = 0 := by
      intro C hC; rw [Node.frame, hfg] at hC; rw [frame_st0 hC]; rfl
    obtain ⟨hpp, hhead⟩ := proposal_parent (sp := sp1) h.clean.erase.env (h.locks rfl) htree heq
    have hgood := (h.clean.erase.proposal (Φ := eraseFrame (Node.frame L.node)) (t := L.time)
      (by rw [Node.frame, hfg]; exact fok_st0 _ _)).2 d hd heq
    have hroot : d.head.root = 0 := by
      rcases hhead with hm | hm
      · exact htree _ hm
      · rw [hm, Node.frame, hfg]; rfl
    have hbid := proposal_bid (sp := sp1) heq (fun b hb => (h.offk.2 b hb).trans h.offk.1.symm)
    refine ⟨?_, rfl, ?_, hpp, hgood, ?_⟩
    · simp [hroot, Wire.parentRef, ep1]
    · rw [hfg]; rfl
    · rw [hbid, hs, show (eraseState L.node.ac).proposerKey = k0 from h.offk.1]; rfl
  · exact ⟨rfl, rfl, rfl, rfl, by simp, rfl⟩

theorem Inv.act_propose {L : Loc} {s : Nat} (h : Inv (itemOf L s) true T R L) :
    Inv (itemOf L s) true T R (Family.act L (.propose s)).1 ∧
      OutGood (itemOf L s) true R (Family.act L (.propose s)).2 := by
  have hF := h.frame
  have hp := h.clean.erase.proposal (Φ := eraseFrame (Node.frame L.node)) (t := L.time) hF.1
  have hN := h.setAC hp.1 (by rw [blocks_proposal]; exact h.erase) (by simp) (by simp)
    (obsKeep_step L.key L.node.ac (Node.frame L.node) L.time .proposal (fun h => by cases h))
    (fun e he => by rw [blocks_proposal]; exact h.reqB_erase e he)
    ((obsFrom_step L.key L.node.ac (Node.frame L.node) L.time .proposal).mono
      (by rintro _ ⟨_, ⟨⟩, _⟩))
    ((envFrom_step L.key L.node.ac (Node.frame L.node) L.time .proposal).mono (by rintro _ ⟨⟩))
    (envKeep_step L.key L.node.ac (Node.frame L.node) L.time .proposal)
    ((offerKeep_step L.key L.node.ac (Node.frame L.node) L.time .proposal).mono (by rintro _ ⟨⟩))
  simp only [Family.act]
  split
  · exact ⟨hN, by simp [OutGood]⟩
  · rename_i d hd heq
    refine ⟨hN, fun c hc => ?_⟩
    rw [List.mem_singleton] at hc; subst hc
    refine ⟨⟨rfl, ?_⟩, fun o ho => h.seen o (List.mem_filter.1 ho).1⟩
    unfold itemOf
    rw [show (propRes L).2 = some (d, hd) from heq]

/-! ## Engine steps -/

theorem digests_ok (o : P1.Object) : ∀ i d, (i, d) ∈ digests (P := P1) hash1 o → d = hash1 i := by
  intro i d h
  obtain ⟨_, -, hx⟩ := List.mem_map.1 h
  cases hx; rfl

theorem objGood_mk {ph : Bool} {a : Auth pub1.n Role}
    {m : Model.Msg (Wire.Item pub1.n) (Wire.Body pub1.n)}
    {cs : List (Wire.Object pub1.n)} (hm : MsgGood it ph m) (hcs : ∀ o ∈ cs, ObjGood it ph o)
    (ha : ∀ i, m = .item i → a = .signed k0 (.proposer 1)) :
    ObjGood it ph (Obj.mk a m cs) := by
  intro x hx
  rw [Obj.parts_eq] at hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨hm, ha⟩
  · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    exact hcs c hc x hx


/-- The objects the engine node has seen, as the sync set. -/
def Rs (R : Req) (seen : List P1.Object) : Req := {R with objs := {x | x ∈ closure seen}}

theorem Inv.objs_mono {ph : Bool} {L : Loc} (h : Inv it ph T R L) {S : Set (Wire.Object pub1.n)}
    (hS : R.objs ⊆ S) : Inv it ph T {R with objs := S} L :=
  { h with
    syncS := fun o ho => hS (h.syncS o ho)
    syncR := fun o ho => hS (h.syncR o ho)
    syncO := fun c hc o ho => hS (h.syncO c hc o ho) }

theorem closure_mono {l l' : List P1.Object} (h : ∀ x ∈ l, x ∈ l') :
    ∀ x ∈ closure l, x ∈ closure l' := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  exact List.mem_flatMap.2 ⟨y, h y hy, hx⟩

theorem parts_mem_closure (seen : List P1.Object) (c : P1.Object) :
    ∀ x ∈ c.parts, x ∈ closure (seen ++ [c]) :=
  fun _ hx => List.mem_flatMap.2 ⟨c, List.mem_append_right _ List.mem_cons_self, hx⟩

/-- Releasing good candidates records each released one and keeps the invariant. -/
theorem Inv.releaseAll {ph : Bool} (hs0 : ph = false → sp1.slot T = 0 ∨ T = 4) :
    ∀ (cs : List P1.Object) (nd : Model.Node P1), (∀ c ∈ cs, ObjGood it ph c) →
      Inv it ph T (Rs R nd.seen) nd.st →
      Inv it ph T (Rs R (releaseAll P1 hash1 (run1.ownKey 0) nd cs).1.seen)
        (releaseAll P1 hash1 (run1.ownKey 0) nd cs).1.st ∧
        ∀ o ∈ (releaseAll P1 hash1 (run1.ownKey 0) nd cs).2, o ∈ cs := by
  intro cs
  induction cs with
  | nil => intro nd _ h; exact ⟨h, by simp [Model.releaseAll]⟩
  | cons c cs ih =>
    intro nd hcs h
    have hc := hcs c List.mem_cons_self
    have hcs' : ∀ c ∈ cs, ObjGood it ph c := fun c' h' => hcs c' (List.mem_cons_of_mem _ h')
    simp only [Model.releaseAll]
    split
    · have hm : Inv it ph T (Rs R (nd.seen ++ [c])) nd.st :=
        h.objs_mono (closure_mono fun x hx => List.mem_append_left _ hx)
      have h' : Inv it ph T (Rs R (nd.seen ++ [c])) (P1.recordOwn nd.st c (digests hash1 c)) :=
        hm.recordOwn hc (parts_mem_closure nd.seen c) (digests_ok c) hs0
      obtain ⟨h1, h2⟩ := ih ⟨_, nd.seen ++ [c]⟩ hcs' h'
      refine ⟨h1, fun o ho => ?_⟩
      rcases List.mem_cons.1 ho with rfl | ho
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h2 o ho)
    · obtain ⟨h1, h2⟩ := ih nd hcs' h
      exact ⟨h1, fun o ho => List.mem_cons_of_mem _ (h2 o ho)⟩

/-- One duty, given that its `act` keeps the invariant with good candidates. -/
theorem Inv.dutyStep {ph : Bool} (hs0 : ph = false → sp1.slot T = 0 ∨ T = 4) {nd : Model.Node P1}
    (h : Inv it ph T (Rs R nd.seen) nd.st) {d : P1.Duty}
    (hd' : run1.ownKey 0 ∈ run1.sel (P1.role d) → Inv it ph T (Rs R nd.seen) (P1.act nd.st d).1 ∧
      OutGood it ph (Rs R nd.seen) (P1.act nd.st d).2) :
    Inv it ph T (Rs R (run1.dutyStep 0 nd d).1.seen) (run1.dutyStep 0 nd d).1.st ∧
      ∀ o ∈ (run1.dutyStep 0 nd d).2, ObjGood it ph o := by
  unfold Run.dutyStep
  split
  · rename_i hk
    have hd := hd' hk
    have hcs : ∀ c ∈ run1.signedCandidate 0 d (P1.act nd.st d).2, ObjGood it ph c := by
      intro c hc
      unfold Run.signedCandidate at hc
      simp only [hk, ↓reduceIte] at hc
      obtain ⟨⟨m, cs⟩, hm, hfa⟩ := List.mem_filterMap.1 hc
      dsimp only at hfa
      split at hfa
      · cases hfa
        refine objGood_mk (hd.2 _ hm).1 (fun o ho => (hd.2 _ hm).2 o ho) (fun i hi => ?_)
        have hg := (hd.2 _ hm).1
        subst hi
        obtain ⟨hp, he⟩ := hg
        change Auth.signed (run1.ownKey 0) (Role.proposer i.slot) = _
        rw [he, (h.item hp).slot]; rfl
      · cases hfa
    obtain ⟨h1, h2⟩ := Inv.releaseAll hs0 _ ⟨(P1.act nd.st d).1, nd.seen⟩ hcs hd.1
    exact ⟨h1, fun o ho => hcs o (h2 o ho)⟩
  · exact ⟨h, by simp⟩

/-- A sequence of duties, each keeping the invariant. -/
theorem Inv.runDuties {ph : Bool} (hs0 : ph = false → sp1.slot T = 0 ∨ T = 4) (ds : List P1.Duty)
    (hds : ∀ d ∈ ds, run1.ownKey 0 ∈ run1.sel (P1.role d) → ∀ (R : Req) (L : Loc),
      Inv it ph T R L → Inv it ph T R (P1.act L d).1 ∧ OutGood it ph R (P1.act L d).2) :
    ∀ (r : Model.Node P1 × List P1.Object), Inv it ph T (Rs R r.1.seen) r.1.st →
      (∀ o ∈ r.2, ObjGood it ph o) →
      Inv it ph T (Rs R (ds.foldl (fun r d => let s := run1.dutyStep 0 r.1 d; (s.1, r.2 ++ s.2))
          r).1.seen)
        (ds.foldl (fun r d => let s := run1.dutyStep 0 r.1 d; (s.1, r.2 ++ s.2)) r).1.st ∧
      ∀ o ∈ (ds.foldl (fun r d => let s := run1.dutyStep 0 r.1 d; (s.1, r.2 ++ s.2)) r).2,
        ObjGood it ph o := by
  induction ds with
  | nil => intro r h ho; exact ⟨h, ho⟩
  | cons d ds ih =>
    intro r h ho
    obtain ⟨h1, h2⟩ := Inv.dutyStep hs0 h (fun hk => hds d List.mem_cons_self hk _ r.1.st h)
    refine ih (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) _ h1 fun o ho' => ?_
    rcases List.mem_append.1 ho' with ho' | ho'
    · exact ho o ho'
    · exact h2 o ho'

end Consensus.EpbsGoldilocks.MultiNode.LongRun
