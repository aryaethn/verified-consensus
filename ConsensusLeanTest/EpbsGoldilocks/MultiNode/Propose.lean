module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Events
import ConsensusLean.Lemmas.Model.Candidates

@[expose] public section

/-! # The two-node run: the proposal and its admission by the builder

At its tick of time `4` key `k0` proposes `it2` on `bid1` (`oItem`) and admits `B2` at time `4`
(`tick_propose`). When `oItem` reaches the eager builder `k1` at time `4`, `k1` admits `B2`,
releases the envelope binding it and samples its payload (`deliver_item`). -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks Kit Model

variable {it : Wire.Item pub2.n} {T : Time} {R : Req}

/-- The proposal duty in phase `false` keeps the phase-`false` invariant. -/
theorem Inv.act_propose0 {b : Bid pub2.n} {k : Fin pub2.n} {L : Loc} {s : Nat}
    (h : Inv b it k false T R L) : Inv b it k false T R (Family.act L (.propose s)).1 := by
  have hF := h.frame
  have hp := h.clean.erase.proposal (Φ := eraseFrame (Node.frame L.node)) (t := L.time) hF.1
  have hN := h.setAC hp.1 (by rw [blocks_proposal]; exact h.erase)
    (fun _ => (locks_proposal _ _ _).trans (h.locks rfl))
    (fun _ e he => h.votes0 rfl e (by rwa [heads_proposal] at he))
    (obsKeep_step L.key L.node.ac (Node.frame L.node) L.time .proposal (fun h => by cases h))
    ((offerKeep_step L.key L.node.ac (Node.frame L.node) L.time .proposal).mono
      fun x hx => by cases hx)
    ((obsFrom_step L.key L.node.ac (Node.frame L.node) L.time .proposal).mono
      fun p hp => by cases hp)
    ((envFrom_step L.key L.node.ac (Node.frame L.node) L.time .proposal).mono
      fun p hp => by cases hp)
    (envKeep_step L.key L.node.ac (Node.frame L.node) L.time .proposal)
    (fun e he => by rw [blocks_proposal]; exact h.reqB_erase e he)
  simp only [Family.act]
  split <;> exact hN

theorem act_propose_eq {L : Loc} {s : Nat} (h : L.node.ac.restartTime = ⊥) :
    (Family.act L (.propose s)).2 =
      [(.item (itemOf L s), L.seen.filter fun o => o.auth ≠ .none)] := by
  obtain ⟨⟨d, hd⟩, heq⟩ := propRes_some h
  simp only [Family.act]
  split
  · rename_i hn
    have h' : (propRes L).2 = none := hn
    rw [heq] at h'; cases h'
  · rename_i d' hd' heq'
    unfold itemOf
    rw [show (propRes L).2 = some (d', hd') from heq']

/-- Folding ingest-and-release over good objects of the sync set keeps the invariant. -/
theorem Inv.foldIR {b : Bid pub2.n} {k : Fin pub2.n} {ph : Bool}
    (hs0 : ph = false → sp2.slot T = 0 ∨ T = 4)
    {ds : List (Wire.Item pub2.n × Nat)} (hds : ∀ i d, (i, d) ∈ ds → d = hash2 i) :
    ∀ (l : List (Wire.Object pub2.n)) (u : Loc), (∀ x ∈ l, ObjGood b it ph x ∧ x ∈ R.objs) →
      Inv b it k ph T R u →
      Inv b it k ph T R (l.foldl (fun u x => let v := Family.release (Family.ingest u x ds)
        Family.retry v.pending.length v) u) := by
  intro l
  induction l with
  | nil => intro u _ hu; exact hu
  | cons x l ih =>
    intro u hl hu
    have hv := (hu.ingest (hl x List.mem_cons_self).1 (hl x List.mem_cons_self).2 hds hs0).release
    apply ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    simpa only [hv.pending, List.length_nil, Family.retry] using hv

theorem oItem_good (hcs : ∀ c ∈ cs2, ObjGood bid1 it2 false c) :
    ObjGood bid1 it2 true oItem :=
  objGood_mk ⟨rfl, rfl⟩ (fun _ _ => rfl) (fun c hc => (hcs c hc).mono)

/-- A node in phase `false` at time `4` processes `oItem`: the carried objects, then the item
itself in phase `true`. It admits `B2` at time `4`; `k1` reserves `bid1` for it. -/
theorem process_item {k : Fin pub2.n} {L : Loc} (h : Inv bid1 it2 k false 4 R L)
    (hit : ItemOK bid1 it2) (hbk : bid1.builder = k1) (hbo : oBid ∈ cs2)
    (hcs : ∀ c ∈ cs2, ObjGood bid1 it2 false c) (hoS : ∀ x ∈ oItem.parts, x ∈ R.objs) :
    ∃ U : Loc, Inv bid1 it2 k false 4 R U ∧
      Family.process L oItem (digests (P := P2) hash2 oItemE) =
        Family.release (Family.ingest U oItem (digests (P := P2) hash2 oItemE)) ∧
      Inv bid1 it2 k true 4 R (Family.release (Family.ingest U oItem
        (digests (P := P2) hash2 oItemE))) ∧
      (B2, (4 : Time)) ∈ (Family.ingest U oItem (digests (P := P2) hash2 oItemE)).node.ac.blocks ∧
      (k = k1 → (Family.ingest U oItem (digests (P := P2) hash2 oItemE)).reservations =
        [(bid1, B2.root)]) := by
  let ds := digests (P := P2) hash2 oItemE
  let K := Family.noteProposals L oItem.parts ds
  have hK : Inv bid1 it2 k false 4 R K := h.noteProposals _ _
  unfold Family.process
  rw [show oItem.parts.reverse = (oItem :: cs2.flatMap Obj.parts).reverse from
      congrArg List.reverse (Obj.parts_eq _),
    List.reverse_cons, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  generalize hU : List.foldl _ K (cs2.flatMap Obj.parts).reverse = U
  have hU' : Inv bid1 it2 k false 4 R U := by
    rw [← hU]
    refine Inv.foldIR (fun _ => Or.inr rfl) (digests_ok oItemE) _ _ (fun x hx => ?_) hK
    have hx := List.mem_reverse.1 hx
    obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.1 hx
    refine ⟨(hcs c hc).part hxc, hoS x ?_⟩
    rw [show oItem.parts = oItem :: cs2.flatMap Obj.parts from Obj.parts_eq _]
    exact List.mem_cons_of_mem _ hx
  have hn : oItem ∉ U.seen := fun hm => by
    have := (hU'.seen _ hm).self
    exact absurd this.1 (by decide)
  have hL : Inv bid1 it2 k true 4 R U := hU'.lift (by rw [hU'.now]; decide) hit
  have hI := hL.ingest (oItem_good hcs) (hoS _ (Obj.Contains.refl _)) (digests_ok oItemE)
    (fun h => by cases h)
  obtain ⟨hb, hres⟩ := ingest_item hU' hit hbk hbo hn
  refine ⟨U, hU', ?_, hI.release, hb, hres⟩
  rw [hI.release.pending]
  rfl

theorem signed_item (hs : it2.slot = 1) :
    base2.signedCandidate 0 (.propose 1) [(Msg.item it2, cs2)] = [oItemE] := by
  have : base2.signedCandidate 0 (.propose 1) [(Msg.item it2, cs2)] =
      [.mk (.signed k0 (.proposer it2.slot)) (.item it2) cs2] := rfl
  rw [this, hs]
  rfl

theorem recordOwn_item (L : Loc) (ds : List (Wire.Item pub2.n × Nat)) :
    Family.recordOwn L oItem ds =
      let V := Family.release (Family.ingest (Family.noteProposals L [oItem] ds) oItem ds)
      Family.retry (if L.atTick then 0 else V.pending.length) V := by
  unfold Family.recordOwn; rfl

/-- The proposal duty of `k0` at time `4`: it releases `oItem` and admits `B2` at `4`. -/
theorem dutyStep_propose {nd : Model.Node P2} (h : Inv bid1 it2 k0 false 4 (Rs R nd.seen) nd.st)
    (hst : nd.st = L0t) (hit : ItemOK bid1 it2) (hbk : bid1.builder = k1) (hbo : oBid ∈ cs2) :
    (base2.dutyStep 0 nd (.propose 1)).2 = [oItemE] ∧
      Inv bid1 it2 k0 true 4 (Rs {R with blocks := (B2, 4) :: R.blocks}
        (base2.dutyStep 0 nd (.propose 1)).1.seen) (base2.dutyStep 0 nd (.propose 1)).1.st := by
  have hsel : base2.ownKey 0 ∈ base2.sel (P2.role (.propose 1)) := Finset.mem_singleton_self _
  have hact2 : (P2.act nd.st (.propose 1)).2 = [(.item it2, cs2)] := by
    obtain ⟨st, seen⟩ := nd
    have hrt := h.rt
    change st = L0t at hst
    subst hst
    exact act_propose_eq hrt
  have hcs : ∀ c ∈ cs2, c ∈ nd.st.seen := fun c hc => by
    rw [hst]; exact (List.mem_filter.1 hc).1
  have hrel : (releasable nd.seen oItemE &&
      P2.dependencies.ready (closure nd.seen) oItemE) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨List.all_eq_true.2 fun x hx => decide_eq_true (h.syncS x (hcs x hx)), rfl⟩
  have hA : Inv bid1 it2 k0 false 4 (Rs R (nd.seen ++ [oItemE])) (P2.act nd.st (.propose 1)).1 :=
    h.act_propose0.objs_mono (closure_mono fun x hx => List.mem_append_left _ hx)
  let ds := digests (P := P2) hash2 oItemE
  let K := Family.noteProposals (P2.act nd.st (.propose 1)).1 [oItem] ds
  have hK : Inv bid1 it2 k0 false 4 (Rs R (nd.seen ++ [oItemE])) K := hA.noteProposals _ _
  have hn : oItem ∉ K.seen := fun hm => by
    have := (hK.seen _ hm).self
    exact absurd this.1 (by decide)
  have hI := (hK.lift (by rw [hK.now]; decide) hit).ingest
    (oItem_good fun c hc => h.seen c (hcs c hc))
    (parts_mem_closure nd.seen oItemE _ (Obj.Contains.refl _)) (digests_ok oItemE)
    (fun h => by cases h)
  obtain ⟨hb, -⟩ := ingest_item hK hit hbk hbo hn
  erw [Run.dutyStep_eq, ite_eq_left_of_eq_true _ _ (eq_true hsel), hact2, signed_item hit.slot]
  simp only [Model.releaseAll]
  erw [ite_eq_left_of_eq_true _ _ (eq_true hrel)]
  refine ⟨rfl, ?_⟩
  have e : P2.recordOwn (P2.act nd.st (.propose 1)).1 oItemE (digests base2.hash oItemE) =
      Family.release (Family.ingest K oItem ds) := by
    refine (recordOwn_item _ _).trans ?_
    dsimp only
    have hp := hI.release.pending
    erw [hp]
    simp only [List.length_nil, ite_self, Family.retry]
    rfl
  have hfin := hI.release.addBlock (R := Rs R (nd.seen ++ [oItemE]))
    (by rw [release_node]; exact hb) rfl
  exact e ▸ hfin

/-- `k0`'s tick of time `4`: it proposes `it2` (`oItem`), which is good, and admits `B2`. -/
theorem tick_propose (h : Inv bid1 it2 k0 false 3 (Rs R (runB.stateBefore 9 0).seen)
      (runB.stateBefore 9 0).st)
    (hbm : bid1 ∈ R.offers) (hbo : oBid ∈ R.seen) (hbk : bid1.builder = k1) :
    ItemOK bid1 it2 ∧ oBid ∈ cs2 ∧ (∀ c ∈ cs2, ObjGood bid1 it2 false c) ∧
    Inv bid1 it2 k0 true 4 (Rs {R with blocks := (B2, 4) :: R.blocks}
        (base2.tick (runB.stateBefore 9 0) 0 (4 : Nat)).1.seen)
      (base2.tick (runB.stateBefore 9 0) 0 (4 : Nat)).1.st ∧
    (∀ o ∈ (base2.tick (runB.stateBefore 9 0) 0 (4 : Nat)).2, ObjGood bid1 it2 true o) ∧
    oItemE ∈ (base2.tick (runB.stateBefore 9 0) 0 (4 : Nat)).2 := by
  have hs4 : false = false → sp2.slot ((4 : Nat) : Int) = 0 ∨ ((4 : Nat) : Int) = 4 :=
    fun _ => Or.inr rfl
  have hs4' : true = false → sp2.slot ((4 : Nat) : Int) = 0 ∨ ((4 : Nat) : Int) = 4 :=
    fun h => by cases h
  have h0 : Inv bid1 it2 k0 false 4 (Rs R nd0c.seen) nd0c.st := h.clock (by decide) (by simp)
  obtain ⟨h1, g1⟩ := Inv.dutyStep (v := 0) (d := .tick ((4 : Nat) : Int)) hs4 (fun _ => h0)
    (fun _ => h0.act_tick hs4)
  have hL0t : (base2.dutyStep 0 nd0c (.tick ((4 : Nat) : Int))).1.st = L0t := rfl
  have hit : ItemOK bid1 it2 := itemOf_ok h1 (by rw [← hL0t, h1.now]; decide)
    (h1.reqOffers _ hbm) rfl hbk
  have hbo' : oBid ∈ cs2 := List.mem_filter.2 ⟨h1.reqSeen _ hbo, by decide⟩
  have hcs : ∀ c ∈ cs2, ObjGood bid1 it2 false c := fun c hc => h1.seen c (List.mem_filter.1 hc).1
  obtain ⟨r2, h2⟩ := dutyStep_propose h1 hL0t hit hbk hbo'
  refine ⟨hit, hbo', hcs, ?_⟩
  rw [Run.tick_of_awake _ _ _ _ rfl, duties4]
  erw [Run.runDuties_cons, Run.runDuties_cons, Run.runDuties_cons, Run.runDuties_cons,
    Run.runDuties_cons, Run.runDuties_cons, Run.runDuties_nil]
  obtain ⟨h3, g3⟩ := Inv.dutyStep (v := 0) (d := .receive ((4 : Nat) : Int)) hs4' (fun _ => h2)
    (fun _ => h2.act_receive)
  obtain ⟨h4, g4⟩ := Inv.dutyStep (v := 0) (d := .release) hs4' (fun _ => h3)
    (fun _ => h3.act_release)
  obtain ⟨h5, g5⟩ := Inv.dutyStep (v := 0) (d := .attest) hs4' (fun _ => h4)
    (fun _ => h4.act_attest)
  obtain ⟨h6, g6⟩ := Inv.dutyStep (v := 0) (d := .retry) hs4' (fun _ => h5)
    (fun _ => h5.act_retry)
  obtain ⟨h7, g7⟩ := Inv.releaseAll hs4' _ _ _ h6.gossip h6
  refine ⟨h7, fun o ho => ?_, ?_⟩
  · simp only [List.append_nil, List.mem_append] at ho
    rcases ho with (ho | ho | ho | ho | ho | ho) | ho
    · exact (g1 o ho).mono
    · erw [r2] at ho
      obtain rfl := List.mem_singleton.1 ho
      exact oItem_good hcs
    · exact g3 o ho
    · exact g4 o ho
    · exact g5 o ho
    · exact g6 o ho
    · exact h6.gossip o (g7 o ho)
  · simp only [List.append_nil, List.mem_append]
    exact Or.inl (Or.inr (Or.inl (by erw [r2]; exact List.mem_singleton_self _)))

theorem not_mem_carried {n : Nat} {Role Item Body : Type} (o : Obj n Role Item Body) :
    o ∉ o.carried := fun h => by
  have h1 := List.sizeOf_lt_of_mem h
  have h2 := Obj.carried_size_lt o
  omega

set_option maxHeartbeats 800000 in
-- The receive step releases the outbox, then the forwarding queue: matching the node after both
-- batches and the release duty takes between 400k and 800k heartbeats.
/-- The delivery of `oItem` to `k1` at time `4`: `k1` admits `B2`, releases an envelope binding it
and samples its payload by time `4`. -/
theorem deliver_item {nd : Model.Node P2} (h : Inv bid1 it2 k1 false 4 (Rs R nd.seen) nd.st)
    (hit : ItemOK bid1 it2) (hbk : bid1.builder = k1) (hbo : oBid ∈ cs2)
    (hcs : ∀ c ∈ cs2, ObjGood bid1 it2 false c) (hoff : (bid1, bid1.digest) ∈ R.offered) :
    ∃ u ≤ (4 : Time), ∃ cs : List (Wire.Object pub2.n),
      Inv bid1 it2 k1 true 4
        (Rs {R with
            blocks := (B2, 4) :: R.blocks
            obs := (payloadId B2, u) :: R.obs
            envReq := (P2env, 4) :: R.envReq}
          (base2.deliver nd 1 oItemE ((4 : Nat) : Int)).1.seen)
        (base2.deliver nd 1 oItemE ((4 : Nat) : Int)).1.st ∧
      (∀ o ∈ (base2.deliver nd 1 oItemE ((4 : Nat) : Int)).2, ObjGood bid1 it2 true o) ∧
      oEnvE cs ∈ (base2.deliver nd 1 oItemE ((4 : Nat) : Int)).2 := by
  have hs4' : true = false → sp2.slot ((4 : Nat) : Int) = 0 ∨ ((4 : Nat) : Int) = 4 :=
    fun h => by cases h
  have hL0 := h.atDelivery (o := oItemE) (t := ((4 : Nat) : Int)) le_rfl (fun h => by cases h)
  obtain ⟨U, hU, heq, hI, hb, hres⟩ := process_item hL0 hit hbk hbo hcs
    (parts_mem_closure nd.seen oItemE)
  have hW := (hU.lift (by rw [hU.now]; decide) hit).ingest (oItem_good hcs)
    (parts_mem_closure nd.seen oItemE _ (Obj.Contains.refl _)) (digests_ok oItemE)
    (fun h => by cases h)
  have hrel : (Family.ingest U oItem (digests (P := P2) hash2 oItemE)).released = [] :=
    (released_ingest _ _ _).trans (hU.released0 rfl)
  obtain ⟨cs, hcs, hcsm⟩ := release_env hW hb hrel (hres rfl) (hW.reqOffered _ hoff) hbk
  let R' : Req := {R with blocks := (B2, 4) :: R.blocks}
  have hV : Inv bid1 it2 k1 true 4 (Rs R' (nd.seen ++ [oItemE]))
      (Family.process (deliveryState nd.st ((4 : Nat) : Int)) oItem
        (digests (P := P2) hash2 oItemE)) := by
    rw [heq]; exact hI.addBlock (by rw [release_node]; exact hb) rfl
  have hVo : (Model.Msg.data (.ac (.envelope P2env)), cs) ∈
      (Family.process (deliveryState nd.st ((4 : Nat) : Int)) oItem
        (digests (P := P2) hash2 oItemE)).outbox := by
    rw [heq]; exact hcsm
  have hrecv : Inv bid1 it2 k1 true 4 (Rs R' (nd.seen ++ [oItemE]))
        (P2.act (P2.process nd.st oItemE (digests base2.hash oItemE)) (.receive 4)).1 ∧
      OutGood bid1 it2 true (Rs R' (nd.seen ++ [oItemE]))
        (P2.act (P2.process nd.st oItemE (digests base2.hash oItemE)) (.receive 4)).2 := by
    erw [act_receive_deliver _ h.inbox]; exact ⟨hV.flush, hV.outbox_good⟩
  let X := Family.process (deliveryState nd.st ((4 : Nat) : Int)) oItem
    (digests (P := P2) hash2 oItemE)
  have hout : (P2.act (P2.process nd.st oItemE (digests base2.hash oItemE)) (.receive 4)).2 =
      X.outbox ++ X.forwards.map Family.forwardCandidate := by
    erw [act_receive_deliver _ h.inbox]
    rfl
  have hsel : base2.ownKey 1 ∈ base2.sel (P2.role (.receive ((4 : Nat) : Int))) :=
    Finset.mem_univ _
  have hsplit : base2.signedCandidate 1 (.receive ((4 : Nat) : Int))
      (P2.act (P2.process nd.st oItemE (digests base2.hash oItemE)) (.receive 4)).2 =
      base2.signedCandidate 1 (.receive ((4 : Nat) : Int)) X.outbox ++
        base2.signedCandidate 1 (.receive ((4 : Nat) : Int))
          (X.forwards.map Family.forwardCandidate) := by
    rw [hout]
    unfold Run.signedCandidate
    rw [ite_eq_left_of_eq_true _ _ (eq_true hsel), ite_eq_left_of_eq_true _ _ (eq_true hsel),
      ite_eq_left_of_eq_true _ _ (eq_true hsel)]
    exact List.filterMap_append
  have hcands := signed_good (v := 1) (d := .receive ((4 : Nat) : Int)) hrecv.1.item hrecv.2
  have hgood : ∀ c ∈ base2.signedCandidate 1 (.receive ((4 : Nat) : Int)) X.outbox ++
      base2.signedCandidate 1 (.receive ((4 : Nat) : Int)) (X.forwards.map Family.forwardCandidate),
      ObjGood bid1 it2 true c := fun c hc => hcands c (hsplit ▸ hc)
  have hrel : ∀ c ∈ base2.signedCandidate 1 (.receive ((4 : Nat) : Int)) X.outbox,
      releasable (nd.seen ++ [oItemE]) c = true := by
    intro c hc
    obtain ⟨m, cs', hm, -, -, rfl⟩ := base2.mem_signedCandidate.1 hc
    exact List.all_eq_true.2 fun x hx => decide_eq_true (hV.syncO _ hm x hx)
  have hin : oEnvE cs ∈ base2.signedCandidate 1 (.receive ((4 : Nat) : Int)) X.outbox :=
    (base2.mem_signedCandidate).2 ⟨Msg.data (Wire.Body.ac (Message.envelope P2env)), cs, hVo,
      Finset.mem_univ _, Finset.mem_univ _, rfl⟩
  obtain ⟨u, hu, h1, r1⟩ := releaseAll_env (R := R') List.mem_cons_self hbk _
    ⟨(P2.act (P2.process nd.st oItemE (digests base2.hash oItemE)) (.receive 4)).1,
      nd.seen ++ [oItemE]⟩ (fun c hc => hgood c (List.mem_append_left _ hc)) hrel
    hrecv.1 hin (fun hm => by
      exfalso
      have hseen :
          (P2.act (P2.process nd.st oItemE (digests base2.hash oItemE)) (.receive 4)).1.seen =
          (Family.process (deliveryState nd.st ((4 : Nat) : Int)) oItem
            (digests (P := P2) hash2 oItemE)).seen := by
        erw [act_receive_deliver _ h.inbox]; rfl
      erw [hseen, heq, release_seen] at hm
      have hc : oEnv cs ∈ (Family.ingest U oItem (digests (P := P2) hash2 oItemE)).seen.filter
          (fun o => o.auth ≠ .none) := List.mem_filter.2 ⟨hm, decide_eq_true (fun h => by cases h)⟩
      rw [← hcs] at hc
      exact not_mem_carried (oEnv cs) hc)
  obtain ⟨h1', r1'⟩ := Inv.releaseAll hs4' _ _ _
    (fun c hc => hgood c (List.mem_append_right _ hc)) h1
  refine ⟨u, hu, cs, ?_⟩
  rw [Run.deliver_eq, deliverDuties_eq]
  erw [Run.runDuties_cons, Run.runDuties_cons, Run.runDuties_nil]
  have hd1 : base2.dutyStep 1 ⟨P2.process nd.st oItemE (digests base2.hash oItemE),
      nd.seen ++ [oItemE]⟩ (.receive ((4 : Nat) : Int)) =
      ((releaseAll P2 hash2 (base2.ownKey 1) (releaseAll P2 hash2 (base2.ownKey 1)
        ⟨(P2.act (P2.process nd.st oItemE (digests base2.hash oItemE)) (.receive 4)).1,
          nd.seen ++ [oItemE]⟩ (base2.signedCandidate 1 (.receive ((4 : Nat) : Int)) X.outbox)).1
        (base2.signedCandidate 1 (.receive ((4 : Nat) : Int))
          (X.forwards.map Family.forwardCandidate))).1,
      (releaseAll P2 hash2 (base2.ownKey 1)
        ⟨(P2.act (P2.process nd.st oItemE (digests base2.hash oItemE)) (.receive 4)).1,
          nd.seen ++ [oItemE]⟩ (base2.signedCandidate 1 (.receive ((4 : Nat) : Int)) X.outbox)).2 ++
      (releaseAll P2 hash2 (base2.ownKey 1) (releaseAll P2 hash2 (base2.ownKey 1)
        ⟨(P2.act (P2.process nd.st oItemE (digests base2.hash oItemE)) (.receive 4)).1,
          nd.seen ++ [oItemE]⟩ (base2.signedCandidate 1 (.receive ((4 : Nat) : Int)) X.outbox)).1
        (base2.signedCandidate 1 (.receive ((4 : Nat) : Int))
          (X.forwards.map Family.forwardCandidate))).2) := by
    erw [Run.dutyStep_eq, ite_eq_left_of_eq_true _ _ (eq_true hsel), hsplit]
    exact Consensus.Model.releaseAll_append ..
  rw [hd1]
  have g1 : ∀ o ∈ (releaseAll P2 hash2 (base2.ownKey 1)
        ⟨(P2.act (P2.process nd.st oItemE (digests base2.hash oItemE)) (.receive 4)).1,
          nd.seen ++ [oItemE]⟩ (base2.signedCandidate 1 (.receive ((4 : Nat) : Int)) X.outbox)).2 ++
      (releaseAll P2 hash2 (base2.ownKey 1) (releaseAll P2 hash2 (base2.ownKey 1)
        ⟨(P2.act (P2.process nd.st oItemE (digests base2.hash oItemE)) (.receive 4)).1,
          nd.seen ++ [oItemE]⟩ (base2.signedCandidate 1 (.receive ((4 : Nat) : Int)) X.outbox)).1
        (base2.signedCandidate 1 (.receive ((4 : Nat) : Int))
          (X.forwards.map Family.forwardCandidate))).2, ObjGood bid1 it2 true o := by
    intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact hgood o (List.mem_append_left _ ((Inv.releaseAll hs4' _ _ _
        (fun c hc => hgood c (List.mem_append_left _ hc)) hrecv.1).2 o ho))
    · exact hgood o (List.mem_append_right _ (r1' o ho))
  obtain ⟨h2, g2⟩ := Inv.dutyStep (v := 1) (d := .release) hs4' (fun _ => h1')
    (fun _ => h1'.act_release)
  obtain ⟨h3, g3⟩ := Inv.releaseAll hs4' _ _ _ h2.gossip h2
  refine ⟨h3, fun o' ho' => ?_, ?_⟩
  · simp only [List.append_nil, List.mem_append] at ho'
    rcases ho' with ((ho' | ho') | ho') | ho'
    · exact g1 o' (List.mem_append_left _ ho')
    · exact g1 o' (List.mem_append_right _ ho')
    · exact g2 o' ho'
    · exact h2.gossip o' (g3 o' ho')
  · simp only [List.append_nil, List.mem_append]
    exact Or.inl (Or.inl (Or.inl r1))

/-- The delivery of the sample `oObs` to `k0` at time `4`: it holds a sample of `B2`'s payload
by time `4`. -/
theorem deliver_obs {nd : Model.Node P2} (h : Inv bid1 it2 k0 true 4 (Rs R nd.seen) nd.st)
    (hn : oObsE ∉ closure nd.seen) :
    ∃ u ≤ (4 : Time),
      Inv bid1 it2 k0 true 4 (Rs {R with obs := (payloadId B2, u) :: R.obs}
          (base2.deliver nd 0 oObsE ((4 : Nat) : Int)).1.seen)
        (base2.deliver nd 0 oObsE ((4 : Nat) : Int)).1.st ∧
      ∀ o ∈ (base2.deliver nd 0 oObsE ((4 : Nat) : Int)).2, ObjGood bid1 it2 true o := by
  have hs4' : true = false → sp2.slot ((4 : Nat) : Int) = 0 ∨ ((4 : Nat) : Int) = 4 :=
    fun h => by cases h
  have hgood : ObjGood bid1 it2 true oObs :=
    objGood_mk ⟨trivial, (fun P hP => by cases hP), (fun h => by cases h),
      (fun x hx => by cases hx),
      fun p hp => by cases hp; exact ⟨rfl, rfl⟩⟩ (fun i hi => by cases hi) (fun o ho => by cases ho)
  have hL0 := h.atDelivery (o := oObsE) (t := ((4 : Nat) : Int)) le_rfl
    (fun _ => ⟨by decide, by decide⟩)
  have hU := hL0.process hgood (parts_mem_closure nd.seen _) (digests_ok oObsE) hs4'
  have hns : oObs ∉ (deliveryState nd.st ((4 : Nat) : Int)).seen := fun hm => hn (h.syncS _ hm)
  obtain ⟨-, hac⟩ := ingest_data (L := deliveryState nd.st ((4 : Nat) : Int)) hns
    (Family.not_futureSlot_of_msg _ (by simp [oObs]) (by simp [oObs]) (by simp [oObs])) rfl trivial
    (digests (P := P2) hash2 oObsE)
  have hI := (hL0.ingest hgood (parts_mem_closure nd.seen _ _ (Obj.Contains.refl _))
    (digests_ok oObsE) hs4').release
  have hpr := process_single (deliveryState nd.st ((4 : Nat) : Int)) (o := oObs) rfl
    (digests (P := P2) hash2 oObsE) rfl hI.pending
  obtain ⟨u, hu, hu'⟩ := obs_step (sp := sp2) (deliveryState nd.st ((4 : Nat) : Int)).key
    (deliveryState nd.st ((4 : Nat) : Int)).node.ac
    (Node.frame (deliveryState nd.st ((4 : Nat) : Int)).node) ((4 : Nat) : Int) (payloadId B2)
  refine ⟨u, ?_, Inv.deliver_of h.inbox hs4' ?_⟩
  · rcases hu' with hu' | rfl
    · exact (h.obsT _ hu').trans (le_of_eq h.now)
    · exact le_rfl
  · refine hU.addObs ?_
    erw [hpr, release_node, hac]; exact hu

/-- The delivery of an envelope `oEnv cs` that `k0` has not seen, at time `4`: `k0` holds `P2env`
stamped `4`. -/
theorem deliver_env {nd : Model.Node P2} (h : Inv bid1 it2 k0 true 4 (Rs R nd.seen) nd.st)
    {cs : List (Wire.Object pub2.n)} (hg : ObjGood bid1 it2 true (oEnv cs))
    (hn : oEnvE cs ∉ closure nd.seen) :
    Inv bid1 it2 k0 true 4 (Rs {R with envReq := (P2env, 4) :: R.envReq}
        (base2.deliver nd 0 (oEnvE cs) ((4 : Nat) : Int)).1.seen)
      (base2.deliver nd 0 (oEnvE cs) ((4 : Nat) : Int)).1.st ∧
    ∀ o ∈ (base2.deliver nd 0 (oEnvE cs) ((4 : Nat) : Int)).2, ObjGood bid1 it2 true o := by
  have hs4' : true = false → sp2.slot ((4 : Nat) : Int) = 0 ∨ ((4 : Nat) : Int) = 4 :=
    fun h => by cases h
  have hL0 := h.atDelivery (o := oEnvE cs) (t := ((4 : Nat) : Int)) le_rfl
    (fun _ => ⟨by decide, by decide⟩)
  have hU := hL0.process hg (parts_mem_closure nd.seen _) (digests_ok (oEnvE cs)) hs4'
  obtain ⟨τ, hτ⟩ := hL0.processHeld hg (parts_mem_closure nd.seen _) (digests_ok (oEnvE cs)) hs4'
    (P := P2env) rfl rfl (blk_root_ne _) (fun hm => absurd (h.syncS _ hm) hn)
  have h1 := (hU.envLe _ hτ).trans (le_of_eq hU.now)
  have h2 := (hU.env _ hτ).2.2
  obtain rfl : τ = 4 := le_antisymm h1 h2
  exact Inv.deliver_of h.inbox hs4' (hU.addEnv hτ)

end Consensus.EpbsGoldilocks.MultiNode
