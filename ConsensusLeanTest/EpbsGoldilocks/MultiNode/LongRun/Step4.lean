module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.LongRun.Event4
import ConsensusLean.Lemmas.Model.Candidates

@[expose] public section

/-! # The long two-validator run: the duties of the tick of time `4` -/

namespace Consensus.EpbsGoldilocks.MultiNode.LongRun

open Goldilocks Kit Model

variable {it : Wire.Item pub1.n} {T : Time} {R : Req}

/-- The proposal duty in phase `0` keeps the phase-`0` invariant. -/
theorem Inv.act_propose0 {L : Loc} {s : Nat} (h : Inv it false T R L) :
    Inv it false T R (Family.act L (.propose s)).1 := by
  have hF := h.frame
  have hp := h.clean.erase.proposal (Φ := eraseFrame (Node.frame L.node)) (t := L.time) hF.1
  have hN := h.setAC hp.1 (by rw [blocks_proposal]; exact h.erase)
    (fun _ => (locks_proposal _ _ _).trans (h.locks rfl))
    (fun _ e he => h.votes0 rfl e (by rwa [heads_proposal] at he))
    (obsKeep_step L.key L.node.ac (Node.frame L.node) L.time .proposal (fun h => by cases h))
    (fun e he => by rw [blocks_proposal]; exact h.reqB_erase e he)
    ((obsFrom_step L.key L.node.ac (Node.frame L.node) L.time .proposal).mono (by rintro _ ⟨⟩))
    ((envFrom_step L.key L.node.ac (Node.frame L.node) L.time .proposal).mono (by rintro _ ⟨⟩))
    (envKeep_step L.key L.node.ac (Node.frame L.node) L.time .proposal)
    ((offerKeep_step L.key L.node.ac (Node.frame L.node) L.time .proposal).mono (by rintro _ ⟨⟩))
  simp only [Family.act]
  split <;> exact hN

/-- Without a restart the node has joined, so it proposes. -/
theorem propRes_some {L : Loc} (h : L.node.ac.restartTime = ⊥) : ∃ dh, (propRes L).2 = some dh := by
  unfold propRes AC.proposal
  have hj : AC.joined sp1 (eraseState L.node.ac) L.time := by
    unfold AC.joined
    rw [show (eraseState L.node.ac).restartTime = ⊥ from h]
    exact bot_le
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.2 hj))]
  dsimp only
  generalize AC.walk sp1 (eraseState L.node.ac) (eraseFrame (Node.frame L.node)) L.time true = w
  obtain ⟨sc, H, d⟩ := w
  exact ⟨_, rfl⟩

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

theorem signed_propose (i : Wire.Item pub1.n) (hi : i.slot = 1) (cs : List (Wire.Object pub1.n)) :
    run1.signedCandidate 0 (.propose 1) [(.item i, cs)] =
      [.mk (.signed k0 (.proposer 1)) (.item i) cs] := by
  have hr : (protoOf F1 env1).candidateRole (Duty.propose 1) (Msg.item i) = .proposer 1 := by
    change Role.proposer i.slot = _; rw [hi]
  have h1 : run1.ownKey 0 ∈ run1.sel ((protoOf F1 env1).role (Duty.propose 1)) := by decide
  have h2 : run1.ownKey 0 ∈ run1.sel (Role.proposer 1) := by decide
  unfold Run.signedCandidate
  rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
  simp only [List.filterMap_cons, List.filterMap_nil, hr]
  rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
  rfl

/-- Folding ingest-and-release over good objects of the sync set keeps the invariant. -/
theorem Inv.foldIR {ph : Bool} (hs0 : ph = false → sp1.slot T = 0 ∨ T = 4)
    {ds : List (Wire.Item pub1.n × Nat)} (hds : ∀ i d, (i, d) ∈ ds → d = hash1 i) :
    ∀ (l : List (Wire.Object pub1.n)) (u : Loc), (∀ x ∈ l, ObjGood it ph x ∧ x ∈ R.objs) →
      Inv it ph T R u →
      Inv it ph T R (l.foldl (fun u x => let v := Family.release (Family.ingest u x ds)
        Family.retry v.pending.length v) u) := by
  intro l
  induction l with
  | nil => intro u _ hu; exact hu
  | cons x l ih =>
    intro u hl hu
    have hv := (hu.ingest (hl x List.mem_cons_self).1 (hl x List.mem_cons_self).2 hds hs0).release
    apply ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    simpa only [hv.pending, List.length_nil, Family.retry] using hv

/-- The node records its own proposal: it admits `B1` at time `4` and queues its envelope. -/
theorem recordOwn_o4 {R : Req} {L : Loc} (h : Inv it1 false 4 R L) (hit : ItemOK it1)
    {cs : List (Wire.Object pub1.n)} (hcs : ∀ c ∈ cs, ObjGood it1 false c)
    (hoS : ∀ x ∈ (o4 k0 cs).parts, x ∈ R.objs) :
    Inv it1 true 4 R (Family.recordOwn L (o4 k0 cs) (digests (P := P1) hash1 (o4 k0 cs))) ∧
      (B1, (4 : Time)) ∈
        (Family.recordOwn L (o4 k0 cs) (digests (P := P1) hash1 (o4 k0 cs))).node.ac.blocks ∧
      ∃ (P : Envelope pub1.n) (cs' : List (Wire.Object pub1.n)),
        cs' = (Family.recordOwn L (o4 k0 cs) (digests (P := P1) hash1 (o4 k0 cs))).seen.filter
          (fun o => o.auth ≠ .none) ∧
        (Model.Msg.data (.ac (.envelope P)), cs') ∈
          (Family.recordOwn L (o4 k0 cs) (digests (P := P1) hash1 (o4 k0 cs))).outbox ∧
        P.slot = 1 ∧ P.root = B1.root ∧ P.payload = B1.input ∧ P.signer = k0 := by
  let ds := digests (P := P1) hash1 (o4 k0 cs)
  let K := Family.noteProposals L [o4 k0 cs] ds
  have e : Family.recordOwn L (o4 k0 cs) ds =
      let V := Family.release (Family.ingest K (o4 k0 cs) ds)
      Family.retry (if L.atTick then 0 else V.pending.length) V := by
    unfold Family.recordOwn; rfl
  rw [e]
  dsimp only
  have hU' : Inv it1 false 4 R K := h.noteProposals _ _
  generalize K = U at hU' ⊢
  have hn : o4 k0 cs ∉ U.seen := fun hm => by
    have := (hU'.seen _ hm).self
    exact absurd this.1 (by decide)
  have hL : Inv it1 true 4 R U := hU'.lift (by rw [hU'.now]; decide) hit
  have ho : ObjGood it1 true (o4 k0 cs) :=
    objGood_mk ⟨rfl, rfl⟩ (fun c hc => (hcs c hc).mono) (fun i hi => by cases hi; rfl)
  have hI := hL.ingest ho (hoS _ (Obj.Contains.refl _)) (digests_ok (o4 k0 cs))
    (fun h => by cases h)
  have hb := ingest_o4 hU' hit k0 cs hn rfl
  rw [hI.release.pending, List.length_nil, ite_self, Family.retry]
  obtain ⟨P, cs', hcs', hm, hP⟩ :=
    release_env hI hb ((released_ingest U _ _).trans (hU'.released0 rfl))
  exact ⟨hI.release, by rw [release_node]; exact hb, P, cs', by rw [release_seen]; exact hcs',
    hm, hP⟩

theorem mem_closure_self {seen : List P1.Object} {x : P1.Object} (h : x ∈ seen) :
    x ∈ closure seen :=
  List.mem_flatMap.2 ⟨x, h, Obj.Contains.refl x⟩

/-- The requirements after the proposal. -/
noncomputable def Rb (R : Req) : Req := {R with blocks := (B1, (4 : Time)) :: R.blocks}

/-- The proposal duty at the tick of time `4`: the node releases `o4`, admits `B1` and queues
its envelope. -/
theorem propose_step {nd : Model.Node P1} (h : Inv it1 false 4 (Rs R nd.seen) nd.st)
    (hL : itemOf nd.st 1 = it1) (hit : ItemOK it1) :
    Inv it1 true 4 (Rs (Rb R) (run1.dutyStep 0 nd (.propose 1)).1.seen)
        (run1.dutyStep 0 nd (.propose 1)).1.st ∧
      (run1.dutyStep 0 nd (.propose 1)).2 =
        [o4 k0 (nd.st.seen.filter fun o => o.auth ≠ .none)] ∧
      ∃ (P : Envelope pub1.n) (cs' : List (Wire.Object pub1.n)),
        cs' = (run1.dutyStep 0 nd (.propose 1)).1.st.seen.filter (fun o => o.auth ≠ .none) ∧
        (Model.Msg.data (.ac (.envelope P)), cs') ∈ (run1.dutyStep 0 nd (.propose 1)).1.st.outbox ∧
        P.slot = 1 ∧ P.root = B1.root ∧ P.payload = B1.input ∧ P.signer = k0 := by
  have hsel : run1.ownKey 0 ∈ run1.sel ((protoOf F1 env1).role (.propose 1)) := by decide
  unfold Run.dutyStep
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsel)]
  dsimp only
  have ha : (P1.act nd.st (.propose 1)).2 =
      [(.item it1, nd.st.seen.filter fun o => o.auth ≠ .none)] := by
    rw [← hL]; exact act_propose_eq h.rt
  have hsc : run1.signedCandidate 0 (.propose 1) (P1.act nd.st (.propose 1)).2 =
      [o4 k0 (nd.st.seen.filter fun o => o.auth ≠ .none)] := by
    rw [ha]; exact signed_propose it1 hit.slot _
  rw [hsc]
  generalize hcs : nd.st.seen.filter (fun o => o.auth ≠ .none) = cs
  have hcs' : ∀ c ∈ cs, c ∈ nd.st.seen := fun c hc => by
    rw [← hcs] at hc; exact (List.mem_filter.1 hc).1
  have hrel : (releasable nd.seen (o4 k0 cs) &&
      P1.dependencies.ready (closure nd.seen) (o4 k0 cs)) = true := by
    simp only [Bool.and_eq_true]
    refine ⟨List.all_eq_true.2 fun x hx => decide_eq_true (h.syncS x (hcs' x hx)), rfl⟩
  simp only [Model.releaseAll]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hrel)]
  dsimp only
  have hA : Inv it1 false 4 (Rs R (nd.seen ++ [show P1.Object from o4 k0 cs]))
      (P1.act nd.st (.propose 1)).1 :=
    h.act_propose0.objs_mono (closure_mono fun x hx => List.mem_append_left _ hx)
  obtain ⟨h1, h2, h3⟩ := recordOwn_o4 hA hit (fun c hc => h.seen c (hcs' c hc))
    (parts_mem_closure nd.seen _)
  exact ⟨h1.addBlock h2 rfl, rfl, h3⟩

theorem releasable_mono {seen l : List P1.Object} {c : P1.Object} (h : releasable seen c = true) :
    releasable (seen ++ l) c = true :=
  List.all_eq_true.2 fun x hx => decide_eq_true
    (closure_mono (fun _ hy => List.mem_append_left _ hy) x (of_decide_eq_true
      (List.all_eq_true.1 h x hx)))

/-- The requirements after the own sample. -/
noncomputable def Ro (R : Req) (u : Time) : Req :=
  {R with obs := (obs1, u) :: R.obs, envReq := (P4, 4) :: R.envReq}

/-- Releasing candidates among which is the envelope binding `B1`: the node records its sample. -/
theorem releaseAll_env {R : Req} (hRb : (B1, (4 : Time)) ∈ R.blocks) {P : Envelope pub1.n}
    (hP : P.slot = 1 ∧ P.root = B1.root ∧ P.payload = B1.input ∧ P.signer = k0)
    {cs' : List (Wire.Object pub1.n)} :
    ∀ (cands : List P1.Object) (nd : Model.Node P1), (∀ c ∈ cands, ObjGood it1 true c) →
      (∀ c ∈ cands, releasable nd.seen c = true) → Inv it1 true 4 (Rs R nd.seen) nd.st →
      (show P1.Object from oEnv P cs') ∈ cands →
      (oEnv P cs' ∈ nd.st.seen → ∃ τ, (P, τ) ∈ nd.st.node.ac.envelopes) →
      ∃ u ≤ (4 : Time),
        Inv it1 true 4 (Rs (Ro R u) (releaseAll P1 hash1 (run1.ownKey 0) nd cands).1.seen)
          (releaseAll P1 hash1 (run1.ownKey 0) nd cands).1.st ∧
        (show P1.Object from oEnv P cs') ∈ (releaseAll P1 hash1 (run1.ownKey 0) nd cands).2 := by
  intro cands
  induction cands with
  | nil => intro _ _ _ _ hm; cases hm
  | cons c cs ih =>
    intro nd hg hr h hm hsh
    have hrel : (releasable nd.seen c && P1.dependencies.ready (closure nd.seen) c) = true := by
      simp only [Bool.and_eq_true]; exact ⟨hr c List.mem_cons_self, rfl⟩
    simp only [Model.releaseAll]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hrel)]
    dsimp only
    have hm' : Inv it1 true 4 (Rs R (nd.seen ++ [c])) nd.st :=
      h.objs_mono (closure_mono fun x hx => List.mem_append_left _ hx)
    have hg' : ∀ c' ∈ cs, ObjGood it1 true c' := fun c' h' => hg c' (List.mem_cons_of_mem _ h')
    have hr' : ∀ c' ∈ cs, releasable (nd.seen ++ [c]) c' = true :=
      fun c' h' => releasable_mono (hr c' (List.mem_cons_of_mem _ h'))
    by_cases hc : c = oEnv P cs'
    · subst hc
      obtain ⟨u, hu, hI⟩ := recordOwn_env hm' hRb hP (hg _ List.mem_cons_self)
        (parts_mem_closure nd.seen _) hsh
      obtain ⟨h1, -⟩ :=
        Inv.releaseAll (R := Ro R u) (fun h => by cases h) cs ⟨_, nd.seen ++ [_]⟩ hg' hI
      exact ⟨u, hu, h1, List.mem_cons_self⟩
    · have hm2 := List.mem_of_ne_of_mem (Ne.symm hc) hm
      obtain ⟨u, hu, h1, h2⟩ := ih ⟨_, nd.seen ++ [c]⟩ hg' hr'
        (hm'.recordOwn (hg c List.mem_cons_self) (parts_mem_closure nd.seen c) (digests_ok c)
          (fun h => by cases h)) hm2
        (hm'.recordOwnSH (hg c List.mem_cons_self) (parts_mem_closure nd.seen c) (digests_ok c)
          (fun h => by cases h) (o := oEnv P cs') rfl (by
            change (oEnv P cs').auth = _
            rw [hP.2.2.2]; rfl) (hP.2.1 ▸ blk_root_ne _) hsh)
      exact ⟨u, hu, h1, List.mem_cons_of_mem _ h2⟩

/-- The receive duty at time `4` releases the queued envelope and records the own sample. -/
theorem receive_step {R : Req} {nd : Model.Node P1} (h : Inv it1 true 4 (Rs R nd.seen) nd.st)
    (hRb : (B1, (4 : Time)) ∈ R.blocks) {P : Envelope pub1.n} {cs' : List (Wire.Object pub1.n)}
    (hmem : (Model.Msg.data (.ac (.envelope P)), cs') ∈ nd.st.outbox)
    (hP : P.slot = 1 ∧ P.root = B1.root ∧ P.payload = B1.input ∧ P.signer = k0)
    (hcs' : cs' = nd.st.seen.filter (fun o => o.auth ≠ .none)) :
    ∃ u ≤ (4 : Time),
      Inv it1 true 4 (Rs (Ro R u) (run1.dutyStep 0 nd (.receive 4)).1.seen)
        (run1.dutyStep 0 nd (.receive 4)).1.st ∧
      (show P1.Object from oEnv P cs') ∈ (run1.dutyStep 0 nd (.receive 4)).2 := by
  have hselR : run1.ownKey 0 ∈ run1.sel ((protoOf F1 env1).role (.receive 4)) :=
    Finset.mem_univ _
  obtain ⟨hA, -⟩ := h.act_receive
  have hout : (P1.act nd.st (.receive 4)).2 =
      nd.st.outbox ++ nd.st.forwards.map Family.forwardCandidate := by
    change (Family.act nd.st (.receive 4)).2 = _
    simp only [Family.act]
    rw [h.inbox, List.foldl_nil]
  have hsplit : run1.signedCandidate 0 (.receive 4) (P1.act nd.st (.receive 4)).2 =
      run1.signedCandidate 0 (.receive 4) nd.st.outbox ++
        run1.signedCandidate 0 (.receive 4) (nd.st.forwards.map Family.forwardCandidate) := by
    rw [hout]
    unfold Run.signedCandidate
    rw [ite_eq_left_of_eq_true _ _ (eq_true hselR), ite_eq_left_of_eq_true _ _ (eq_true hselR),
      ite_eq_left_of_eq_true _ _ (eq_true hselR)]
    exact List.filterMap_append
  have hgood (cs : List (Family.Candidate pub1.n)) (hO : OutGood it1 true R cs) :
      ∀ c ∈ run1.signedCandidate 0 (.receive 4) cs, ObjGood it1 true c := by
    intro c hc
    unfold Run.signedCandidate at hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hselR)] at hc
    obtain ⟨⟨m, cs⟩, hm, hfa⟩ := List.mem_filterMap.1 hc
    dsimp only at hfa
    split at hfa
    · cases hfa
      refine objGood_mk (hO _ hm).1 (fun o ho => (hO _ hm).2 o ho) (fun i hi => ?_)
      have hg := (hO _ hm).1
      subst hi
      obtain ⟨-, he⟩ := hg
      change Auth.signed (run1.ownKey 0) (Role.proposer i.slot) = _
      rw [he, (h.item rfl).slot]; rfl
    · cases hfa
  have hcs : ∀ c ∈ run1.signedCandidate 0 (.receive 4) nd.st.outbox,
      ObjGood it1 true c ∧ releasable nd.seen c = true := by
    intro c hc
    refine ⟨hgood _ (fun c hc => ⟨(h.outbox c hc).1, (h.outbox c hc).2⟩) c hc, ?_⟩
    unfold Run.signedCandidate at hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hselR)] at hc
    obtain ⟨⟨m, cs⟩, hm, hfa⟩ := List.mem_filterMap.1 hc
    dsimp only at hfa
    split at hfa
    · cases hfa
      exact List.all_eq_true.2 fun x hx => decide_eq_true (h.syncO _ hm x hx)
    · cases hfa
  have hin : (show P1.Object from oEnv P cs') ∈
      run1.signedCandidate 0 (.receive 4) nd.st.outbox := by
    unfold Run.signedCandidate
    rw [ite_eq_left_of_eq_true _ _ (eq_true hselR)]
    refine List.mem_filterMap.2 ⟨_, hmem, ?_⟩
    dsimp only
    split
    · rfl
    · exact absurd (Finset.mem_univ _) ‹_›
  have hseen : (P1.act nd.st (.receive 4)).1.seen = nd.st.seen := by
    change (Family.act nd.st (.receive 4)).1.seen = _
    simp only [Family.act]
    rw [h.inbox, List.foldl_nil]
  unfold Run.dutyStep
  rw [ite_eq_left_of_eq_true _ _ (eq_true hselR)]
  dsimp only
  rw [hsplit, Consensus.Model.releaseAll_append]
  obtain ⟨u, hu, h1, h2⟩ := releaseAll_env hRb hP _ ⟨(P1.act nd.st (.receive 4)).1, nd.seen⟩
    (fun c hc => (hcs c hc).1) (fun c hc => (hcs c hc).2) hA hin (fun hm => by
      exfalso
      change oEnv P cs' ∈ (P1.act nd.st (.receive 4)).1.seen at hm
      rw [hseen] at hm
      have hc : oEnv P cs' ∈ nd.st.seen.filter (fun o => o.auth ≠ .none) :=
        List.mem_filter.2 ⟨hm, decide_eq_true (fun h => by cases h)⟩
      rw [← hcs'] at hc
      exact not_mem_carried (oEnv P cs') hc)
  have hF : OutGood it1 true R (nd.st.forwards.map Family.forwardCandidate) := h.forwards_good
  obtain ⟨h3, -⟩ := Inv.releaseAll (R := Ro R u) (fun h => by cases h) _ _ (hgood _ hF) h1
  exact ⟨u, hu, h3, List.mem_append_left _ h2⟩

theorem duties4 :
    P1.duties ((4 : Nat) : Int) = [.tick 4, .propose 1, .receive 4, .release, .attest, .retry] :=
  rfl

/-- The tick of time `4`, duty by duty. -/
theorem tick4_eq : run1.tick (run1.stateBefore 4 0) 0 ((4 : Nat) : Int) =
    let s1 := run1.dutyStep 0 nd4 (.tick 4)
    let s2 := run1.dutyStep 0 s1.1 (.propose 1)
    let s3 := run1.dutyStep 0 s2.1 (.receive 4)
    let s4 := run1.dutyStep 0 s3.1 .release
    let s5 := run1.dutyStep 0 s4.1 .attest
    let s6 := run1.dutyStep 0 s5.1 .retry
    let g := releaseAll P1 hash1 (run1.ownKey 0) s6.1 (gossipCandidates P1 s6.1.st 4)
    (g.1, (((((([] ++ s1.2) ++ s2.2) ++ s3.2) ++ s4.2) ++ s5.2) ++ s6.2) ++ g.2) := by
  unfold Run.tick Run.runDuties
  rw [duties4]
  rfl

/-- The requirements from the tick of time `4` on. -/
noncomputable def R4 (u : Time) : Req := Ro (Rb R0) u

/-- The tick of time `4`: the node proposes `o4`, releases the envelope binding `B1` and records
its sample of `B1`'s payload by time `4`. -/
theorem inv_event4 : ∃ u ≤ (4 : Time), ∃ (P : Envelope pub1.n) (cs cs' : List (Wire.Object pub1.n)),
    (P.slot = 1 ∧ P.root = B1.root ∧ P.payload = B1.input ∧ P.signer = k0) ∧
    Inv it1 true 4 (Rs (R4 u) (run1.stateBefore 5 0).seen) (run1.stateBefore 5 0).st ∧
    (show P1.Object from o4 k0 cs) ∈ run1.releasesAt 4 ∧
    (show P1.Object from oEnv P cs') ∈ run1.releasesAt 4 ∧
    ∀ o ∈ run1.releasesAt 4, ObjGood it1 true o := by
  rw [node_succ 4 (by decide), releasesAt_eq 4 (by decide), tick4_eq]
  dsimp only
  have h3 := inv_slot0 4 le_rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))] at h3
  have hc : Inv it1 false 4 (Rs R0 nd4.seen) nd4.st := h3.clock (by decide) (fun h => by cases h)
  obtain ⟨h1, g1⟩ :=
    Inv.dutyStep (fun _ => Or.inr rfl) hc (fun _ => hc.act_tick (fun _ => Or.inr rfl))
  have hit : ItemOK it1 := itemOf_ok h1 (by rw [show L4.time = 4 from h1.now]; decide)
  obtain ⟨h2, r2, P, cs', hcs', hmem, hP⟩ := propose_step h1 rfl hit
  obtain ⟨-, g3⟩ := Inv.dutyStep (fun h => by cases h) h2 (fun _ => h2.act_receive)
  obtain ⟨u, hu, h3', r3⟩ := receive_step h2 List.mem_cons_self hmem hP hcs'
  obtain ⟨h4, g4⟩ := Inv.dutyStep (fun h => by cases h) h3' (fun _ => h3'.act_release)
  obtain ⟨h5, g5⟩ := Inv.dutyStep (fun h => by cases h) h4 (fun _ => h4.act_attest)
  obtain ⟨h6, g6⟩ := Inv.dutyStep (fun h => by cases h) h5 (fun _ => h5.act_retry)
  obtain ⟨h7, g7⟩ := Inv.releaseAll (fun h => by cases h) _ _ h6.gossip h6
  have g2 : ∀ o ∈ (run1.dutyStep 0 (run1.dutyStep 0 nd4 (.tick 4)).1 (.propose 1)).2,
      ObjGood it1 true o := by
    rw [r2]
    intro o ho
    obtain rfl : o = _ := List.mem_singleton.1 ho
    exact objGood_mk (it := it1) (ph := true) (m := .item it1) ⟨rfl, rfl⟩
      (fun c hc => (h1.seen c (List.mem_filter.1 hc).1).mono) (fun i hi => by cases hi; rfl)
  refine ⟨u, hu, P, (run1.dutyStep 0 nd4 (.tick 4)).1.st.seen.filter (fun o => o.auth ≠ .none), cs',
    hP, h7, ?_, ?_, ?_⟩
  · refine List.mem_append_left _ ?_
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _
        (List.mem_append_right _ (by rw [r2]; exact List.mem_singleton_self _)))))
  · refine List.mem_append_left _ ?_
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ r3)))
  · intro o ho
    simp only [List.mem_append, List.nil_append] at ho
    rcases ho with (((((ho | ho) | ho) | ho) | ho) | ho) | ho
    · exact (g1 o ho).mono
    · exact g2 o ho
    · exact g3 o ho
    · exact g4 o ho
    · exact g5 o ho
    · exact g6 o ho
    · exact h6.gossip o (g7 o ho)

end Consensus.EpbsGoldilocks.MultiNode.LongRun
