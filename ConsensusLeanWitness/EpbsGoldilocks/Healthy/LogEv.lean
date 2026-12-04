module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Log
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.HKRun

@[expose] public section

/-! # Healthy kit: the projected call log of engine events

The engine steps of `Step.lean` (`releaseAllN`, `dutyN`, `runN`, `tickN`, `deliverN`) with the
projected log of their calls (`releaseAllNL`, `dutyNL`, `runNL`, `tickNL`, `deliverNL`), each
proved equal to the projection of the replay's log (`CallLog`) under the same checks. The process
fold of a delivery skips seen subtrees as `pf` does (`pfNL`). -/

namespace Consensus.EpbsGoldilocks.Healthy

variable {hz : Nat}

open Goldilocks Model

/-! ## The pruned process fold -/

theorem foldNL_append (own : Bool) : ∀ (p : Sym × RC) (xs ys : List Obj),
    foldNL own p (xs ++ ys) = foldNL own p xs ++ foldNL own (foldN p xs) ys
  | _, [], _ => rfl
  | p, x :: xs, ys => by
    simp only [List.cons_append, foldNL, List.append_assoc]
    rw [foldNL_append own _ xs ys]
    rfl

theorem foldNL_seen (own : Bool) {S : Sym} (hs : Stable S) : ∀ (xs : List Obj) (rc : RC),
    (∀ x ∈ xs, x ∈ S.seen) → foldNL own (S, rc) xs = []
  | [], _, _ => rfl
  | x :: xs, rc, h => by
    have hx := h x List.mem_cons_self
    simp only [foldNL]
    rw [ingestN_seen hx, hs.releaseS, foldNL_seen own hs xs _
      (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    unfold ingestNL
    rw [ite_eq_left hx]
    split <;> rfl

mutual
/-- The projected log of `pf`. -/
noncomputable def pfNL (own : Bool) (p : Sym × RC) : Obj → List PE
  | .mk a m cs =>
    if Obj.mk a m cs ∈ p.1.seen then [] else
      pfLNL own p cs ++ ingestNL own (pfL p cs).1 (.mk a m cs)

/-- The projected log of `pfL`. -/
noncomputable def pfLNL (own : Bool) (p : Sym × RC) : List Obj → List PE
  | [] => []
  | c :: cs => pfLNL own p cs ++ pfNL own (pfL p cs) c
end

mutual
theorem pfNL_eq (own : Bool) (p : Sym × RC) (hp : Inv p.1) : ∀ o : Obj, PfOk p o →
    foldNL own p o.parts.reverse = pfNL own p o
  | .mk a m cs, h => by
    by_cases hs : Obj.mk a m cs ∈ p.1.seen
    · have hall := closed_parts hp.closed _ hs
      unfold pfNL
      rw [ite_eq_left hs]
      exact foldNL_seen own hp.stable _ p.2 (fun x hx => hall x (List.mem_reverse.1 hx))
    · unfold PfOk at h
      obtain ⟨hl, -, -⟩ := h.resolve_left hs
      obtain ⟨l1, -, -, -, -⟩ := pfL_eq p hp cs hl
      have e : (Obj.mk a m cs).parts.reverse =
          (Obj.parts.partsList cs).reverse ++ [Obj.mk a m cs] :=
        by change (Obj.mk a m cs :: Obj.parts.partsList cs).reverse = _; rw [List.reverse_cons]
      unfold pfNL
      rw [ite_eq_right hs, e, foldNL_append, pfLNL_eq own p hp cs hl, l1]
      simp only [foldNL, List.append_nil]

theorem pfLNL_eq (own : Bool) (p : Sym × RC) (hp : Inv p.1) : ∀ cs : List Obj, PfLOk p cs →
    foldNL own p (Obj.parts.partsList cs).reverse = pfLNL own p cs
  | [], _ => rfl
  | c :: cs, h => by
    obtain ⟨hl, hc⟩ := h
    obtain ⟨l1, -, l3, -, -⟩ := pfL_eq p hp cs hl
    have e : (Obj.parts.partsList (c :: cs)).reverse =
        (Obj.parts.partsList cs).reverse ++ c.parts.reverse := by
      change (c.parts ++ Obj.parts.partsList cs).reverse = _
      rw [List.reverse_append]
    rw [e, foldNL_append, pfLNL_eq own p hp cs hl, l1, pfNL_eq own (pfL p cs) l3 c hc]
    rfl
end

/-! ## Duties -/

/-- The projected log of a duty's action on a node with an empty inbox. -/
noncomputable def actNL (S : Sym) : PH.Duty → List PE
  | .tick t =>
    let r := tickC spH (eraseState S.ac) S.c S.F S.hr t S.key
    [⟨false, .ac .tick (r.2.map (·.msg)), newHeldC S.ac r.1⟩]
  | .propose _ =>
    [⟨false, .ac .proposal [],
      newHeldC S.ac (proposalC spH (eraseState S.ac) S.c S.F S.hr S.time).1⟩]
  | .attest => ⟨false, .ac .toFG [], newHeldC S.ac (eraseState S.ac)⟩ ::
    match sourceC spH (eraseState S.ac) S.c S.F S.hr S.time with
    | none => []
    | some B => [⟨false, .fg (.attest B ((S.fg.attest S.record S.key B).map Prod.fst)), []⟩]
  | _ => []

theorem actLog_kit {S : Sym} (hS : S.Ok) (rc : List (Family.ReleaseCheck N)) (d : PH.Duty) :
    (CallLog.actLog (S.loc rc) d).2.map proj = actNL S d := by
  cases d with
  | tick t =>
    unfold CallLog.actLog Goldilocks.Node.acCall
    dsimp only
    erw [step_tick (S.loc rc) hS.rooted (hS.eloc rc)]
    rfl
  | receive t => rfl
  | release => rfl
  | offer s => rfl
  | retry =>
    unfold CallLog.actLog
    dsimp only
    rw [retryLog_nil _ _ rfl]
    rfl
  | propose s =>
    unfold CallLog.actLog Goldilocks.Node.acProposal
    dsimp only
    have hp : (epbsAC (Family.params (S.loc rc))).proposal S.ac (Node.frame (S.loc rc).node)
        S.time = proposalC spH (eraseState S.ac) S.c S.F S.hr S.time := by
      change AC.proposal spH (eraseState S.ac) (eraseFrame (Node.frame (S.loc rc).node))
        S.time = _
      rw [hS.eloc rc, hS.rooted.proposal_eq]
    erw [hp]
    split <;> rfl
  | attest =>
    unfold CallLog.actLog
    dsimp only
    split
    · rename_i hp; exact absurd (one_dvd _) hp
    unfold Goldilocks.Node.acToFG
    dsimp only
    erw [toFG_loc hS rc]
    dsimp only [actNL]
    split
    · rename_i h; rw [h]; rfl
    · rename_i B h
      rw [h]
      dsimp only
      split <;> rename_i ha <;> erw [ha] <;> rfl

/-! ## Good nodes -/

theorem Good.recordOwn {x : Nd} (hx : Good x) {c : PH.Object}
    (hi : IngestOk (noteProposalsS x.S [c]) c)
    (hcar : fwdB c.msg = false → ∀ y ∈ c.carried, y ∈ x.S.seen) :
    Good ⟨(recordOwnN x.S c).1, (recordOwnN x.S c).2 ++ x.rc, x.E ++ [c]⟩ := by
  have hcl : Closed (recordOwnN x.S c).1 := by
    cases hc : fwdB c.msg
    · exact closed_recordOwn hx.closed hi (hcar hc)
    · exact closed_of_seen (recordOwnN_seen_fwd x.S hc) hx.closed
  exact ⟨hx.ok.recordOwnN c, hcl, fun y hy => by
    have hy' : y ∈ (ingestN (noteProposalsS x.S [c]) c).seen := (recordOwnN_seen x.S c) ▸ hy
    refine (closure_snoc x.E c).2 ?_
    rcases ingestN_seen_sub _ _ y hy' with rfl | hy'
    · exact Or.inr (self_mem_parts _)
    · exact Or.inl (hx.inE y hy'), hx.out.recordOwnN c, hx.fr.recordOwnN hx.ok c⟩

theorem Good.act {x : Nd} (hx : Good x) (d : PH.Duty) :
    Good ⟨(actN x.S d).1, (actN x.S d).2.1 ++ x.rc, x.E⟩ :=
  ⟨hx.ok.actN d, closed_of_seen (actN_seen x.S d) hx.closed,
    fun y hy => hx.inE y (by rw [← actN_seen x.S d]; exact hy), (actN_out hx.out d).1,
    actN_fr hx.fr hx.ok d⟩

/-! ## Releasing own candidates -/

/-- The projected log of `releaseAllN`; `d` is the duty the candidates come from. -/
noncomputable def releaseAllNL (d : Option PH.Duty) : Nd → List PH.Object → List PE
  | _, [] => []
  | x, c :: cs => recordOwnNL (ownProp (.own d c true)) x.S c ++
      releaseAllNL d ⟨(recordOwnN x.S c).1, (recordOwnN x.S c).2 ++ x.rc, x.E ++ [c]⟩ cs

theorem releaseAllLog_kit {es : List Ev} (v : VH) (d : Option PH.Duty) :
    ∀ (cs : List PH.Object) (x : Nd), Good x → CarriedSeen x.S cs → ReleaseOk x cs →
    (CallLog.releaseAllLog (runH es hz) v d x.nd cs).2.map proj = releaseAllNL d x cs := by
  intro cs
  induction cs with
  | nil => intro x _ _ _; rfl
  | cons c cs ih =>
    intro x hx hcs hr
    simp only [ReleaseOk] at hr
    obtain ⟨hw, hr⟩ := hr
    have hcar := hcs c List.mem_cons_self
    have hrel : (releasable x.E c && PH.dependencies.ready (closure x.E) c) = true := by
      rw [show PH.dependencies.ready (closure x.E) c = true from rfl, Bool.and_true]
      unfold releasable
      refine List.all_eq_true.2 fun y hy => ?_
      have h1 : y ∈ closure x.E := by
        cases hc : fwdB c.msg
        · exact hx.inE y (hcar hc y hy)
        · rw [hc, Bool.not_true, Bool.false_or] at hw
          rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 hw y hy) with h | h
          · exact hx.inE y (of_decide_eq_true (p := (show Obj from y) ∈ x.S.seen) h)
          · obtain ⟨e, he, hey⟩ := List.any_eq_true.1 h
            obtain rfl : e = y := @of_decide_eq_true _ (decObj e y) hey
            unfold closure; exact List.mem_flatMap.2 ⟨e, he, self_mem_parts e⟩
      simpa using h1
    erw [CallLog.releaseAllLog.eq_2]
    split
    swap
    · rename_i hn; exact absurd hrel hn
    have hd : DigestsOk (digests (P := PH) hashH c) c := digestsOk_of_mem (self_mem_parts c)
    have hrec : (CallLog.recordOwnLog (x.S.loc x.rc) c (digests (P := PH) hashH c) d).1 =
        (recordOwnN x.S c).1.loc ((recordOwnN x.S c).2 ++ x.rc) := by
      erw [CallLog.recordOwnLog_state]
      exact recordOwn_eq hx.ok x.rc c _ hr.1 hd
    have hlog := recordOwnLog_kit hx.ok x.rc c _ hr.1 hd d
    change (List.map proj
      ((CallLog.recordOwnLog (x.S.loc x.rc) c (digests (P := PH) hashH c) d).2 ++
      (CallLog.releaseAllLog (runH es hz) v d
        ⟨(CallLog.recordOwnLog (x.S.loc x.rc) c (digests (P := PH) hashH c) d).1,
          x.E ++ [c]⟩ cs).2)) = _
    rw [List.map_append, hlog, hrec]
    have := ih ⟨(recordOwnN x.S c).1, (recordOwnN x.S c).2 ++ x.rc, x.E ++ [c]⟩
      (hx.recordOwn hr.1 hcar)
      (fun c' hc' hw' y hy => recordOwnN_mono x.S c y
        (hcs c' (List.mem_cons_of_mem _ hc') hw' y hy))
      hr.2
    rw [releaseAllNL]
    congr 1

/-! ## Duties and runs of duties -/

/-- The projected log of `dutyN`. -/
noncomputable def dutyNL (v : VH) (x : Nd) (d : PH.Duty) : List PE :=
  actNL x.S d ++ releaseAllNL (some d) ⟨(actN x.S d).1, (actN x.S d).2.1 ++ x.rc, x.E⟩
    (signN v d (actN x.S d).2.2)

theorem dutyStepLog_kit {es : List Ev} (v : VH) (x : Nd) (d : PH.Duty) (hx : Good x)
    (hsel : baseH.ownKey v ∈ baseH.sel (PH.role d)) (h : DutyOk v x d) :
    (CallLog.dutyStepLog (runH es hz) v x.nd d).2.map proj = dutyNL v x d := by
  unfold CallLog.dutyStepLog
  rw [ite_eq_left (show (runH es hz).ownKey v ∈ (runH es hz).sel (PH.role d) from hsel)]
  have hact : (CallLog.actLog (x.S.loc x.rc) d).1 =
      ((actN x.S d).1.loc ((actN x.S d).2.1 ++ x.rc), (actN x.S d).2.2) := by
    erw [CallLog.actLog_state]; exact act_eq hx.ok x.rc
  change List.map proj ((CallLog.actLog (x.S.loc x.rc) d).2 ++
    (CallLog.releaseAllLog (runH es hz) v (some d)
      ⟨(CallLog.actLog (x.S.loc x.rc) d).1.1, x.E⟩
      ((runH es hz).signedCandidate v d (CallLog.actLog (x.S.loc x.rc) d).1.2)).2) = _
  rw [List.map_append, actLog_kit hx.ok x.rc d, hact]
  dsimp only
  rw [signedCandidate_eq (es := es) (hz := hz) hsel _ h.1]
  have ho := actN_out hx.out d
  rw [show (⟨(actN x.S d).1.loc ((actN x.S d).2.1 ++ x.rc), x.E⟩ : Model.Node PH) =
    Nd.nd ⟨(actN x.S d).1, (actN x.S d).2.1 ++ x.rc, x.E⟩ from rfl]
  erw [releaseAllLog_kit v (some d) _ _ (hx.act d)
      (signN_carried fun c hc y hy => by rw [actN_seen]; exact ho.2 c hc y hy) h.2]
  rfl

/-- The projected log of `runN`. -/
noncomputable def runNL (v : VH) : Nd × List PH.Object → List PH.Duty → List PE
  | _, [] => []
  | p, d :: ds =>
    if baseH.ownKey v ∈ baseH.sel (PH.role d) then
      dutyNL v p.1 d ++ runNL v ((dutyN v p.1 d).1, p.2 ++ (dutyN v p.1 d).2) ds
    else runNL v p ds

theorem runDutiesLog_kit {es : List Ev} (v : VH) : ∀ (ds : List PH.Duty)
    (p : Nd × List PH.Object) (acc : List (LogEntry spH)), Good p.1 → RunOk v p ds →
    (ds.foldl (fun (r : (Model.Node PH × List PH.Object) × List (LogEntry spH)) d =>
      let u := (fun (r : Model.Node PH × List PH.Object) d =>
        let u := CallLog.dutyStepLog (runH es hz) v r.1 d
        ((u.1.1, r.2 ++ u.1.2), u.2)) r.1 d
      (u.1, r.2 ++ u.2)) ((p.1.nd, p.2), acc)).2.map proj =
      acc.map proj ++ runNL v p ds := by
  intro ds
  induction ds with
  | nil => intro p acc _ _; simp only [runNL, List.append_nil]; rfl
  | cons d ds ih =>
    intro p acc hp hr
    erw [List.foldl_cons]
    unfold RunOk at hr
    simp only [runNL]
    by_cases hsel : baseH.ownKey v ∈ baseH.sel (PH.role d)
    · rw [ite_eq_left hsel] at hr ⊢
      obtain ⟨h1, h2⟩ := dutyStep_N (es := es) (hz := hz) v p.1 d hp hsel hr.1
      have hs : (CallLog.dutyStepLog (runH es hz) v p.1.nd d).1 =
          ((dutyN v p.1 d).1.nd, (dutyN v p.1 d).2) := by
        erw [CallLog.dutyStepLog_state]; exact h1
      change List.map proj (List.foldl _ (((CallLog.dutyStepLog (runH es hz) v p.1.nd d).1.1,
        p.2 ++ (CallLog.dutyStepLog (runH es hz) v p.1.nd d).1.2),
        acc ++ (CallLog.dutyStepLog (runH es hz) v p.1.nd d).2) ds).2 = _
      erw [hs]
      have := ih ((dutyN v p.1 d).1, p.2 ++ (dutyN v p.1 d).2)
        (acc ++ (CallLog.dutyStepLog (runH es hz) v p.1.nd d).2) h2 hr.2
      erw [this]
      rw [List.map_append, dutyStepLog_kit v p.1 d hp hsel hr.1, List.append_assoc]
    · rw [ite_eq_right hsel] at hr ⊢
      have hs : CallLog.dutyStepLog (runH es hz) v p.1.nd d = ((p.1.nd, []), []) := by
        unfold CallLog.dutyStepLog
        exact ite_eq_right (show (runH es hz).ownKey v ∉ (runH es hz).sel (PH.role d) from hsel)
      change List.map proj (List.foldl _ (((CallLog.dutyStepLog (runH es hz) v p.1.nd d).1.1,
        p.2 ++ (CallLog.dutyStepLog (runH es hz) v p.1.nd d).1.2),
        acc ++ (CallLog.dutyStepLog (runH es hz) v p.1.nd d).2) ds).2 = _
      erw [hs]
      rw [List.append_nil, List.append_nil]
      exact ih p acc hp hr

/-! ## Ticks -/

/-- The projected log of `tickN`. -/
noncomputable def tickNL (v : VH) (t : Time) (x : Nd) : List PE :=
  let r := runN v (⟨clockS x.S t, x.rc, x.E⟩, []) (PH.duties t)
  runNL v (⟨clockS x.S t, x.rc, x.E⟩, []) (PH.duties t) ++ releaseAllNL none r.1 (gossipN r.1.S)

theorem tickLog_kit {es : List Ev} {v : VH} {t : Time} {x : Nd} (hx : Good x)
    (h : TickOk v t x) :
    (CallLog.tickLog (runH es hz) x.nd v t).2.map proj = tickNL v t x := by
  unfold CallLog.tickLog
  rw [ite_eq_left (show envH.awake v t = true from rfl)]
  have hc := clock_eq x.S x.rc v t
  have hx' : Good ⟨clockS x.S t, x.rc, x.E⟩ :=
    ⟨hx.ok.clock t, hx.closed, hx.inE, ⟨hx.out.1, fun _ h => absurd h List.not_mem_nil⟩,
      hx.fr.clock t⟩
  obtain ⟨h1, h2⟩ := runDuties_eq (es := es) (hz := hz) v (PH.duties t)
    (⟨clockS x.S t, x.rc, x.E⟩, []) hx' h.1
  have hstart : (⟨PH.clock x.nd.st t (mempool (runH es hz).inbox v t), x.nd.seen⟩ :
      Model.Node PH) = Nd.nd ⟨clockS x.S t, x.rc, x.E⟩ := by
    rw [show mempool (runH es hz).inbox v t = mempool baseH.inbox v t from rfl]
    exact congrArg (fun L => (⟨L, x.E⟩ : Model.Node PH)) hc
  have hrun : (CallLog.runDutiesLog (runH es hz) v (Nd.nd ⟨clockS x.S t, x.rc, x.E⟩)
      (PH.duties t)).1 = ((runN v (⟨clockS x.S t, x.rc, x.E⟩, []) (PH.duties t)).1.nd,
        (runN v (⟨clockS x.S t, x.rc, x.E⟩, []) (PH.duties t)).2) := by
    erw [CallLog.runDutiesLog_state]; exact h1
  have hrl : (CallLog.runDutiesLog (runH es hz) v (Nd.nd ⟨clockS x.S t, x.rc, x.E⟩)
      (PH.duties t)).2.map proj = runNL v (⟨clockS x.S t, x.rc, x.E⟩, []) (PH.duties t) := by
    unfold CallLog.runDutiesLog CallLog.foldLog
    exact (runDutiesLog_kit v _ _ [] hx' h.1).trans (List.nil_append _)
  dsimp only
  erw [hstart]
  rw [List.map_append, hrl, hrun]
  dsimp only
  rw [gossipN_eq]
  erw [releaseAllLog_kit v none _ _ h2 (gossip_carried h2.out) h.2]
  rfl

/-! ## Deliveries -/

/-- The node after the receive duty of a delivery, with its candidates taken out. -/
noncomputable def recvNd (t : Time) (x : Nd) (o : PH.Object) : Nd :=
  ⟨{(recvN t x o).1 with outbox := [], forwards := []}, (recvN t x o).2, x.E ++ [o]⟩

/-- The candidates of the receive duty of a delivery: its outbox, then its forwards. -/
noncomputable def recvOut (t : Time) (x : Nd) (o : PH.Object) : List (Family.Candidate N) :=
  (recvN t x o).1.outbox ++ (recvN t x o).1.forwards.map Family.forwardCandidate

/-- The projected log of `deliverN`. -/
noncomputable def deliverNL (v : VH) (t : Time) (x : Nd) (o : PH.Object) : List PE :=
  let f := recvN t x o
  let objs := (f.1.outbox ++ f.1.forwards.map Family.forwardCandidate).map fun c =>
    (.mk (.signed (baseH.ownKey v) (PH.candidateRole (.receive t) c.1)) c.1 c.2 : PH.Object)
  let a := releaseAllN (recvNd t x o) objs
  let r := dutyN v a.1 .release
  pfNL false (noteRcS {x.S with relay := [], atTick := false, time := t} (rcPart o), x.rc) o ++
    releaseAllNL (some (.receive t)) (recvNd t x o) objs ++
    dutyNL v a.1 .release ++ releaseAllNL none r.1 (gossipN r.1.S)

set_option maxHeartbeats 400000 in
-- As for `deliver_eq`: matching the delivery's duty fold against the receive output takes
-- between 200k and 400k heartbeats.
theorem deliverLog_kit {es : List Ev} {v : VH} {t : Time} {x : Nd} {o : PH.Object}
    (hx : Good x) (h : DeliverOk v t x o) :
    (CallLog.deliverLog (runH es hz) x.nd v o t).2.map proj = deliverNL v t x o := by
  obtain ⟨⟨hst, hpf⟩, hrole, hrel, hrun, hg⟩ := h
  have hS1 : ({x.S with relay := [], atTick := false, time := t} : Sym).Ok := hx.ok
  let R := noteRcS {x.S with relay := [], atTick := false, time := t} (rcPart o)
  obtain ⟨pe, pfo, pinv, -, -⟩ := pf_eq (R, x.rc) ⟨hS1, hx.closed, hst⟩ o hpf
  have e := noteProposalsS_parts {x.S with relay := [], atTick := false, time := t} o
  have hfo' : FoldOk (noteProposalsS {x.S with relay := [], atTick := false, time := t}
      o.parts) o.parts.reverse := by erw [e]; exact pfo
  have hp := process_eq' hS1 x.rc o hfo'
  erw [e] at hp
  erw [pe] at hp
  have hrecv := act_receive (S := {x.S with atTick := false}) (S' := (recvN t x o).1)
    x.rc (recvN t x o).2 t o (digests (P := PH) hashH o) hp
  have hplog : (CallLog.processLog (({x.S with relay := [], atTick := false, time := t} : Sym).loc
      x.rc) o (digests (P := PH) hashH o) (.duty (.receive t))).2.map proj =
      pfNL false (R, x.rc) o := by
    rw [processLog_kit hS1 x.rc o hfo']
    erw [e]
    exact pfNL_eq false (R, x.rc) ⟨hS1, hx.closed, hst⟩ o hpf
  have pof : OutOk (recvN t x o).1 :=
    OutOk.pf _ ⟨hx.out.1, fun _ h => absurd h List.not_mem_nil⟩ o
  have hfo : Good (recvNd t x o) :=
    ⟨pinv.ok, pinv.closed, fun y hy => by
      refine (closure_snoc x.E o).2 ?_
      rcases pf_seen _ o y hy with h | h
      · exact Or.inl (hx.inE y h)
      · exact Or.inr h, ⟨fun _ h => absurd h List.not_mem_nil, pof.2⟩,
      (FrS.pf (R, x.rc) hx.fr hx.ok o).1⟩
  have hsel : baseH.ownKey v ∈ baseH.sel (PH.role (.receive t)) :=
    sel_univ (by intro s h; cases h) _
  have hselr : baseH.ownKey v ∈ baseH.sel (PH.role .release) :=
    sel_univ (by intro s h; cases h) _
  -- the receive duty
  have hact : (CallLog.actLog (pendN x o) (.receive t)).1 =
      ((recvNd t x o).S.loc (recvNd t x o).rc, recvOut t x o) := by
    erw [CallLog.actLog_state]; exact hrecv
  have hactL : (CallLog.actLog (pendN x o) (.receive t)).2.map proj = pfNL false (R, x.rc) o := by
    rw [← hplog]; rfl
  obtain ⟨a1, a2⟩ := releaseAll_eq (baseH.ownKey v) _
    (recvNd t x o)
    hfo (signN_carried (d := .receive t) fun c hc hw y hy => by
      rcases List.mem_append.1 hc with hc | hc
      · exact pof.1 c hc y hy
      · obtain ⟨⟨t', _ | m', cs'⟩, -, rfl⟩ := List.mem_map.1 hc <;> cases hw) hrel
  have hrS : (CallLog.dutyStepLog (runH es hz) v ⟨pendN x o, x.E ++ [o]⟩ (.receive t)).1 =
      ((releaseAllN (recvNd t x o)
        (signN v (.receive t) (recvOut t x o))).1.nd,
       (releaseAllN (recvNd t x o)
        (signN v (.receive t) (recvOut t x o))).2) := by
    erw [CallLog.dutyStepLog_state]
    unfold Run.dutyStep
    rw [ite_eq_left
      (show (runH es hz).ownKey v ∈ (runH es hz).sel (PH.role (.receive t)) from hsel)]
    change releaseAll PH hashH (baseH.ownKey v) ⟨(PH.act (pendN x o) (.receive t)).1, x.E ++ [o]⟩
      ((runH es hz).signedCandidate v (.receive t) (PH.act (pendN x o) (.receive t)).2) = _
    have hrecv' : PH.act (pendN x o) (.receive t) =
        ((recvNd t x o).S.loc (recvNd t x o).rc, recvOut t x o) := hrecv
    rw [hrecv', signedCandidate_eq (es := es) (hz := hz) hsel (recvOut t x o) hrole]
    exact a1
  have hrL : (CallLog.dutyStepLog (runH es hz) v ⟨pendN x o, x.E ++ [o]⟩ (.receive t)).2.map proj
      = pfNL false (R, x.rc) o ++ releaseAllNL (some (.receive t)) (recvNd t x o)
        (signN v (.receive t) (recvOut t x o)) := by
    unfold CallLog.dutyStepLog
    rw [ite_eq_left
      (show (runH es hz).ownKey v ∈ (runH es hz).sel (PH.role (.receive t)) from hsel)]
    dsimp only
    rw [List.map_append, hactL, hact]
    dsimp only
    rw [signedCandidate_eq (es := es) (hz := hz) hsel (recvOut t x o) hrole]
    rw [show (⟨(recvNd t x o).S.loc (recvNd t x o).rc, x.E ++ [o]⟩ :
      Model.Node PH) = (recvNd t x o).nd
      from rfl]
    erw [releaseAllLog_kit v (some (.receive t)) _ _ hfo
      (signN_carried (d := .receive t) fun c hc hw y hy => by
      rcases List.mem_append.1 hc with hc | hc
      · exact pof.1 c hc y hy
      · obtain ⟨⟨t', _ | m', cs'⟩, -, rfl⟩ := List.mem_map.1 hc <;> cases hw) hrel]
    rfl
  -- the release duty and the gossip
  obtain ⟨r1, r2⟩ := dutyStep_N (es := es) (hz := hz) v _ .release a2 hselr hrun
  have hdS := (CallLog.dutyStepLog_state (runH es hz) v _ Duty.release).trans r1
  have hdL := dutyStepLog_kit (es := es) (hz := hz) v _ .release a2 hselr hrun
  unfold CallLog.deliverLog CallLog.runDutiesLog CallLog.foldLog
  change List.map proj ((([] ++ (CallLog.dutyStepLog (runH es hz) v ⟨pendN x o, x.E ++ [o]⟩
    (.receive t)).2) ++ (CallLog.dutyStepLog (runH es hz) v
      (CallLog.dutyStepLog (runH es hz) v ⟨pendN x o, x.E ++ [o]⟩ (.receive t)).1.1
      .release).2) ++ (CallLog.releaseAllLog (runH es hz) v none
        (CallLog.dutyStepLog (runH es hz) v (CallLog.dutyStepLog (runH es hz) v
          ⟨pendN x o, x.E ++ [o]⟩ (.receive t)).1.1 .release).1.1
        (gossipCandidates PH (CallLog.dutyStepLog (runH es hz) v (CallLog.dutyStepLog
          (runH es hz) v ⟨pendN x o, x.E ++ [o]⟩ (.receive t)).1.1 .release).1.1.st t)).2) = _
  rw [hrS]
  dsimp only
  erw [hdS]
  dsimp only
  rw [gossipN_eq, List.nil_append, List.map_append, List.map_append, hrL]
  erw [hdL]
  erw [releaseAllLog_kit v none _ _ r2 (gossip_carried r2.out) hg]
  rfl

/-! ## Events -/

/-- The projected log of node `y`'s calls in an event, from the world before it. -/
noncomputable def evNL (w : Wd) (e : Ev) (y : VH) : List PE := match e with
  | .tick v t => if y = v then tickNL v t (w v) else []
  | .deliver v o t => if y = v then deliverNL v t (w v) o else []
  | .restart _ _ => []

/-- The projected replay log of an event of the run to `hz` is the kit's. -/
theorem eventLog_kit (h : HKOkOf hz) {i : Nat} {e : Ev} (he : (esOf hz)[i]? = some e)
    (y : VH) : (eventLog (RHof hz) y i).map proj = evNL (simW w0 ((esOf hz).take i)) e y := by
  have hok := simOk_at _ w0 i e h.1 he
  have hg := good_sim h.1 i
  unfold eventLog
  rw [show (RHof hz).2.events = esOf hz from rfl, he]
  dsimp only
  erw [stateBefore_hk h]
  cases e with
  | tick v t =>
    dsimp only [evNL]
    by_cases hy : y = v
    · subst hy
      simp only [↓reduceIte]
      exact tickLog_kit (hg y) hok
    · simp only [hy, ↓reduceIte, List.map_nil]
  | deliver v o t =>
    dsimp only [evNL]
    by_cases hy : y = v
    · subst hy
      simp only [↓reduceIte]
      exact deliverLog_kit (hg y) hok
    · simp only [hy, ↓reduceIte, List.map_nil]
  | restart v t => exact hok.elim

end Consensus.EpbsGoldilocks.Healthy

end
