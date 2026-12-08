module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCalendarActions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEngine
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EngineQueue
import ConsensusLean.Lemmas.Model.DutyFold

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

theorem calendarCalls_processOneCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) : calendarCalls (processOneCuts io hs st o) = [] := by
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => rw [processOneCuts_none _ _ _ _ he, calendarCalls_nil]
  | some e =>
    cases e with
    | block b => rw [processOneCuts_block _ _ _ _ _ he]; exact calendarCalls_onBlock _ _ _ _ _
    | message m => rw [processOneCuts_message _ _ _ _ _ he, calendarCalls_message]
    | attestation a => rw [processOneCuts_attestation _ _ _ _ _ he, calendarCalls_attestation]
    | tick x due => rw [processOneCuts_tick _ _ _ _ _ _ he, calendarCalls_nil]
    | restart => rw [processOneCuts_restart _ _ _ _ he, calendarCalls_nil]

mutual
theorem calendarCalls_visitCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) : calendarCalls (visitCuts io hs st o) = [] := by
  classical
  cases o with
  | mk a m cs =>
    rw [visitCuts_mk]
    dsimp only
    split
    · exact calendarCalls_processOneCuts _ _ _ _
    · rw [calendarCalls_append, calendarCalls_processOneCuts, calendarCalls_visitListCuts,
        List.nil_append]

theorem calendarCalls_visitListCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) : calendarCalls (visitListCuts io hs st os) = [] := by
  cases os with
  | nil => rw [visitListCuts_nil, calendarCalls_nil]
  | cons o os =>
    rw [visitListCuts_cons, calendarCalls_append, calendarCalls_visitCuts,
      calendarCalls_visitListCuts, List.nil_append]
end

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
theorem calendarCalls_releaseCuts (k : Fin (Fintype.card V))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        cs :
    calendarCalls (releaseCuts S epochOf rho hn k nd cs) = [] := by
  induction cs generalizing nd with
  | nil => rw [releaseCuts_nil, calendarCalls_nil]
  | cons c cs ih =>
    rw [releaseCuts_cons]
    split
    · rw (config := { transparency := .default })
        [calendarCalls_append, calendarCalls_recordOwnCuts, ih, List.nil_append]
    · exact ih _

omit [DecidableEq V] in
theorem calendarCalls_dutyCuts_propose (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        s hs :
    calendarCalls (dutyCuts S epochOf rho hn v nd (.propose s hs)) = [] := by
  classical
  rw (config := { transparency := .default }) [dutyCuts_eq]
  split
  · rw (config := { transparency := .default })
      [calendarCalls_append, actCuts_propose, calendarCalls_proposalCuts,
      calendarCalls_releaseCuts, List.nil_append]
  · exact calendarCalls_nil

omit [DecidableEq V] in
theorem calendarCalls_dutyCuts_act (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        s k :
    calendarCalls (dutyCuts S epochOf rho hn v nd (.act s k)) = [] := by
  classical
  rw (config := { transparency := .default }) [dutyCuts_eq]
  split
  · rw (config := { transparency := .default })
      [calendarCalls_append, actCuts_act, calendarCalls_nil,
      calendarCalls_releaseCuts, List.nil_append]
  · exact calendarCalls_nil

omit [DecidableEq V] in
theorem calendarCalls_dutyCuts_poll (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        t
    (hsel : rho.ownKey v ∈ rho.sel .poll) :
    calendarCalls (dutyCuts S epochOf rho hn v nd (.poll t)) =
      if (nd.st.1 hn).envelope.fgDue then [true] else [] := by
  classical
  rw (config := { transparency := .default }) [dutyCuts_eq]
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role (.poll t))
        from
        hsel)]
  rw (config := { transparency := .default })
    [calendarCalls_append, actCuts_poll, calendarCalls_pollCuts,
    calendarCalls_releaseCuts, List.append_nil]

open Classical in
omit [DecidableEq V] in
theorem calendarCalls_dutyCuts_pollPropose (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        t
    (hsel : rho.ownKey v ∈ rho.sel .poll) :
    calendarCalls (dutyCuts S epochOf rho hn v nd (.pollPropose t)) =
      if (S.params (pubOf E) hn).toParams.IsPublic (nd.st.1 hn).envelope.now
        then [false] else [] := by
  classical
  rw (config := { transparency := .default }) [dutyCuts_eq]
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.pollPropose t))
        from hsel)]
  rw (config := { transparency := .default })
    [calendarCalls_append, actCuts_pollPropose, calendarCalls_tickCuts,
    calendarCalls_releaseCuts, List.append_nil]

omit [DecidableEq V] in
/-- Apart from the public tick duty, the engine can only consume a pending
source update, never create a new tick or rearm the update flag. -/
theorem calendarCalls_duties_no_tick (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (ShapeDuty S.vote.Kind))
    (hds : ∀ t, .pollPropose t ∉ ds)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hd : (nd.st.1 hn).envelope.fgDue = false) :
    calendarCalls (dutiesCuts S epochOf rho hn v nd ds) = [] := by
  induction ds generalizing nd with
  | nil => rw (config := { transparency := .default }) [dutiesCuts_nil, calendarCalls_nil]
  | cons d ds ih =>
    have htail : ∀ t, ShapeDuty.pollPropose t ∉ ds :=
      fun t ht => hds t (List.mem_cons_of_mem _ ht)
    rw (config := { transparency := .default }) [dutiesCuts_cons, calendarCalls_append]
    cases d with
    | pollPropose t => exact (hds t List.mem_cons_self).elim
    | poll t =>
      rw (config := { transparency := .default })
        [calendarCalls_dutyCuts_poll S epochOf rho hn _ _ _ hsel, hd]
      simp only [Bool.false_eq_true, ite_false, List.nil_append]
      exact ih _ htail (dutyStep_poll_due S epochOf rho hn _ _ _ hsel)
    | propose s hs =>
      rw (config := { transparency := .default }) [calendarCalls_dutyCuts_propose, List.nil_append]
      apply ih _ htail
      exact (congrArg Prod.snd (dutyStep_propose_clock_due S epochOf rho hn _ _ s hs)).trans hd
    | act s k =>
      rw (config := { transparency := .default }) [calendarCalls_dutyCuts_act, List.nil_append]
      apply ih _ htail
      rw (config := { transparency := .default }) [rho.dutyStep_eq]
      split
      · apply Model.releaseAll_invariant
          (fun st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
              E).State =>
            (st.1 hn).envelope.fgDue = false) rho.hash (rho.ownKey v)
        · intro st o hs _ h
          exact (recordOwn_due (st.1 hn) o hs).trans h
        · exact hd
      · exact hd

open Classical in
omit [DecidableEq V] in
/-- The leading drains are calendar stutters when the engine starts with no
pending update; the public tick then supplies its unique clock call. -/
theorem calendarCalls_leadingDuties (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        t
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hd : (nd.st.1 hn).envelope.fgDue = false) :
    calendarCalls (dutiesCuts S epochOf rho hn v nd [.poll t, .poll t, .pollPropose t]) =
      if (S.params (pubOf E) hn).toParams.IsPublic (nd.st.1 hn).envelope.now
        then [false] else [] := by
  rw (config := { transparency := .default })
    [dutiesCuts_cons, calendarCalls_append, calendarCalls_dutyCuts_poll S epochOf rho hn _ _ _ hsel,
      hd]
  simp only [Bool.false_eq_true, ite_false, List.nil_append]
  rw (config := { transparency := .default })
    [dutiesCuts_cons, calendarCalls_append, calendarCalls_dutyCuts_poll S epochOf rho hn _ _ _ hsel,
      dutyStep_poll_due S epochOf rho hn _ _ _ hsel]
  simp only [Bool.false_eq_true, ite_false, List.nil_append]
  rw (config := { transparency := .default })
    [dutiesCuts_cons, calendarCalls_append, dutiesCuts_nil, calendarCalls_nil,
      List.append_nil, calendarCalls_dutyCuts_pollPropose S epochOf rho hn _ _ _ hsel,
      dutyStep_poll_now S epochOf rho hn _ _ _ hsel, dutyStep_poll_now S epochOf rho hn _ _ _ hsel]

open Classical in
omit [DecidableEq V] in
/-- The native flag immediately after the leading drains and public tick is
the signing calendar at that clock, or false at a private clock. -/
theorem leadingDuties_due (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        t
    (hsel : rho.ownKey v ∈ rho.sel .poll) :
    let mid := (rho.dutyStep v (rho.dutyStep v nd (.poll t)).1 (.poll t)).1
    let post := (rho.dutyStep v mid (.pollPropose t)).1.st.1 hn
    post.envelope.fgDue =
      if (S.params (pubOf E) hn).toParams.IsPublic (nd.st.1 hn).envelope.now then
        S.sign (pubOf E) (mid.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      else false := by
  dsimp only
  rw [dutyStep_pollPropose_state S epochOf rho hn _ _ _ hsel]
  change (NodeAsChainShape.nodeTick (AsChainShape.adapter _ _)
    ((rho.dutyStep v (rho.dutyStep v nd (.poll t)).1 (.poll t)).1.st.1 hn)).envelope.fgDue = _
  rw [nodeTick_due, dutyStep_poll_now S epochOf rho hn _ _ _ hsel,
    dutyStep_poll_now S epochOf rho hn _ _ _ hsel, dutyStep_poll_due S epochOf rho hn _ _ _ hsel]

omit [DecidableEq V] in
theorem calendarCalls_proposeAt (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        t :
    calendarCalls (dutiesCuts S epochOf rho hn v nd
      ((skeleton (pubOf E) S.vote).proposeAt t)) = [] ∧
    let post := (rho.runDuties v nd ((skeleton (pubOf E) S.vote).proposeAt t)).1.st.1 hn
    (post.envelope.now, post.envelope.fgDue) =
      ((nd.st.1 hn).envelope.now, (nd.st.1 hn).envelope.fgDue) := by
  rcases Goldilocks.Simulation.Skeleton.proposeAt_cases (skeleton (pubOf E) S.vote) t with
    ⟨he, _⟩ | ⟨s, hs, he, _⟩
  · rw [he]
    constructor
    · rw (config := { transparency := .default }) [dutiesCuts_nil, calendarCalls_nil]
    · rfl
  · rw [he]
    constructor
    · rw (config := { transparency := .default })
        [dutiesCuts_cons, calendarCalls_append, calendarCalls_dutyCuts_propose,
        dutiesCuts_nil, calendarCalls_nil, List.nil_append]
    · exact dutyStep_propose_clock_due S epochOf rho hn _ _ s hs

omit [DecidableEq V] in
theorem calendarCalls_duties_append (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (xs ys : List (ShapeDuty S.vote.Kind)) :
    calendarCalls (dutiesCuts S epochOf rho hn v nd (xs ++ ys)) =
      calendarCalls (dutiesCuts S epochOf rho hn v nd xs) ++
        calendarCalls (dutiesCuts S epochOf rho hn v (rho.runDuties v nd xs).1 ys) := by
  induction xs generalizing nd with
  | nil =>
    rw (config := { transparency := .default })
      [List.nil_append, dutiesCuts_nil, calendarCalls_nil, rho.runDuties_nil, List.nil_append]
  | cons x xs ih =>
    rw (config := { transparency := .default })
      [List.cons_append, dutiesCuts_cons, calendarCalls_append, ih, dutiesCuts_cons,
        calendarCalls_append, rho.runDuties_cons, List.append_assoc]

open Classical in
omit [DecidableEq V] in
/-- The native duty sequence has one tick and, exactly when armed at that
tick, one source update. The two trailing polls cannot sign twice. -/
theorem calendarCalls_tickDuties (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        t
    (ht : 0 ≤ t) (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hd : (nd.st.1 hn).envelope.fgDue = false) :
    let mid := (rho.dutyStep v (rho.dutyStep v nd (.poll t.toNat)).1 (.poll t.toNat)).1
    calendarCalls (dutiesCuts S epochOf rho hn v nd
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t)) =
      if (S.params (pubOf E) hn).toParams.IsPublic (nd.st.1 hn).envelope.now then
        [false] ++ if S.sign (pubOf E) (mid.st.1 hn).envelope.self
          (nd.st.1 hn).envelope.now then [true] else []
      else [] := by
  dsimp only
  let pre := (rho.runDuties v nd
    [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]).1
  let next := (rho.runDuties v pre ((skeleton (pubOf E) S.vote).proposeAt t)).1
  have hpre := leadingDuties_due S epochOf rho hn v nd t.toNat hsel
  have hnext := (calendarCalls_proposeAt S epochOf rho hn v pre t).2
  have hduties : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E).duties t =
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
        (skeleton (pubOf E) S.vote).proposeAt t ++ [.poll t.toNat, .poll t.toNat] := by
    change (skeleton (pubOf E) S.vote).duties t = _
    simp only [Skeleton.duties, Skeleton.stepAt, skeleton, ht, ite_true,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append]
    rfl
  rw [hduties]
  rw (config := { transparency := .default })
    [calendarCalls_duties_append, calendarCalls_duties_append,
      rho.runDuties_append_fst]
  rw (config := { transparency := .default })
    [calendarCalls_leadingDuties S epochOf rho hn v nd _ hsel hd]
  change _ ++ calendarCalls (dutiesCuts S epochOf rho hn v pre
    ((skeleton (pubOf E) S.vote).proposeAt t)) ++
      calendarCalls (dutiesCuts S epochOf rho hn v next [.poll t.toNat, .poll t.toNat]) = _
  rw (config := { transparency := .default })
    [(calendarCalls_proposeAt S epochOf rho hn v pre t).1, List.append_nil]
  rw (config := { transparency := .default })
    [dutiesCuts_cons, calendarCalls_append, calendarCalls_dutyCuts_poll S epochOf rho hn _ _ _ hsel,
      dutiesCuts_cons, calendarCalls_append, calendarCalls_dutyCuts_poll S epochOf rho hn _ _ _
          hsel,
      dutyStep_poll_due S epochOf rho hn _ _ _ hsel, dutiesCuts_nil, calendarCalls_nil]
  simp only [Bool.false_eq_true, ite_false, List.append_nil]
  have hnxt : (next.st.1 hn).envelope.fgDue = (pre.st.1 hn).envelope.fgDue :=
    congrArg Prod.snd hnext
  have hpr : (pre.st.1 hn).envelope.fgDue = _ := hpre
  rw [hnxt, hpr]
  split <;> simp only [ite_false, Bool.false_eq_true, List.nil_append]

omit [DecidableEq V] in
private theorem dutyStep_poll_self (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        t
    (hsel : rho.ownKey v ∈ rho.sel .poll) :
    ((rho.dutyStep v nd (.poll t)).1.st.1 hn).envelope.self =
      (nd.st.1 hn).envelope.self := by
  rw (config := { transparency := .default }) [rho.dutyStep_eq]
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role (.poll t))
        from
        hsel)]
  apply Model.releaseAll_invariant
    (fun st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State =>
      (st.1 hn).envelope.self = (nd.st.1 hn).envelope.self) rho.hash (rho.ownKey v)
  · intro st o hs _ h
    exact (congrArg Prod.fst (recordOwn_identity (st.1 hn) o hs)).trans h
  · dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact congrArg Prod.fst (pollBatch_identity _ _ (t : Time))

open Classical in
omit [DecidableEq V] in
/-- Calendar calls of an actual awake tick, with the signing calendar read
at the engine key and the actual tick time. -/
theorem calendarCalls_engineTickCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        t
    (ht : 0 ≤ t) (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hd : (nd.st.1 hn).envelope.fgDue = false)
    (hk : (nd.st.1 hn).envelope.self = rho.ownKey v) :
    calendarCalls (engineTickCuts S epochOf rho hn v t nd) =
      if E.awake v t && decide ((S.params (pubOf E) hn).toParams.IsPublic t) then
        [false] ++ if S.sign (pubOf E) (rho.ownKey v) t then [true] else []
      else [] := by
  rw [engineTickCuts_eq]
  by_cases hw : E.awake v t = true
  · rw [ite_eq_left hw, dutiesGossipCuts_eq, calendarCalls_append, calendarCalls_releaseCuts,
      List.append_nil]
    rw [calendarCalls_tickDuties S epochOf rho hn v
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock nd.st t
        (Model.mempool rho.inbox v t), nd.seen⟩ t ht hsel hd]
    rw [dutyStep_poll_self S epochOf rho hn _ _ _ hsel,
      dutyStep_poll_self S epochOf rho hn _ _ _ hsel]
    change (if (S.params (pubOf E) hn).toParams.IsPublic t then
      [false] ++ (if S.sign (pubOf E) (nd.st.1 hn).envelope.self t then [true] else [])
      else []) = _
    rw [hk, hw]
    simp only [Bool.true_and, decide_eq_true_eq]
  · rw [ite_eq_right hw, calendarCalls_nil]
    simp only [show E.awake v t = false from Bool.eq_false_iff.mpr hw,
      Bool.false_and, Bool.false_eq_true, ite_false]

omit [DecidableEq V] in
/-- Receipt traversal and the delivery poll do not tick or sign when the
engine starts with its boundary invariant. -/
theorem calendarCalls_engineDeliveryCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        t o
    (ht : 0 ≤ t) (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hd : (nd.st.1 hn).envelope.fgDue = false) :
    calendarCalls (engineDeliveryCuts S epochOf rho hn v t nd o) = [] := by
  rw (config := { transparency := .default })
    [engineDeliveryCuts_eq, calendarCalls_append, calendarCalls_visitCuts,
    List.nil_append, dutiesGossipCuts_eq, calendarCalls_append, calendarCalls_releaseCuts,
    List.append_nil]
  apply calendarCalls_duties_no_tick S epochOf rho hn _ _ _ _ hsel
  · exact (process_due (nd.st.1 hn) o (Model.digests rho.hash o)).trans hd
  · intro s hs
    have he := Goldilocks.Simulation.deliverDuties_eq (E := E) S t ht
    change (skeleton (pubOf E) S.vote).deliverDuties t = _ at he
    change ShapeDuty.pollPropose s ∈ (skeleton (pubOf E) S.vote).deliverDuties t at hs
    rw [he] at hs
    change ShapeDuty.pollPropose s ∈ ([.poll t.toNat] : List (ShapeDuty S.vote.Kind)) at hs
    cases List.mem_singleton.mp hs

open Classical in
/-- Calendar calls of a tick in the actual native execution need no
honesty or publication assumptions. -/
theorem calendarCalls_actual_tick (hv : rho.ExecutionValid) {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) :
    calendarCalls (engineTickCuts S epochOf rho hn v t (rho.stateBefore i v)) =
      if (S.params (pubOf E) hn).toParams.IsPublic t then
        [false] ++ if S.sign (pubOf E) (rho.ownKey v) t then [true] else []
      else [] := by
  rw (config := { transparency := .default })
    [calendarCalls_engineTickCuts S epochOf rho hn v (rho.stateBefore i v) t
    (hv.in_horizon _ (List.mem_of_getElem? he)).1 (engine_poll_selected S epochOf rho hv v)
    (engine_outbox_due S epochOf rho hn hv v i).2 (self_eq_ownKey S epochOf rho hn v i)]
  simp only [hv.tick_awake _ _ (List.mem_of_getElem? he), Bool.true_and,
    decide_eq_true_eq]

theorem calendarCalls_actual_delivery (hv : rho.ExecutionValid) {v : V} {i : Nat}
    {t : Time} {o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Object}
    (he : rho.events[i]? = some (.deliver v o t)) :
    calendarCalls (engineDeliveryCuts S epochOf rho hn v t (rho.stateBefore i v) o) = [] :=
  calendarCalls_engineDeliveryCuts S epochOf rho hn v _ t o
    (hv.in_horizon _ (List.mem_of_getElem? he)).1 (engine_poll_selected S epochOf rho hv v)
    (engine_outbox_due S epochOf rho hn hv v i).2

open Classical in
/-- The calendar of the actual whole-engine group. Receipts and restarts
have no tick or source update; public ticks follow the setup calendar. -/
theorem calendarCalls_timedCutsAt (hv : rho.ExecutionValid) {i : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) :
    calendarCalls ((timedCutsAt S epochOf rho hn e.node i).map Prod.snd) =
      match e with
      | .tick v t => if (S.params (pubOf E) hn).toParams.IsPublic t then
          [false] ++ if S.sign (pubOf E) (rho.ownKey v) t then [true] else []
        else []
      | _ => [] := by
  cases e with
  | tick v t =>
    dsimp only [Model.Event.node]
    rw [timedCutsAt_tick S epochOf rho hn v i t he, List.map_map]
    rw (config := { transparency := .default }) [show
      (Prod.snd ∘ fun c : Cut (goldilocksNode (S.params (pubOf E) hn)) => (t, c)) = id from rfl,
      List.map_id]
    exact calendarCalls_actual_tick S epochOf rho hn hv he
  | deliver v o t =>
    dsimp only [Model.Event.node]
    rw [timedCutsAt_deliver S epochOf rho hn v i t o he, List.map_map]
    rw (config := { transparency := .default }) [show
      (Prod.snd ∘ fun c : Cut (goldilocksNode (S.params (pubOf E) hn)) =>
        ((stateAt S epochOf rho hn v i).envelope.now, c)) = id from rfl, List.map_id]
    simpa only [engineDeliveryCuts_eq, stateAt] using
      calendarCalls_actual_delivery S epochOf rho hn hv he
  | restart v t =>
    dsimp only [Model.Event.node]
    rw [timedCutsAt_restart S epochOf rho hn v i t he, List.map_map]
    rw (config := { transparency := .default }) [show
      (Prod.snd ∘ fun c : Cut (goldilocksNode (S.params (pubOf E) hn)) => (t, c)) = id from rfl,
      List.map_id, calendarCalls_restartCuts]

end Consensus.Goldilocks.Dynasty.Simulation
