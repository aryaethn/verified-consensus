module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.RegularClose

/-! # The regular update at the first call of an awake tick event -/

public section

namespace Consensus.EpbsGoldilocks.CallLog

open Family

private theorem runDutiesLog_cons {V : Type} [Fintype V] {ep : EpbsParams} {E : Env V}
    (ρ : Model.Run (epbsFamily ep) E) (nd : EngineNode ep E) (y : V) (d : Duty)
    (ds : List Duty) : (runDutiesLog ρ y nd (d :: ds)).2 = (dutyStepLog ρ y nd d).2 ++
      (runDutiesLog ρ y (dutyStepLog ρ y nd d).1.1 ds).2 := by
  let step := fun (r : (EngineNode ep E × List (Model.protoOf (epbsFamily ep) E).Object) ×
      List (LogEntry (params nd.st))) x =>
    let u := dutyStepLog ρ y r.1.1 x
    ((u.1.1, r.1.2 ++ u.1.2), r.2 ++ u.2)
  have acc (xs : List Duty) (start : EngineNode ep E) (sent es) :
      (xs.foldl step ((start, sent), es)).2 = es ++ (xs.foldl step ((start, []), [])).2 := by
    induction xs generalizing start sent es with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, step, List.nil_append]
      rw [ih, ih (dutyStepLog ρ y start x).1.1 (dutyStepLog ρ y start x).1.2]
      exact List.append_assoc _ _ _
  change ((d :: ds).foldl step ((nd, []), [])).2 = _
  simp only [List.foldl_cons, step, List.nil_append]
  exact acc _ _ _ _

private theorem tickLog_act_prefix {V : Type} [Fintype V] {ep : EpbsParams} {E : Env V}
    (ρ : Model.Run (epbsFamily ep) E) (nd : EngineNode ep E) (y : V) (t : Time)
    (hawake : E.awake y t) (hkey : ρ.ownKey y ∈ ρ.sel .localDuty) :
    ∃ tail, (tickLog ρ nd y t).2 =
      (actLog ((Model.protoOf (epbsFamily ep) E).clock nd.st t (Model.mempool ρ.inbox y t))
        (.tick t)).2 ++ tail := by
  unfold tickLog
  rw [ite_eq_left hawake]
  dsimp only
  let P := Model.protoOf (epbsFamily ep) E
  let start : EngineNode ep E := ⟨P.clock nd.st t (Model.mempool ρ.inbox y t), nd.seen⟩
  change ∃ tail, (runDutiesLog ρ y start (.tick t :: (P.duties t).tail)).2 ++ _ =
    (actLog start.st (.tick t)).2 ++ tail
  erw [runDutiesLog_cons ρ start y (.tick t) (P.duties t).tail]
  have hstep : ∃ tail, (dutyStepLog ρ y start (.tick t)).2 =
      (actLog start.st (.tick t)).2 ++ tail := by
    unfold dutyStepLog
    rw [ite_eq_left (show ρ.ownKey y ∈ ρ.sel (P.role (.tick t)) from hkey)]
    exact ⟨_, rfl⟩
  obtain ⟨tail, ht⟩ := hstep
  erw [ht]
  simp only [List.append_assoc]
  exact ⟨_, rfl⟩

/-- The first call of an awake tick event is the AC tick, before any release or
later duty. At the joined regular close its actual post-state has the update's locks. -/
theorem eventLog_regular_head {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    (r : (epbsSystem ep V).Run) (y : V) {j : Nat} {t : Time} {s : Nat}
    (he : r.2.events[j]? = some (.tick y t)) (hawake : r.1.awake y t)
    (hv : r.2.ExecutionValid) :
    let L := (Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore j y).st t
      (Model.mempool r.2.inbox y t)
    AC.joined (params L) (eraseState L.node.ac) t → (params L).slot t = s + 1 →
    t = (params L).ts ((params L).slot t) + 2 * (params L).Δ →
    ∃ e, (eventLog r y j)[0]? = some e ∧ e.origin = .duty (.tick t) ∧
      e.acPre = L.node.ac ∧
      e.acPost.locks = (AC.regular (params L) (eraseState L.node.ac)
        (eraseFrame L.node.fg.toFrame) t s).locks := by
  intro L hjoin hslot ht
  have hkey : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  obtain ⟨tail, hp⟩ := tickLog_act_prefix r.2 (r.2.stateBefore j y) y t hawake hkey
  obtain ⟨e, hlog, ho, hpre, hpost⟩ := actLog_tick_regular_locks L hjoin hslot ht
  refine ⟨e, ?_, ho, hpre, hpost⟩
  unfold eventLog
  rw [he]
  dsimp only
  rw [ite_eq_left (rfl : y = y)]
  change ((tickLog r.2 (r.2.stateBefore j y) y t).2)[0]? = some e
  erw [hp, hlog]
  rfl

end Consensus.EpbsGoldilocks.CallLog
