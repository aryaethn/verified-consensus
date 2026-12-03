module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Lemmas.Model.Laws

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

/-- The clock of the proposing event is the slot start, not the clock of the cut
before it. -/
theorem Proposed.evtTime_eq_slotStart {i : Nat} {B : Beacon (Fintype.card V)}
    (h : Proposed ep r i B) : evtTime r i = slotStart r B.slot := by
  have he : r.2.events[i]? = some (.tick (r.2.key B.proposer) (slotStart r B.slot)) := h.1
  simp [evtTime, Model.Run.cutTime, he, Model.Event.time]

/-- A ready validator on a valid run ticks at the query time, even at the horizon.
Consequently the last cut through that time has that exact stamp and is ready. -/
theorem ReadyRead.readyCut_endCut (hv : (epbsSystem ep V).Valid r)
    {y : V} {t : Time} (h : ReadyRead ep r y t) :
    let j := ((epbsSystem ep V).trace r).endCut t
    r.2.cutTime j = t ∧ ReadyCut r y j := by
  have hv : r.2.ExecutionValid := hv
  let j := ((epbsSystem ep V).trace r).endCut t
  have hawake := h.2.2.2 t (max_le h.1 (by
    have hc : 0 ≤ (epbsSystem ep V).cDur (epbsContract ep) r :=
      mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le
    exact (sub_le_self _ zero_le_one).trans (sub_le_self _ hc))) le_rfl
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem (hv.tick_total y t h.1 h.2.1 h.2.2.1 hawake)
  have htick : r.2.cutTime (i + 1) = t := by
    simp [Model.Run.cutTime, List.getElem?_eq_getElem hi, he, Model.Event.time]
  have hij : i + 1 ≤ j := Nat.le_findGreatest (Nat.succ_le_of_lt hi) htick.le
  have hj : j ≤ r.2.events.length := Nat.findGreatest_le _
  have hle : r.2.cutTime j ≤ t := Nat.findGreatest_spec (P := fun i => r.2.cutTime i ≤ t)
    (Nat.succ_le_of_lt hi) htick.le
  have htime : ∀ a b, a ≤ b → b ≤ r.2.events.length → r.2.cutTime a ≤ r.2.cutTime b :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hstamp := le_antisymm hle (htick ▸ htime (i + 1) j hij hj)
  exact ⟨hstamp, hj, hstamp.symm ▸ h.2.2⟩

/-- All events stamped at or before `t` precede the end-of-time read. This includes
the regular confirmation at exactly the six-delay deadline. -/
theorem event_lt_endCut {i : Nat} {t : Time} (hi : i < r.2.events.length)
    (ht : evtTime r i ≤ t) : i < ((epbsSystem ep V).trace r).endCut t := by
  exact lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_findGreatest (Nat.succ_le_of_lt hi) ht)

/-- At the regular confirmation time, the native AC tick writes the previous batch's
locks and record. The simultaneous PTC vote cannot overwrite either. -/
theorem AC.tick_regular_read_fields {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} (self : Fin sp.n)
    (hjoin : joined sp A t) (hslot : sp.slot t = s + 1)
    (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ) :
    (tick sp A Φ t self).1.locks = (regular sp A Φ t s).locks ∧
      (tick sp A Φ t self).1.latestConfirmed = (regular sp A Φ t s).latestConfirmed := by
  classical
  have hhead : t ≠ sp.ts (sp.slot t) + sp.Δ := by
    have hΔ : 0 < sp.Δ := sp.toParams.hΔ
    intro he
    have he' : sp.Δ + sp.Δ = sp.Δ := by
      simpa only [two_mul] using add_left_cancel (ht.symm.trans he)
    exact (ne_of_gt (lt_add_of_pos_right _ hΔ)) he'
  unfold tick
  rw [ite_eq_right (not_not_intro hjoin), ite_eq_right hhead, ite_eq_left ht, hslot]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  split <;> exact ⟨rfl, rfl⟩

private theorem foldl_log_prefix {α β γ : Type} (f : β → α → β × List γ)
    (xs : List α) (b : β) (log : List γ) :
    (xs.foldl (fun (r : β × List γ) a => let u := f r.1 a; (u.1, r.2 ++ u.2)) (b, log)).2 =
      log ++ (CallLog.foldLog f b xs).2 := by
  induction xs generalizing b log with
  | nil => simp [CallLog.foldLog]
  | cons a xs ih =>
    simp only [CallLog.foldLog, List.foldl_cons, List.nil_append]
    rw [ih (f b a).1 (log ++ (f b a).2), ih (f b a).1 (f b a).2, List.append_assoc]

private theorem foldLog_cons_log {α β γ : Type} (f : β → α → β × List γ)
    (b : β) (a : α) (xs : List α) :
    (CallLog.foldLog f b (a :: xs)).2 = (f b a).2 ++ (CallLog.foldLog f (f b a).1 xs).2 := by
  simpa only [CallLog.foldLog, List.foldl_cons, List.nil_append] using
    foldl_log_prefix f xs (f b a).1 (f b a).2

/-- The native tick duty is the first component call of an honest awake reader's
event, before the tick's own recordings, receives, and retries. -/
theorem tick_call_at (hv : (epbsSystem ep V).Valid r) {y : V} {t : Time}
    (ht : 0 ≤ t) (horizon : t ≤ r.2.horizon) (hy : r.2.point.HonestAt y t)
    (awake : r.1.awake y t = true) :
    ∃ j e ℓ, evtTime r j = t ∧ j < ((epbsSystem ep V).trace r).endCut t ∧
      r.2.events[j]? = some (.tick y t) ∧ (eventLog r y j)[0]? = some e ∧
      e.origin = .duty (.tick t) ∧ e.cut = .ac ℓ ∧ ℓ.call = .tick ∧
      e.acPost = ((epbsAC (Family.params (Reads.atCut r y j))).step
        (Reads.atCut r y j).key e.acPre ℓ.frame t .tick).1 := by
  classical
  have valid : r.2.ExecutionValid := hv
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem (valid.tick_total y t ht horizon hy awake)
  have he' := (List.getElem?_eq_getElem hj).trans (congrArg some he)
  have hstamp : evtTime r j = t := by
    simp [evtTime, Model.Run.cutTime, he', Model.Event.time]
  have hs : r.2.ownKey y ∈ r.2.sel (.localDuty : Role) := by
    rw [show r.2.sel .localDuty = Finset.univ from valid.selValid .localDuty]
    exact Finset.mem_univ _
  let nd := r.2.stateBefore j y
  let P := Model.protoOf (epbsFamily ep) r.1
  let start : CallLog.EngineNode ep r.1 :=
    ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
  let c := Goldilocks.Node.acCall start.st.key start.st.node t .tick
  let ℓ := (⟨.tick, Goldilocks.Node.frame start.st.node,
    ((epbsAC (Family.params start.st)).step start.st.key start.st.node.ac
      (Goldilocks.Node.frame start.st.node) t .tick).2⟩ : Goldilocks.ACLabel (epbsAC _))
  let e : LogEntry (Family.params nd.st) := ⟨.duty (.tick t), .ac ℓ, start.st.node.ac, c.1.ac⟩
  refine ⟨j, e, ℓ, hstamp, event_lt_endCut hj hstamp.le, he', ?_, rfl, rfl, rfl, rfl⟩
  have hd : P.duties t = .tick t :: (P.duties t).tail := rfl
  have hsel : r.2.ownKey y ∈
      r.2.sel ((Model.protoOf (epbsFamily ep) r.1).role (.tick t)) := hs
  simp only [eventLog, he', CallLog.tickLog, awake, ite_true]
  change ((CallLog.runDutiesLog r.2 y start (P.duties t)).2 ++ _)[0]? = some e
  have hprefix : ∃ rest, (CallLog.runDutiesLog r.2 y start (P.duties t)).2 = e :: rest := by
    rw [hd]
    unfold CallLog.runDutiesLog
    rw (config := {transparency := .default}) [foldLog_cons_log]
    simp only [CallLog.dutyStepLog, ite_eq_left hsel]
    exact ⟨_, rfl⟩
  obtain ⟨rest, hh⟩ := hprefix
  rw [hh]
  rfl

/-- Exact post-call locks and record for the logged regular tick, before any
later component calls. The frame and pre-state used by regular are erased. -/
theorem regularCall_read_fields {y : V} {j s : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (hpost : e.acPost = ((epbsAC (Family.params (Reads.atCut r y j))).step
      (Reads.atCut r y j).key e.acPre ℓ.frame (evtTime r j) .tick).1)
    (h : let sp := Family.params (Reads.atCut r y j)
      let t := evtTime r j
      AC.joined sp (eraseState e.acPre) t ∧ sp.slot t = s + 1 ∧
        t = sp.ts (sp.slot t) + 2 * sp.Δ) :
    let R := AC.regular (Family.params (Reads.atCut r y j)) (eraseState e.acPre)
      (eraseFrame ℓ.frame) (evtTime r j) s
    e.acPost.locks = R.locks ∧ e.acPost.latestConfirmed = R.latestConfirmed := by
  rw [hpost]
  exact AC.tick_regular_read_fields _ h.1 h.2.1 h.2.2

private theorem after_head_deadline {sp : Goldilocks.AC.ACParams} {t : Time}
    (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ) : sp.ts (sp.slot t) + sp.Δ < t := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  calc
    sp.ts (sp.slot t) + sp.Δ < (sp.ts (sp.slot t) + sp.Δ) + sp.Δ := lt_add_of_pos_right _ hΔ
    _ = t := by rw [add_assoc, ← two_mul, ← ht]

private theorem optimistic_of_cutoff {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ) :
    AC.optimistic sp A Φ t = A := by
  have hoff : ¬t < sp.ts (sp.slot t) + 2 * sp.Δ := (le_of_eq ht.symm).not_gt
  simp [AC.optimistic, Confirmation.optimisticSelect, hoff]

private theorem tryHead_of_cutoff {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ)
    (self : Fin sp.n) : AC.tryHead sp A Φ t self = (A, []) := by
  simp [AC.tryHead, after_head_deadline ht]

/-- Neither kind of late input can run a HEAD attempt or optimistic update at
the regular phase. This concerns the stored fields, not frame/FG changes. -/
theorem regularPhase_input_read_fields {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ)
    (self : Fin sp.n) (c : (epbsAC sp).Call)
    (hc : (∃ m, c = .message m) ∨ ∃ B, c = .block B) :
    let U := ((epbsAC sp).step self A Φ t c).1
    U.locks = A.locks ∧ U.latestConfirmed = A.latestConfirmed := by
  classical
  rcases hc with ⟨m, rfl⟩ | ⟨B, rfl⟩
  · change (let R := (AC.tryHead sp (AC.optimistic sp (AC.receive sp (eraseState A) t m)
        (eraseFrame Φ) t) (eraseFrame Φ) t self).1
      R.locks = A.locks ∧ R.latestConfirmed = A.latestConfirmed)
    simp only [tryHead_of_cutoff ht, optimistic_of_cutoff ht]
    cases m <;> dsimp only [AC.receive] <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩
  · change (let U := if ∃ C u, (C,u) ∈ (eraseState A).blocks ∧ C.root = (eraseBlock B).root
        then eraseState A
        else {eraseState A with blocks := (eraseBlock B,t) :: (eraseState A).blocks}
      let R := (AC.tryHead sp (AC.optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t self).1
      R.locks = A.locks ∧ R.latestConfirmed = A.latestConfirmed)
    simp only [tryHead_of_cutoff ht, optimistic_of_cutoff ht]
    split <;> exact ⟨rfl, rfl⟩

/-- Actual subcalls after the tick call and through the end cut. Include both
later subcalls of the tick event and calls in later native events at the same time. -/
def InTickSuffix (r : (epbsSystem ep V).Run) (y : V) (j k p : Nat) : Prop :=
  k < ((epbsSystem ep V).trace r).endCut (evtTime r j) ∧
    p < (eventLog r y k).length ∧ (j < k ∨ j = k ∧ 0 < p)

/-- Later calls in this suffix have the same timestamp, not merely a bounded
timestamp. The order within that timestamp is still the engine/log order. -/
theorem InTickSuffix.time_eq (hv : (epbsSystem ep V).Valid r) {y : V} {j k p : Nat}
    (h : InTickSuffix r y j k p) : evtTime r k = evtTime r j := by
  let c := ((epbsSystem ep V).trace r).endCut (evtTime r j)
  have hc : c ≤ r.2.events.length := Nat.findGreatest_le _
  have hk : k + 1 ≤ c := h.1
  have hjk : j + 1 ≤ k + 1 := h.2.2.elim (fun h => by omega) (fun h => by omega)
  have hstamp : r.2.cutTime c ≤ evtTime r j :=
    Nat.findGreatest_spec (P := fun i => r.2.cutTime i ≤ evtTime r j)
      (hjk.trans (hk.trans hc)) le_rfl
  have mono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  exact le_antisymm ((mono _ _ hk hc).trans hstamp) (mono _ _ hjk (hk.trans hc))

/-- A prefix is protected either by a finalized floor that covers it in the run
(even after pruning), or by the record and live anchor in the current frame.
Keep the status of the protected node, including when it comes from an earlier read. -/
def ProtectedPrefixAt (r : (epbsSystem ep V).Run) (y : V) (k : Nat) (x : Node) : Prop :=
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  let floor : Node := ⟨Φ.F.root, .pending⟩
  RunExtends r x floor ∨
    (Extends Φ floor x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
      Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time))

end Consensus.EpbsGoldilocks

end
