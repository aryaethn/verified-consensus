module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Votes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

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

/-- The regular tally precedes any walk tally from the simultaneous PTC vote.
It uses the unrestricted held set but only the early support set. -/
theorem AC.tick_regular_tally {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} (self : Fin sp.n)
    (hjoin : joined sp A t) (hslot : sp.slot t = s + 1)
    (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ) :
    let q : Tally sp.n := ⟨.regular, Φ, t, s, {A.headView Φ s ⊤ with support :=
      (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support}, none, none, none⟩
    ∃ qs, (tick sp A Φ t self).1.tallies = qs ++ q :: A.tallies := by
  classical
  intro q
  have hhead : t ≠ sp.ts (sp.slot t) + sp.Δ := by
    have hΔ : 0 < sp.Δ := sp.toParams.hΔ
    intro he
    have he' : sp.Δ + sp.Δ = sp.Δ := by
      simpa only [two_mul] using add_left_cancel (ht.symm.trans he)
    exact (ne_of_gt (lt_add_of_pos_right _ hΔ)) he'
  have hreg : (regular sp A Φ t s).tallies = q :: A.tallies := by
    unfold regular
    dsimp only
    split
    · rfl
    · simp only [record]
      split_ifs <;> rfl
  unfold tick
  rw [ite_eq_right (not_not_intro hjoin), ite_eq_right hhead, ite_eq_left ht, hslot]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  split
  · have ⟨w, hw⟩ : ∃ w, (walk sp (regular sp A Φ t s) Φ t false true).1.tallies =
        w :: (regular sp A Φ t s).tallies := ⟨_, rfl⟩
    refine ⟨[w], ?_⟩
    change (walk sp (regular sp A Φ t s) Φ t false true).1.tallies = _
    rw [hw, hreg, List.singleton_append]
  · exact ⟨[], hreg⟩

/-- The native regular tick contributes its exact tally to the event's read list,
not just to the AC state at the first call. -/
theorem regularTally_mem_talliesAt (hv : (epbsSystem ep V).Valid r) {y : V} {j s : Nat} {t : Time}
    (he : r.2.events[j]? = some (.tick y t))
    (hj : AC.joined (Family.params (Reads.atCut r y j)) (Reads.atCut r y j).node.ac t)
    (hs : (Family.params (Reads.atCut r y j)).slot t = s + 1)
    (ht : let sp := Family.params (Reads.atCut r y j); t = sp.ts (sp.slot t) + 2 * sp.Δ) :
    let L := Reads.atCut r y j
    let sp := Family.params L
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    let q : Tally sp.n := ⟨.regular, Φ, t, s, {A.headView Φ s ⊤ with support :=
      (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support}, none, none, none⟩
    q ∈ Reads.talliesAt r y j := by
  intro L sp A Φ q
  let pre := (Family.tickPre r y j t []).1.st
  let post := {pre with node := (Goldilocks.Node.acCall pre.key pre.node t .tick).1}
  obtain ⟨_, inp, hnode⟩ := Family.tickPre_nil r y j t
  change pre.node = {L.node with ac := {L.node.ac with input := inp}} at hnode
  have hjoin : AC.joined sp (eraseState pre.node.ac) t := by rw [hnode]; exact hj
  have hstart : ∃ qs, post.node.ac.tallies = qs ++ q :: L.node.ac.tallies := by
    have h := AC.tick_regular_tally (A := eraseState pre.node.ac)
      (Φ := eraseFrame (Goldilocks.Node.frame pre.node)) pre.key (t := t) (s := s) hjoin hs ht
    change ∃ qs, (AC.tick sp (eraseState pre.node.ac) (eraseFrame (Goldilocks.Node.frame pre.node))
      t pre.key).1.tallies = qs ++ q :: L.node.ac.tallies
    rw [hnode] at h ⊢
    exact h
  have hawake := hv.tick_awake y t (List.mem_of_getElem? he)
  have hpost : Compat.WMoved r post (Reads.atCut r y (j + 1)) :=
    Family.nodeStepOn_tickCall r hv (Compat.wMoved_step r post _ (fun _ => True)) y he hawake
      trivial Compat.wMoved_refl
  obtain ⟨after, ha, _⟩ := Compat.wMoved_iff.mp hpost
  obtain ⟨before, hb⟩ := hstart
  have h : (Reads.atCut r y (j + 1)).node.ac.tallies =
      (after ++ before ++ [q]) ++ (Reads.atCut r y j).node.ac.tallies := by
    rw [ha, hb]
    simp only [List.append_assoc, List.singleton_append, L]
  exact (mem_talliesAt_of_append h).mpr (List.mem_append_right _ (List.mem_singleton_self q))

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
        (Reads.atCut r y j).key e.acPre ℓ.frame t .tick).1 ∧
      e.acPost = (Family.act ((Model.protoOf (epbsFamily ep) r.1).clock
        (Reads.atCut r y j) t (Model.mempool r.2.inbox y t)) (.tick t)).1.node.ac ∧
      e.acPre = {(Reads.atCut r y j).node.ac with
        input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} ∧
      ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node := by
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
  refine ⟨j, e, ℓ, hstamp, event_lt_endCut hj hstamp.le, he', ?_, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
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

/-- A ready read supplies a real component call at its deadline, even when the
deadline is the horizon. -/
theorem ReadyRead.exists_call_at (hv : (epbsSystem ep V).Valid r)
    {y : V} {t : Time} (h : ReadyRead ep r y t) :
    ∃ j, IsCall r y j ∧ evtTime r j = t := by
  have hc : 0 ≤ (epbsSystem ep V).cDur (epbsContract ep) r :=
    mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le
  have hawake := h.2.2.2 t (max_le h.1
    ((sub_le_self _ zero_le_one).trans (sub_le_self _ hc))) le_rfl
  obtain ⟨j, e, _, ht, _, he, hlog, _⟩ := tick_call_at hv h.1 h.2.1 h.2.2.1 hawake
  refine ⟨j, ⟨(List.getElem?_eq_some_iff.mp he).1, ?_⟩, ht⟩
  intro hempty
  rw [hempty] at hlog
  cases hlog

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

namespace Family

variable {p : Model.Public}

private def readFields (L : Local ep p) : List Lock × Node :=
  (L.node.ac.locks, L.node.ac.latestConfirmed)

private theorem onMessage_readFields (L : Local ep p) (m : Message p.n)
    (ht : L.time = (params L).ts ((params L).slot L.time) + 2 * (params L).Δ) :
    readFields (publish L none (Goldilocks.Node.onMessage L.key L.node L.time m)) =
      readFields L := by
  obtain ⟨hl, hr⟩ := regularPhase_input_read_fields (A := L.node.ac)
    (Φ := Goldilocks.Node.frame L.node) ht L.key (.message m) (Or.inl ⟨m, rfl⟩)
  exact Prod.ext hl hr

private theorem onBlock_readFields (L : Local ep p) (B : Beacon p.n)
    (ht : L.time = (params L).ts ((params L).slot L.time) + 2 * (params L).Δ) :
    (let A := (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac
     (A.locks, A.latestConfirmed)) = readFields L := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · rfl
  split
  · rfl
  rename_i fg _
  obtain ⟨hl, hr⟩ := regularPhase_input_read_fields (A := L.node.ac)
    (Φ := Goldilocks.Node.frame {L.node with fg}) ht L.key (.block B) (Or.inr ⟨B, rfl⟩)
  exact Prod.ext hl hr

set_option backward.isDefEq.respectTransparency false in
private theorem ingest_readFields (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat))
    (ht : L.time = (params L).ts ((params L).slot L.time) + 2 * (params L).Δ) :
    readFields (ingest L o ds) = readFields L := by
  classical
  unfold ingest
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · split <;> rfl
  split
  · split
    · exact onMessage_readFields _ _ ht
    · rfl
  · split <;> rfl
  · rfl
  · rename_i i _
    split
    · rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = s
        let decl := Function.update L.node.ac.declarations B.root
          (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)
        let U : Local ep p := {L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := publish U (some o) (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hW : readFields W = readFields L := onBlock_readFields U B ht
        have go (b : Prop) (db : Decidable b) (rl : List (Wire.Object p.n)) certs rs :
            readFields (@ite _ b db
              {W with relay := rl, certificates := certs, reservations := rs} W) =
              readFields L := by
          split <;> exact hW
        exact go _ _ _ _ _
      · rfl
    · rfl

private theorem release_readFields (L : Local ep p) :
    (release L).time = L.time ∧ readFields (release L) = readFields L := by
  unfold release
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

private theorem retry_readFields (L : Local ep p) (n : Nat)
    (ht : L.time = (params L).ts ((params L).slot L.time) + 2 * (params L).Δ) :
    (retry n L).time = L.time ∧ readFields (retry n L) = readFields L := by
  classical
  induction n generalizing L with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [retry]
    split
    · exact ⟨rfl, rfl⟩
    · rename_i e _
      let U := {L with pending := L.pending.erase e}
      let W := ingest U e.1 e.2
      have hW : W.time = L.time := congrArg Prod.snd (ingest_key_time U e.1 e.2)
      have hfields : readFields W = readFields L := ingest_readFields U e.1 e.2 ht
      have hZ := release_readFields W
      have htime := hZ.1.trans hW
      obtain ⟨h₁, h₂⟩ := ih (release W) (by rw [htime]; exact ht)
      exact ⟨h₁.trans htime, h₂.trans (hZ.2.trans hfields)⟩

private theorem ingest_release_retry_readFields (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (count : Local ep p → Nat)
    (ht : L.time = (params L).ts ((params L).slot L.time) + 2 * (params L).Δ) :
    let W := release (ingest L o ds)
    (retry (count W) W).time = L.time ∧ readFields (retry (count W) W) = readFields L := by
  let U := ingest L o ds
  let W := release U
  have hU : U.time = L.time := congrArg Prod.snd (ingest_key_time L o ds)
  have hW := release_readFields U
  have htime : W.time = L.time := hW.1.trans hU
  obtain ⟨h₁, h₂⟩ := retry_readFields W (count W) (by rw [htime]; exact ht)
  exact ⟨h₁.trans htime, h₂.trans (hW.2.trans (ingest_readFields L o ds ht))⟩

set_option backward.isDefEq.respectTransparency false in
private theorem recordOwn_readFields (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat))
    (ht : L.time = (params L).ts ((params L).slot L.time) + 2 * (params L).Δ) :
    readFields (recordOwn L o ds) = readFields L := by
  classical
  have hu := ingest_release_retry_readFields (noteProposals L [o] ds) o ds
    (fun W => if L.atTick then 0 else W.pending.length) ht
  let W₀ := release (ingest (noteProposals L [o] ds) o ds)
  change (retry (if L.atTick then 0 else W₀.pending.length) W₀).time = L.time ∧
    readFields (retry (if L.atTick then 0 else W₀.pending.length) W₀) = readFields L at hu
  unfold recordOwn
  dsimp only
  generalize retry (if L.atTick then 0 else W₀.pending.length) W₀ = U at hu ⊢
  split
  · split
    · rename_i e _ _
      let m : Message p.n := .observation ⟨e.slot,e.root,e.payload⟩
      let W := publish U none (Goldilocks.Node.onMessage U.key U.node U.time m)
      have hW : W.time = L.time := hu.1
      exact (retry_readFields W _ (by rw [hW]; exact ht)).2.trans
        ((onMessage_readFields U m (by rw [hu.1]; exact ht)).trans hu.2)
    · exact hu.2
  · exact hu.2

private theorem process_readFields (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat))
    (ht : L.time = (params L).ts ((params L).slot L.time) + 2 * (params L).Δ) :
    (process L o ds).time = L.time ∧ readFields (process L o ds) = readFields L := by
  unfold process
  refine List.foldlRecOn (b := noteProposals L o.parts ds)
    (motive := fun U => U.time = L.time ∧ readFields U = readFields L) _ _ ⟨rfl, rfl⟩ ?_
  intro U hU x _
  obtain ⟨ht', hf'⟩ := ingest_release_retry_readFields U x ds (·.pending.length)
    (by rw [hU.1]; exact ht)
  exact ⟨ht'.trans hU.1, hf'.trans hU.2⟩

/-- Own recording at the cutoff does not rewrite either AC read field, including
when recording an envelope triggers an observation and retries deferred blocks. -/
theorem recordOwn_regularPhase_read_fields (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat))
    (ht : L.time = (params L).ts ((params L).slot L.time) + 2 * (params L).Δ) :
    let U := recordOwn L o ds
    U.node.ac.locks = L.node.ac.locks ∧ U.node.ac.latestConfirmed = L.node.ac.latestConfirmed := by
  have h := recordOwn_readFields L o ds ht
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The duties after the regular tick preserve its read fields. The schedule must
separately rule out a second tick and a proposal, and keep receive at this time. -/
theorem act_regularPhase_read_fields (L : Local ep p) (d : Duty)
    (ht : L.time = (params L).ts ((params L).slot L.time) + 2 * (params L).Δ)
    (hd : d = .retry ∨ d = .receive L.time ∨ d = .release ∨ d = .attest ∨ ∃ s, d = .offer s) :
    let U := (act L d).1
    U.node.ac.locks = L.node.ac.locks ∧ U.node.ac.latestConfirmed = L.node.ac.latestConfirmed := by
  classical
  suffices h : readFields (act L d).1 = readFields L from
    ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  rcases hd with rfl | rfl | rfl | rfl | ⟨s,rfl⟩
  · exact (retry_readFields L _ ht).2
  · let S : Local ep p := {L with inbox := []}
    change readFields (L.inbox.foldl (fun u e => process u e.1 e.2) S) = readFields L
    suffices h : (L.inbox.foldl (fun u e => process u e.1 e.2) S).time = L.time ∧
        readFields (L.inbox.foldl (fun u e => process u e.1 e.2) S) = readFields L from h.2
    refine List.foldlRecOn (b := S)
      (motive := fun U => U.time = L.time ∧ readFields U = readFields L) _ _ ⟨rfl, rfl⟩ ?_
    intro U hU e _
    obtain ⟨ht', hf'⟩ := process_readFields U e.1 e.2 (by rw [hU.1]; exact ht)
    exact ⟨ht'.trans hU.1, hf'.trans hU.2⟩
  · exact (release_readFields L).2
  · unfold act
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  · unfold act
    dsimp only
    split <;> rfl

end Family

private def AtRegular (start : Family.Local ep (Model.pubOf r.1))
    (L : Family.Local ep (Model.pubOf r.1)) : Prop :=
  L.time = start.time ∧ L.node.ac.locks = start.node.ac.locks ∧
    L.node.ac.latestConfirmed = start.node.ac.latestConfirmed

private theorem AtRegular.recordOwn {start L : Family.Local ep (Model.pubOf r.1)}
    (h : AtRegular (r := r) start L)
    (ht : start.time = (Family.params start).ts ((Family.params start).slot start.time) +
      2 * (Family.params start).Δ) (o : Wire.Object (Fintype.card V)) (ds) :
    AtRegular (r := r) start (Family.recordOwn L o ds) := by
  have hL : L.time = (Family.params L).ts ((Family.params L).slot L.time) +
      2 * (Family.params L).Δ := by rw [h.1]; exact ht
  have ⟨hl, hr⟩ := Family.recordOwn_regularPhase_read_fields L o ds hL
  exact ⟨(congrArg Prod.snd (Family.recordOwn_key_time L o ds)).trans h.1,
    hl.trans h.2.1, hr.trans h.2.2⟩

private theorem AtRegular.act {start L : Family.Local ep (Model.pubOf r.1)}
    (h : AtRegular (r := r) start L)
    (ht : start.time = (Family.params start).ts ((Family.params start).slot start.time) +
      2 * (Family.params start).Δ) (d : Duty)
    (hd : d = .retry ∨ d = .receive start.time ∨ d = .release ∨ d = .attest ∨
      ∃ s, d = .offer s) : AtRegular (r := r) start (Family.act L d).1 := by
  have hL : L.time = (Family.params L).ts ((Family.params L).slot L.time) +
      2 * (Family.params L).Δ := by rw [h.1]; exact ht
  have hLd := hd
  rw [← h.1] at hLd
  have ⟨hl, hr⟩ := Family.act_regularPhase_read_fields L d hL hLd
  refine ⟨(congrArg Prod.snd (Family.act_key_time L d)).trans ?_, hl.trans h.2.1,
    hr.trans h.2.2⟩
  rcases hd with rfl | rfl | rfl | rfl | ⟨_, rfl⟩ <;> first | exact h.1 | rfl

/-- A same-time delivery, including its receive, release, and gossip recordings,
does not undo the regular AC read fields. It may still change the FG frame. -/
theorem deliver_regularPhase_read_fields (y : V) (nd : CallLog.EngineNode ep r.1)
    (o : Wire.Object (Fintype.card V))
    (ht : nd.st.time = (Family.params nd.st).ts ((Family.params nd.st).slot nd.st.time) +
      2 * (Family.params nd.st).Δ) :
    let L := (r.2.deliver nd y o nd.st.time).1.st
    L.time = nd.st.time ∧ L.node.ac.locks = nd.st.node.ac.locks ∧
      L.node.ac.latestConfirmed = nd.st.node.ac.latestConfirmed := by
  change AtRegular (r := r) nd.st (r.2.deliver nd y o nd.st.time).1.st
  unfold Model.Run.deliver
  dsimp only
  refine Model.releaseAll_invariant (P := Model.protoOf (epbsFamily ep) r.1)
    (AtRegular (r := r) nd.st) _ _ _ _ ?_ ?_
  · intro L c ds _ h
    exact h.recordOwn ht c ds
  apply r.2.runDuties_invariant (AtRegular (r := r) nd.st)
  · intro L d hd h
    have hd' : (d : Duty) ∈ [Duty.receive nd.st.time, .release] := hd
    rcases List.mem_cons.mp hd' with hrecv | hrel
    · exact h.act ht d (Or.inr (Or.inl hrecv))
    · exact h.act ht d (Or.inr (Or.inr (Or.inl (List.mem_singleton.mp hrel))))
  · intro L c ds _ h
    exact h.recordOwn ht c ds
  · exact ⟨rfl, rfl, rfl⟩

/-- From the post-AC state of the first tick duty through the remainder of an
awake tick, the regular locks and record do not change. -/
theorem tick_regularPhase_read_fields (y : V) (nd : CallLog.EngineNode ep r.1) (t : Time)
    (hw : r.1.awake y t = true) (hs : r.2.ownKey y ∈ r.2.sel (.localDuty : Role))
    (ht : t = (Family.params nd.st).ts ((Family.params nd.st).slot t) +
      2 * (Family.params nd.st).Δ) :
    let P := Model.protoOf (epbsFamily ep) r.1
    let A := (Family.act (P.clock nd.st t (Model.mempool r.2.inbox y t)) (.tick t)).1
    let L := (r.2.tick nd y t).1.st
    L.time = t ∧ L.node.ac.locks = A.node.ac.locks ∧
      L.node.ac.latestConfirmed = A.node.ac.latestConfirmed := by
  let P := Model.protoOf (epbsFamily ep) r.1
  let N : CallLog.EngineNode ep r.1 :=
    ⟨P.clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
  let A := (Family.act N.st (.tick t)).1
  have hA : A.time = t := rfl
  have hphase : A.time = (Family.params A).ts ((Family.params A).slot A.time) +
      2 * (Family.params A).Δ := by rw [hA]; exact ht
  have hΔ : 0 < (r.1.ΔAC : Int) := r.1.ΔAC_pos
  have hmod : t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC := by
    have ht' : t = 4 * r.1.ΔAC * ((Family.params nd.st).slot t : Int) + 2 * r.1.ΔAC := ht
    have bounds (d : Int) (hd : 0 < d) : 0 ≤ 2 * d ∧ 2 * d < 4 * d := by omega
    obtain ⟨hlo, hhi⟩ := bounds _ hΔ
    calc
      t % (4 * r.1.ΔAC) = (2 * r.1.ΔAC) % (4 * r.1.ΔAC) := by
        conv_lhs => rw [ht', Int.mul_add_emod_self_left]
      _ = _ := Int.emod_eq_of_lt hlo hhi
  let ds := [Duty.offer ((t / (4 * r.1.ΔAC)).toNat + 1), .receive t, .release, .attest, .retry]
  have hds : P.duties t = .tick t :: ds := by
    change [Duty.tick t] ++
      (if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then [.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
      (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then [.offer ((t / (4 * r.1.ΔAC)).toNat + 1)]
        else []) ++ [.receive t, .release, .attest, .retry] = Duty.tick t :: ds
    have hne : 2 * r.1.ΔAC ≠ 0 := ne_of_gt (Int.mul_pos (by decide) hΔ)
    simp only [hmod, hne, and_false, ite_false, ite_true, List.append_nil, List.cons_append,
      List.nil_append, ds]
  change AtRegular (r := r) A (r.2.tick nd y t).1.st
  rw [r.2.tick_of_awake nd y t hw, hds]
  rw (config := {transparency := .default}) [r.2.runDuties_cons y N (Duty.tick t) ds]
  dsimp only
  refine Model.releaseAll_invariant (P := P) (AtRegular (r := r) A) _ _ _ _ ?_ ?_
  · intro L c ps _ h
    exact h.recordOwn hphase c ps
  apply r.2.runDuties_invariant (AtRegular (r := r) A)
  · intro L d hd h
    have hd' : (d : Duty) ∈ ds := hd
    have hm : d = .retry ∨ d = .receive A.time ∨ d = .release ∨ d = .attest ∨
        ∃ s, d = .offer s := by
      rw [hA]
      rcases List.mem_cons.mp hd' with ho | hd'
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, ho⟩)))
      · rcases List.mem_cons.mp hd' with hr | hd'
        · exact Or.inr (Or.inl hr)
        · rcases List.mem_cons.mp hd' with hl | hd'
          · exact Or.inr (Or.inr (Or.inl hl))
          · rcases List.mem_cons.mp hd' with ha | hd'
            · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
            · exact Or.inl (List.mem_singleton.mp hd')
    exact h.act hphase d hm
  · intro L c ps _ h
    exact h.recordOwn hphase c ps
  · rw (config := {transparency := .default}) [r.2.dutyStep_eq y N (Duty.tick t)]
    have hsel : r.2.ownKey y ∈ r.2.sel (P.role (.tick t)) := hs
    rw (config := {transparency := .default}) [ite_eq_left hsel]
    refine Model.releaseAll_invariant (P := P) (AtRegular (r := r) A) _ _ _ _ ?_ ?_
    · intro L c ps _ h
      exact h.recordOwn hphase c ps
    · exact ⟨rfl, rfl, rfl⟩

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

/-- Later events at the cutoff cannot repeat the reader's tick or restart it:
ticks are unique and restarts at that time are ordered before the tick. -/
theorem regularPhase_read_fields_to_endCut (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {t : Time} (he : r.2.events[j]? = some (.tick y t))
    (htime : (Reads.atCut r y (j + 1)).time = t)
    (ht : t = (Family.params (Reads.atCut r y (j + 1))).ts
      ((Family.params (Reads.atCut r y (j + 1))).slot t) +
        2 * (Family.params (Reads.atCut r y (j + 1))).Δ) :
    let c := ((epbsSystem ep V).trace r).endCut t
    let A := Reads.atCut r y (j + 1)
    let L := Reads.atCut r y c
    L.time = t ∧ L.node.ac.locks = A.node.ac.locks ∧
      L.node.ac.latestConfirmed = A.node.ac.latestConfirmed := by
  let c := ((epbsSystem ep V).trace r).endCut t
  let A := Reads.atCut r y (j + 1)
  have hv : r.2.ExecutionValid := hv
  have hstamp : evtTime r j = t := by simp [evtTime, Model.Run.cutTime, he, Model.Event.time]
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hc : c ≤ r.2.events.length := Nat.findGreatest_le _
  have hjc : j + 1 ≤ c := event_lt_endCut hj hstamp.le
  have mono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hcstamp : r.2.cutTime c ≤ t := Nat.findGreatest_spec
    (P := fun i => r.2.cutTime i ≤ t) (Nat.succ_le_of_lt hj) hstamp.le
  have keep : ∀ k, j + 1 ≤ k → k ≤ c → AtRegular (r := r) A (Reads.atCut r y k) := by
    intro k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, rfl, rfl⟩
    | succ k hjk ih =>
      intro hkc
      have hk : k < r.2.events.length := lt_of_lt_of_le hkc hc
      have h := ih (Nat.le_of_succ_le hkc)
      change AtRegular (r := r) A (r.2.stateBefore k y).st at h
      have hkEq := List.getElem?_eq_getElem hk
      have hkt : r.2.events[k].time = t := by
        have ht' : evtTime r k = t := le_antisymm ((mono _ _ hkc hc).trans hcstamp)
          (hstamp ▸ mono _ _ (by omega : j + 1 ≤ k + 1) (hkc.trans hc))
        simpa [evtTime, Model.Run.cutTime, hkEq] using ht'
      have horder := List.pairwise_iff_getElem.mp hv.sorted j k hj hk (by omega)
      rw [(List.getElem?_eq_some_iff.mp he).2] at horder
      generalize hE : r.2.events[k] = e at hkEq hkt horder
      change AtRegular (r := r) A (r.2.stateBefore (k + 1) y).st
      rw (config := {transparency := .default}) [r.2.stateBefore_succ hkEq]
      cases e with
      | restart v u =>
        change u = t at hkt
        subst u
        exfalso
        exact horder.elim (fun h => (lt_irrefl _ h)) (fun h => (by decide : ¬ (1 : Nat) ≤ 0) h.2)
      | tick v u =>
        change u = t at hkt
        subst u
        by_cases hvy : v = y
        · subst v
          have hsame := (List.Nodup.getElem_inj_iff hv.nodup (hi := hj) (hj := hk)).mp
            ((List.getElem?_eq_some_iff.mp he).2.trans hE.symm)
          omega
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm hvy)] using h
      | deliver v o u =>
        change u = t at hkt
        subst u
        by_cases hvy : v = y
        · subst v
          have hlocal : (Reads.atCut r y k).time = t := h.1.trans htime
          have hphase : (Reads.atCut r y k).time = (Family.params (Reads.atCut r y k)).ts
              ((Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time) +
                2 * (Family.params (Reads.atCut r y k)).Δ := by rw [hlocal]; exact ht
          obtain ⟨ht', hl, hr⟩ := deliver_regularPhase_read_fields (r := r) y
            (r.2.stateBefore k y) o hphase
          change (r.2.stateBefore k y).st.time = t at hlocal
          rw [hlocal] at ht' hl hr
          rw [Model.Run.step, Function.update_self]
          exact ⟨ht'.trans htime.symm, hl.trans h.2.1, hr.trans h.2.2⟩
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm hvy)] using h
  have h := keep c hjc le_rfl
  exact ⟨h.1.trans htime, h.2⟩

/-- At the regular deadline the end cut reads exactly the locks and record
of call zero. The logged frame still describes that call, not the end cut. -/
theorem regularCall_at_endCut (hv : (epbsSystem ep V).Valid r) {y : V} {t : Time}
    (ready : ReadyRead ep r y t)
    (phase : ∀ j, let sp := Family.params (Reads.atCut r y j)
      t = sp.ts (sp.slot t) + 2 * sp.Δ) :
    ∃ j e ℓ, evtTime r j = t ∧ (eventLog r y j)[0]? = some e ∧
      e.origin = .duty (.tick t) ∧ e.cut = .ac ℓ ∧ ℓ.call = .tick ∧
      e.acPost = ((epbsAC (Family.params (Reads.atCut r y j))).step
        (Reads.atCut r y j).key e.acPre ℓ.frame t .tick).1 ∧
      r.2.events[j]? = some (.tick y t) ∧
      e.acPre = {(Reads.atCut r y j).node.ac with
        input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} ∧
      ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node ∧
      let L := Reads.atCut r y (((epbsSystem ep V).trace r).endCut t)
      L.time = t ∧ L.node.ac.locks = e.acPost.locks ∧
        L.node.ac.latestConfirmed = e.acPost.latestConfirmed := by
  have hc : 0 ≤ (epbsSystem ep V).cDur (epbsContract ep) r :=
    mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le
  have hawake := ready.2.2.2 t (max_le ready.1
    ((sub_le_self _ zero_le_one).trans (sub_le_self _ hc))) le_rfl
  obtain ⟨j, e, ℓ, ht, _, he, hl, ho, hcut, hcall, hac, hact, hpre, hframe⟩ :=
    tick_call_at hv ready.1 ready.2.1 ready.2.2.1 hawake
  have valid : r.2.ExecutionValid := hv
  have hs : r.2.ownKey y ∈ r.2.sel (.localDuty : Role) := by
    rw [show r.2.sel .localDuty = Finset.univ from valid.selValid .localDuty]
    exact Finset.mem_univ _
  have step : Reads.atCut r y (j + 1) = (r.2.tick (r.2.stateBefore j y) y t).1.st := by
    change (r.2.stateBefore (j + 1) y).st = _
    rw (config := {transparency := .default}) [r.2.stateBefore_succ he]
    rw [Model.Run.step, Function.update_self]
  obtain ⟨hT, hL, hR⟩ := tick_regularPhase_read_fields y (r.2.stateBefore j y) t
    hawake hs (phase j)
  rw [← step] at hT hL hR
  obtain ⟨hT', hL', hR'⟩ := regularPhase_read_fields_to_endCut hv he hT (phase (j + 1))
  exact ⟨j, e, ℓ, ht, hl, ho, hcut, hcall, hac, he, hpre, hframe, hT',
    hL'.trans (hL.trans (congrArg State.locks hact.symm)),
    hR'.trans (hR.trans (congrArg State.latestConfirmed hact.symm))⟩

/-- The six-delay deadline of batch `s` is the regular phase of slot `s + 1`. -/
theorem batch_regularPhase (y : V) (j s : Nat) :
    let sp := Family.params (Reads.atCut r y j)
    let t := slotStart r s + 6 * r.1.ΔAC
    sp.slot t = s + 1 ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ := by
  let sp := Family.params (Reads.atCut r y j)
  let t := slotStart r s + 6 * r.1.ΔAC
  have hd : 0 < sp.Δ := sp.toParams.hΔ
  have ht : t = sp.ts (s + 1 : Nat) + 2 * sp.Δ := by
    change 4 * sp.Δ * (s : Int) + 6 * sp.Δ = 4 * sp.Δ * ((s + 1 : Nat) : Int) + 2 * sp.Δ
    push_cast
    ring
  have hlo : sp.ts (s + 1 : Nat) ≤ t := by
    rw [ht]
    exact le_add_of_nonneg_right (Int.mul_nonneg (by decide) hd.le)
  have hhi : t < sp.ts (s + 1 + 1 : Nat) := by
    rw [ht]
    simp only [Goldilocks.AC.ACParams.ts, Nat.cast_add, Nat.cast_one]
    linarith only [hd]
  have hslot := ProtocolBlocks.slot_of_mem sp (s + 1) hlo hhi
  exact ⟨hslot, by rw [hslot]; exact ht⟩

/-- A joined reader at the six-delay deadline sees the regular batch's two
stored fields, computed with the actual logged input rather than the end frame. -/
theorem batch_regularCall_at_endCut (hv : (epbsSystem ep V).Valid r) {y : V} {s : Nat}
    (ready : ReadyRead ep r y (slotStart r s + 6 * r.1.ΔAC)) :
    let t := slotStart r s + 6 * r.1.ΔAC
    ∃ j e ℓ, evtTime r j = t ∧ (eventLog r y j)[0]? = some e ∧
      e.origin = .duty (.tick t) ∧ e.cut = .ac ℓ ∧ ℓ.call = .tick ∧
      r.2.events[j]? = some (.tick y t) ∧
      e.acPre = {(Reads.atCut r y j).node.ac with
        input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} ∧
      ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node ∧
      let sp := Family.params (Reads.atCut r y j)
      let L := Reads.atCut r y (((epbsSystem ep V).trace r).endCut t)
      L.time = t ∧ (AC.joined sp (eraseState e.acPre) t →
        let R := AC.regular sp (eraseState e.acPre) (eraseFrame ℓ.frame) t s
        L.node.ac.locks = R.locks ∧ L.node.ac.latestConfirmed = R.latestConfirmed) := by
  let t := slotStart r s + 6 * r.1.ΔAC
  obtain ⟨j, e, ℓ, hj, he, ho, hc, hcall, hac, hev, hpre, hframe, ht, hl, hr⟩ :=
    regularCall_at_endCut hv ready (fun j => (batch_regularPhase (r := r) y j s).2)
  refine ⟨j, e, ℓ, hj, he, ho, hc, hcall, hev, hpre, hframe, ht, fun joined => ?_⟩
  obtain ⟨hslot, hphase⟩ := batch_regularPhase (r := r) y j s
  have h := regularCall_read_fields (r := r) (y := y) (j := j) (s := s)
    (e := e) (ℓ := ℓ) (hj.symm ▸ hac) ⟨hj.symm ▸ joined, hj.symm ▸ hslot, hj.symm ▸ hphase⟩
  rw [hj] at h
  exact ⟨hl.trans h.1, hr.trans h.2⟩

private theorem restartTime_le_atCut (y : V) {b : Time} (j : Nat)
    (bound : ∀ k < j, ∀ u, r.2.events[k]? = some (.restart y u) → u ≤ b) :
    (Reads.atCut r y j).node.ac.restartTime ≤ (b : WithBot Time) := by
  let Q := fun L : Family.Local ep (Model.pubOf r.1) => L.node.ac.restartTime ≤ (b : WithBot Time)
  change Q (r.2.stateBefore j y).st
  induction j with
  | zero => exact bot_le
  | succ k ih =>
    have hQ := ih (fun i hi u he => bound i (hi.trans (Nat.lt_succ_self _)) u he)
    cases he : r.2.events[k]? with
    | none =>
      have hlen : r.2.events.length ≤ k := List.getElem?_eq_none_iff.mp he
      unfold Model.Run.stateBefore at hQ ⊢
      rwa [List.take_of_length_le (hlen.trans (Nat.le_succ k)), ← List.take_of_length_le hlen]
    | some ev =>
      rw [r.2.stateBefore_succ he]
      by_cases hw : ev.node = y
      · have ha (L : Family.Local ep (Model.pubOf r.1)) d (h : Q L) : Q (Family.act L d).1 := by
          unfold Q at h ⊢
          rwa [act_restartTime]
        have hr (L : Family.Local ep (Model.pubOf r.1)) o ds (h : Q L) :
            Q (Family.recordOwn L o ds) := by
          unfold Q at h ⊢
          rwa [recordOwn_restartTime]
        cases ev with
        | tick w t =>
          change w = y at hw
          subst w
          rw [Model.Run.step, Function.update_self]
          exact r.2.tick_invariant Q _ y t (fun L d _ => ha L d) (fun L o ds _ => hr L o ds) hQ
        | deliver w o t =>
          change w = y at hw
          subst w
          rw [Model.Run.step, Function.update_self]
          exact r.2.deliver_invariant Q _ y o t (fun L d _ => ha L d)
            (fun L x ds _ => hr L x ds) hQ
        | restart w u =>
          change w = y at hw
          subst w
          rw [Model.Run.step, Function.update_self]
          exact WithBot.coe_le_coe.mpr (bound k (Nat.lt_succ_self _) u he)
      · cases ev <;> simp only [Model.Event.node] at hw <;>
          rw [Model.Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact hQ

/-- At the regular deadline, a ready reader in a Healthy interval is joined if
the batch starts after GST. A wake strictly after GST contradicts full participation. -/
theorem batch_joined_of_healthy {g : Time} {s : Nat} {y : V} {j : Nat}
    (hv : (epbsSystem ep V).Valid r)
    (healthy : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hg : max g 0 ≤ slotStart r s)
    (ready : ReadyRead ep r y (slotStart r s + 6 * r.1.ΔAC))
    (tick : r.2.events[j]? = some (.tick y (slotStart r s + 6 * r.1.ΔAC))) :
    let L := Reads.atCut r y j
    AC.joined (Family.params L) (eraseState L.node.ac) (slotStart r s + 6 * r.1.ΔAC) := by
  have hr := restartTime_le_atCut y (b := slotStart r s) j (r := r) fun k hkj u restart => by
    have valid : r.2.ExecutionValid := hv
    obtain ⟨-, -, asleep⟩ := valid.restart_at_wake y u (List.mem_of_getElem? restart)
    have htime := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (k + 1) (j + 1) (by omega) (List.getElem?_eq_some_iff.mp tick).1
    change r.2.cutTime (k + 1) ≤ r.2.cutTime (j + 1) at htime
    simp only [Model.Run.cutTime, restart, tick, Model.Event.time] at htime
    by_contra hn
    have hlo := hg.trans (Int.le_sub_one_iff.mpr (lt_of_not_ge hn))
    have hhi : u - 1 ≤ slotStart r s + 6 * r.1.ΔAC := (sub_le_self _ (by decide)).trans htime
    have awake := healthy.2.1.2 y (u - 1) hlo (hhi.trans ready.2.1)
      (fun hf => ready.2.2.1 (r.2.point.faultyAt_mono hhi hf))
    change r.1.awake y (u - 1) = true at awake
    rw [asleep] at awake
    cases awake
  dsimp only
  unfold AC.joined
  rw [(batch_regularPhase (r := r) y j s).1]
  have ht : 4 * r.1.ΔAC * (((s + 1 : Nat) : Int) - 1) = slotStart r s := by
    unfold slotStart
    push_cast
    ring
  exact (congrArg (fun t : Time => (t : WithBot Time)) ht).symm ▸ hr

end Consensus.EpbsGoldilocks

end
