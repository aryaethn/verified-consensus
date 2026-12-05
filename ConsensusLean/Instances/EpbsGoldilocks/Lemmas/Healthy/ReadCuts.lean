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

open FGProjection.RunCuts in
/-- Replay an erased batch path in a later raw frame that still holds its start. The
wire header can differ in payment evidence; root uniqueness identifies its raw source. -/
private theorem batchFrame_transport (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {j k : Nat} {x w : Node}
    (hjk : j ≤ k) (hk : k ≤ r.2.events.length)
    (h : Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y j).node)) x w)
    (hx : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x w := by
  let Ψ := Goldilocks.Node.frame (Reads.atCut r y k).node
  have root := (heldBlocks_coherent hv hnc).1
  suffices tr : Extends Ψ x w ∧ ∃ W ∈ Ψ.tree, W.root = w.root from tr.1
  induction h with
  | refl => exact ⟨.refl, hx⟩
  | tail _ he ih =>
    obtain ⟨path, C, hC, hCr⟩ := ih
    obtain ⟨_, ⟨D, hD, rfl⟩, hDr, he⟩ := he
    have eq := root (mem_heldBlocks.mpr ⟨y, j, hD.1⟩) (mem_heldBlocks.mpr ⟨y, k, hC.1⟩)
      (hDr.trans hCr.symm)
    subst D
    rcases he with he | ⟨hp, _, ⟨E, hE, rfl⟩, hEr, hbind⟩
    · exact ⟨path.tail ⟨C, hC, hCr, Or.inl he⟩, C, hC, he.2.1.symm⟩
    · have hEt := store_tree_mono_le hjk hk hE.1
      have hEw : E ∈ Ψ.tree := ⟨hEt, hC.2.tail ⟨hC.1, hEt, hbind.1⟩⟩
      exact ⟨path.tail ⟨C, hC, hCr, Or.inr ⟨hp, E, hEw, hEr, hbind⟩⟩, E, hEw, hEr⟩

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

/-- The exact read is either the finalized floor or a node below the current
record. Even when the record is absent from the frame, the read extends the floor. -/
theorem confirmedReadAtCut_record_or_floor (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    let floor : Node := ⟨Φ.F.root, .pending⟩
    let tip := confirmedReadAtCut r y k
    Extends Φ floor tip ∧ (tip = floor ∨ Extends Φ tip L.node.ac.latestConfirmed) := by
  classical
  dsimp only [confirmedReadAtCut, AC.refinedTip, Confirmation.deepest]
  split
  · rename_i hgood
    exact ⟨hgood.choose_spec.1.1, Or.inr hgood.choose_spec.1.2.1⟩
  · exact ⟨.refl, Or.inl rfl⟩

/-- Read protection implies ancestry of the exact refined output. The floor
arm uses run ancestry because the protected node need not still be local. -/
theorem ProtectedPrefixAt.runExtends_read {y : V} {k : Nat} {x : Node}
    (h : ProtectedPrefixAt r y k x)
    (floorPresent : let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node; Φ.F ∈ Φ.tree)
    (lift : ∀ {a b : Node}, Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) a b →
      RunExtends r a b) : RunExtends r x (confirmedReadAtCut r y k) := by
  classical
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  rcases h with ⟨B, hB, hfloor⟩ | ⟨hFx, hRec, hAnchor⟩
  · obtain ⟨_, _, htip⟩ := lift (confirmedReadAtCut_record_or_floor r y k).1
    exact ⟨B, hB, hfloor.trans htip⟩
  · have held := Family.frame_header_retained r y k
    let seen := (L.node.ac.blocks.map Prod.fst).toFinset
    have hfinite : Φ.tree.Finite :=
      (Finset.finite_toSet seen).subset (fun C hC => List.mem_toFinset.mpr (held C hC))
    have unique := (Family.retained_headers r y k).2
    have hroot : Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) Φ.tree :=
      fun C hC D hD he => unique C (held C hC) D (held D hD) he
    exact lift (extends_refinedTip_of_record_and_anchor hfinite hroot floorPresent hFx hRec hAnchor)

open Family in
/-- At an honest cut the whole frame embeds in the honest block universe. -/
theorem ProtectedPrefixAt.runExtends_read_of_honest (hv : (epbsSystem ep V).Valid r)
    {y : V} {k : Nat} {x : Node} (hon : HonestCut r y k) (p : ProtectedPrefixAt r y k x) :
    RunExtends r x (confirmedReadAtCut r y k) := by
  let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
  have hF : Φ.F ∈ Φ.tree :=
    ⟨(blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2, .refl⟩
  have sub : Φ.tree ⊆ HonestBlocks r := fun _ h => store_subset_honestBlocks hv hon.1 hon.2 h.1
  exact p.runExtends_read hF (fun h => ⟨Φ.F, sub hF, extends_mono sub h⟩)

/-- When the floor has not covered the prefix, a stored unexpired lock over
that prefix gives anchor protection, provided the prefix is in the domain.
The native lock chain makes the live targets comparable. -/
theorem protectedPrefixAt_of_lock {y : V} {k : Nat} {x : Node} {l : Lock}
    (h : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      let sp := Family.params L
      Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
      AC.domain sp L.node.ac Φ Φ.tree x ∧ l ∈ L.node.ac.locks ∧ sp.slot L.time ≤ l.expiry ∧
      Extends Φ x l.target ∧ (∃ B ∈ Φ.tree, B.root = l.target.root)) :
    ProtectedPrefixAt r y k x := by
  classical
  let L := Reads.atCut r y k
  let Φ := Goldilocks.Node.frame L.node
  obtain ⟨hF, hrec, hdom, hmem, hexp, hxl, hr⟩ := h
  have held := Family.frame_header_retained r y k
  let seen := (L.node.ac.blocks.map Prod.fst).toFinset
  have hfinite : Φ.tree.Finite :=
    (Finset.finite_toSet seen).subset (fun C hC => List.mem_toFinset.mpr (held C hC))
  have unique := (Family.retained_headers r y k).2
  have hroot : Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) Φ.tree :=
    fun C hC D hD he => unique C (held C hC) D (held D hD) he
  have chain : AC.LockChain Φ L.node.ac := by
    let sp := Family.params L
    have hc := (AC.locksComparable_iff (sp := sp)).mp
      ((AC.lockChain_iff (sp := sp)).mp (Family.frame_wellFormed_atCut r y k).2.2.2.2)
    apply (AC.lockChain_iff (sp := sp)).mpr
    apply (AC.locksComparable_iff (sp := sp)).mpr
    intro l₁ h₁ l₂ h₂ r₁ r₂
    have erased {z : Node} : (∃ B ∈ Φ.tree, B.root = z.root) →
        ∃ B ∈ (eraseFrame Φ).tree, B.root = z.root := by
      rintro ⟨B, hB, hBr⟩
      exact ⟨eraseBlock B, ⟨B, hB, rfl⟩, hBr⟩
    exact (hc l₁ h₁ l₂ h₂ (erased r₁) (erased r₂)).imp
      (extends_of_erase fun _ h => h) (extends_of_erase fun _ h => h)
  obtain ⟨a, ha, _, _, _, hxa⟩ := AC.exists_live hfinite hroot hmem hexp hr hdom hxl
  exact Or.inr ⟨hF, hrec, hxa.trans (AC.live_le_anchor hfinite hroot
    (AC.live_comparable_of_chain hroot chain) ha)⟩

/-- Turn unanimity of the actual honest casts into one opening ballot per honest seat. -/
theorem openingCasts_of_unanimous (hv : (epbsSystem ep V).Valid r)
    {g z : Time} {B : Beacon (Fintype.card V)}
    (healthy : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hzH : z ≤ r.2.horizon) (hs : 1 ≤ B.slot) (hg : g ≤ slotStart r (B.slot - 1))
    (hz : slotStart r B.slot + 3 * r.1.ΔAC ≤ z)
    (unanimous : ∀ x j e ℓ em a, r.2.point.HonestAt x (evtTime r j) →
      e ∈ eventLog r x j → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head a →
      a.slot = B.slot → evtTime r j ≤ z → a.target = ⟨B.root, .pending⟩) :
    ∀ k ∈ r.2.sel (.c1 B.slot), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ j, EmittedAt r ⟨k, B.slot, ⟨B.root, .pending⟩⟩ j := by
  intro k hk hh
  obtain ⟨a, j, he, hkey, hslot⟩ := honest_seat_casts hv hzH healthy.2.1.2 B.slot hs hg hz k hk hh
  have htime := (emittedAt_time hv he).2
  rw [hslot] at htime
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  change 4 * r.1.ΔAC * (B.slot : Time) + 3 * r.1.ΔAC ≤ z at hz
  obtain ⟨q, hq, hhead, hhon⟩ := emittedAt_iff.mp he
  obtain ⟨⟨e, he', ℓ, hcut, em, hem, hmsg⟩, -⟩ := Family.mem_talliesAt hv hq hhead
  obtain ⟨ev, hev, hqtime⟩ := cast_event r hv hq hhead
  have hclock : evtTime r j = q.time := by simpa [evtTime, Model.Run.cutTime, hev] using hqtime
  have htarget := unanimous _ _ _ _ _ _ (hclock.symm ▸ hhon) he' hcut hem hmsg hslot
    (show r.2.cutTime (j + 1) ≤ z by linarith only [htime, hz, hΔ])
  have ha : a = ⟨k, B.slot, ⟨B.root, .pending⟩⟩ := by cases a; simp_all
  exact ⟨j, ha ▸ he⟩

/-- Pool credentials and strictly early PENDING entries give the regular input its
threshold without assuming a tally or abstract supporter uniqueness. -/
theorem regularInput_supporters (hv : (epbsSystem ep V).Valid r) {s : Nat} {y : V} {j : Nat}
    {A : State (Fintype.card V)} {Φ : Frame (Fintype.card V)} {B : Beacon (Fintype.card V)}
    (hB : B ∈ Φ.tree) (hs : B.slot = s) (fault : HeadFaultBound ep r s 2 r.2.horizon)
    (backed : ∀ a u, (a, u) ∈ A.heads → ∃ o ∈ r.2.Observed,
      o.msg = .data (.ac (.head a)) ∧ Wire.authentic o (.head a))
    (early : let sp := Family.params (Reads.atCut r y j)
      let cut := sp.ts s + 2 * sp.Δ
      (∃ u < cut, (B, u) ∈ A.blocks) ∧
      ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
        ∃ u < cut, (⟨k, s, ⟨B.root, .pending⟩⟩, u) ∈ A.heads) :
    let sp := Family.params (Reads.atCut r y j)
    ∃ seats H : Finset (Fin (Fintype.card V)), H ⊆ seats ∧ seats.card = sp.committeeSize ∧
      2 * (seats \ H).card < seats.card ∧ (A.headView Φ s ⊤).participants ⊆ seats ∧
      ∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
        a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support ∧
        a.target = ⟨B.root, .pending⟩ ∧ ∀ b ∈ (A.headView Φ s ⊤).held, b.signer = k → b = a := by
  classical
  let sp := Family.params (Reads.atCut r y j)
  let seats := r.2.sel (.c1 s)
  let H := seats.filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  have hf : (seats \ H).map r.2.key.toEmbedding = seats.map r.2.key.toEmbedding ∩
      r.2.point.faultyAt r.2.horizon := by
    ext v
    obtain ⟨k, rfl⟩ := r.2.key.surjective v
    have hH : k ∈ H ↔ k ∈ seats ∧ r.2.point.HonestAt (r.2.key k) r.2.horizon :=
      Finset.mem_filter
    by_cases hk : k ∈ seats <;> simp [hH, EnvPoint.HonestAt, hk]
  have hcount := hv.selValid (.c1 s)
  change seats.card = min ep.headSeats (Fintype.card V) at hcount
  have hrelease (a : HeadVote (Fintype.card V)) (u : Time) (ha : (a, u) ∈ A.heads)
      (hon : r.2.point.HonestAt (r.2.key a.signer) r.2.horizon) :
      ∃ i t o, r.2.SendsAt (r.2.key a.signer) i t ∧ o ∈ r.2.releasesAt i ∧
        o.msg = .data (.ac (.head a)) := by
    obtain ⟨o, ⟨w, i, hi, _, hview⟩, hm, hauth⟩ := backed a u ha
    have ht := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon i hi
    have hsign : r.2.signerOf o = some (r.2.key a.signer) := by
      have h : o.auth = .signed a.signer (.c1 a.slot) := hauth
      simp [Model.Run.signerOf, Model.Obj.signer?, h]
    obtain ⟨l, _, t, hsend, ho⟩ := r.2.signed_seen_released hv hi
      (r.2.viewIdx_closure hview) (fun h => hon (r.2.point.faultyAt_mono ht h)) hsign
    exact ⟨l, t, o, hsend, ho, hm⟩
  refine ⟨seats, H, Finset.filter_subset _ _, hcount.trans (min_comm _ _), ?_, ?_, ?_⟩
  · change 2 * (seats.map r.2.key.toEmbedding ∩ r.2.point.faultyAt r.2.horizon).card <
      (seats.map r.2.key.toEmbedding).card at fault
    rw [← hf, Finset.card_map, Finset.card_map] at fault
    exact fault
  · apply participants_subset_seats hv
    intro a ha
    obtain ⟨u, hu, has⟩ := AC.mem_headView_held (sp := sp) ha
    exact ⟨has, backed a u hu⟩
  · intro k hk
    obtain ⟨hks, hon⟩ := Finset.mem_filter.mp hk
    obtain ⟨⟨v, hvc, hblock⟩, vote⟩ := early
    obtain ⟨u, huc, hu⟩ := vote k hks hon
    let a : HeadVote (Fintype.card V) := ⟨k, s, ⟨B.root, .pending⟩⟩
    refine ⟨a, ?_, rfl, ?_, rfl, ?_⟩
    · unfold State.headView Pool.read
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
      exact ⟨(a, u), ⟨hu, decide_eq_true ⟨rfl, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top u)⟩⟩, rfl⟩
    · exact honest_votes_in_early_view rfl ⟨u, huc, hu⟩
        ⟨B, hB, rfl, hs.le, fun _ => rfl⟩ ⟨B, v, hblock, rfl, hvc⟩ (by intro h; cases h)
    · intro b hb hbk
      obtain ⟨v, hpool, hbs⟩ := AC.mem_headView_held (sp := sp) hb
      obtain ⟨i, t, o, hi, ho, hm⟩ := hrelease b v hpool (hbk.symm ▸ hon)
      obtain ⟨i', t', o', hi', ho', hm'⟩ := hrelease a u hu hon
      rw [hbk] at hi
      exact Family.released_heads_unique r hv hi hi' ho ho' hm hm' hbs

open Family Classical in
/-- The actual regular tally counts a strict majority of all seats for the opening when every
horizon-honest seat casts for it and the reader's floor is still below the opening. -/
private theorem openingTally_supporters (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    {y : V} {i s : Nat} {q : Tally (Fintype.card V)} {B : Beacon (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .regular) (hs : q.slot = s)
    (hy : r.2.point.HonestAt y (r.2.cutTime (i + 1)))
    (hg : g ≤ 4 * r.1.ΔAC * s) (hz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z)
    (hFB : ∀ D ∈ HonestBlocks r, D.root = B.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y (i + 1)).node.fg.F D)
    (hshape : ∀ D ∈ HonestBlocks r, D.root = B.root → D.slot = s)
    (cast : ∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
      ∃ j, EmittedAt r ⟨k, s, ⟨B.root, .pending⟩⟩ j)
    (fault : SeatHonestMajority r s) :
    let seats := r.2.sel (.c1 s)
    ∃ H ⊆ seats, seats.card = (params (Reads.atCut r y i)).committeeSize ∧
      2 * (seats \ H).card < seats.card ∧ q.heads.participants ⊆ seats ∧
      ∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
        a.target = ⟨B.root, .pending⟩ ∧ ∀ b ∈ q.heads.held, b.signer = k → b = a := by
  intro seats
  let H := seats.filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  obtain ⟨hi, -, -, -, A, hreg, -, hpool, -, -⟩ := regular_event hv y hq hk
  have size := hv.selValid (.c1 s)
  change seats.card = min ep.headSeats (Fintype.card V) at size
  have hne : seats.Nonempty := Finset.card_pos.mp (by
    rw [size]; exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  have hf := (seatHonestMajority_iff.mp fault) hne
  have hdiff : seats \ H = seats.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    ext k
    simp only [H, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  refine ⟨H, Finset.filter_subset _ _, size.trans (min_comm _ _), ?_, ?_, ?_⟩
  · rw [hdiff]; exact hf
  · intro k hpart
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpart
    obtain ⟨u, hu, hbslot⟩ := (AC.regTally_iff.mp hreg).2.2.2.2.1 b hb
    change b.signer ∈ r.2.sel (.c1 s)
    have seated := Compat.seated_iff.mp (Compat.seated_atCut hv y (i + 1))
    exact hbslot.trans hs ▸ seated.2 _ (hpool _ hu)
  intro k hH
  obtain ⟨hseat, hhon⟩ := Finset.mem_filter.mp hH
  let a : HeadVote (Fintype.card V) := ⟨k, s, ⟨B.root, .pending⟩⟩
  obtain ⟨j, he⟩ := cast k hseat hhon
  obtain ⟨p, hp, hem, hph⟩ := emittedAt_iff.mp he
  have hcut : r.2.cutTime (i + 1) ≤ r.2.horizon := by
    change evtTime r i ≤ _
    rw [evtTime_of (List.getElem?_eq_getElem hi)]
    exact (hv.in_horizon _ (List.getElem_mem hi)).2
  have uniq : ∀ b ∈ q.heads.held, b.signer = k → b = a := by
    intro b hb hkey
    obtain ⟨u, hu, hbslot⟩ := (AC.regTally_iff.mp hreg).2.2.2.2.1 b hb
    obtain ⟨l, -, hel⟩ := pool_ballot_emitted hv (i := i + 1) hi (hpool _ hu) (by
      rw [hkey]
      exact fun hf => hhon (r.2.point.faultyAt_mono hcut hf))
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) b a l j hel he hkey (hbslot.trans hs)
  rcases regular_read_supports_honest_cast hv hnc hnet hp hem hph rfl hg hq hk hs hy hz hFB
    (fun D hD hr => ⟨(hshape D hD hr).le, fun _ => rfl⟩) with
      ⟨hheld, hsup⟩ | ⟨b, hb, c, hc, hne, -, -, hbk, hck, -, -⟩
  · exact ⟨a, hheld, rfl, hsup, rfl, uniq⟩
  · exact (hne ((uniq b hb hbk).trans (uniq c hc hck).symm)).elim

private theorem regular_confirms_of_majority {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {s : Nat} {t : Time} {b : Node} (finite : Φ.tree.Finite)
    (root : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (candidate : Confirmation.Candidate Φ s b) (hgen : b.root ≠ sp.genesisRoot)
    (anchor : Extends Φ b (AC.anchor sp A Φ t) ∨ Extends Φ (AC.anchor sp A Φ t) b)
    {seats H : Finset (Fin sp.n)} (sub : H ⊆ seats) (size : seats.card = sp.committeeSize)
    (majority : 2 * (seats \ H).card < seats.card)
    (part : (A.headView Φ s ⊤).participants ⊆ seats)
    (support : ∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
      a ∈ (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support ∧
      a.target = b ∧ ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a) :
    Extends Φ b (AC.regular sp A Φ t s).latestConfirmed ∧
      (⟨b, s, true, AC.fastExpiry sp A Φ t s⟩ : Lock) ∈ (AC.regular sp A Φ t s).locks := by
  classical
  let D : Declaration sp.n Node := {A.headView Φ s ⊤ with
    support := (A.headView Φ s (Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ))).support}
  have hcard := Finset.card_sdiff_add_card_inter seats H
  rw [Finset.inter_eq_right.mpr sub] at hcard
  have hpart : H ⊆ D.participants := fun k hk => by
    obtain ⟨a, ha, rfl, -⟩ := support k hk
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hseats : D.participants.card ≤ seats.card := Finset.card_le_card part
  have hscore : H.card ≤ D.score (Extends Φ b) :=
    (AC.score_bounds (D := D) seats H part support).1 (.refl : Extends Φ b b)
  have roots : ∀ {p : Node → Prop}, (∀ x, p x → Confirmation.Candidate Φ s x) →
      ∀ x, p x → ∃ B ∈ Φ.tree, B.root = x.root := by
    intro p hp x hx
    obtain ⟨B, hB, -, hr, -⟩ := hp x hx
    exact ⟨B, hB, hr⟩
  let p := fun x => Confirmation.Candidate Φ s x ∧ D.participants.card < 2 * D.score (Extends Φ x)
  have hp : p b := ⟨candidate, by omega⟩
  have hc : Confirmation.getConfirmation Φ s D = some b := by
    apply Confirmation.deepest_eq_of_top finite root hp _ (roots fun _ h => h.1)
    intro x hx
    by_contra hn
    have hscore' : D.score (Extends Φ x) ≤ (D.participants \ H).card :=
      (AC.score_bounds D.participants H (Finset.Subset.refl _) support).2 hn
    have hcard' := Finset.card_sdiff_add_card_inter D.participants H
    rw [Finset.inter_eq_right.mpr hpart] at hcard'
    have h := hx.2
    omega
  have veto : ¬ AC.veto sp A Φ t b := fun h => anchor.elim h.1 h.2
  unfold AC.regular
  dsimp only
  rw [hc]
  dsimp only
  simp only [veto, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · unfold AC.record
    split
    · assumption
    · exact .refl
  · apply List.mem_append_left
    apply List.mem_append_left
    rw [Confirmation.deepest_eq_of_top finite root ⟨⟨candidate, hgen, .refl, veto⟩, by
      rw [← size]; change seats.card ≤ 2 * D.score (Extends Φ b); omega⟩
      (fun x hx => hx.1.2.2.1) (roots fun _ hx => hx.1.1)]
    exact List.mem_singleton_self _

private theorem batch_root_of_support {n s : Nat} {A : State n} {Φ : Frame n}
    {a : HeadVote n} {cut : Goldilocks.AC.ETime} (ha : a ∈ (A.headView Φ s cut).support) :
    ∃ B ∈ Φ.tree, B.root = a.target.root := by
  classical
  unfold State.headView Pool.read at ha
  have ht := (Finset.mem_filter.mp ha).2
  unfold State.headStamp at ht
  split at ht
  · rename_i h
    obtain ⟨B, hB, hr, _, _⟩ := h
    exact ⟨B, hB, hr⟩
  · exact (not_top_lt ht).elim

/-- Initialize protection from the regular batch of an opening. The votes and
old locks are checked in the logged frame; the fresh lock is made live in the
read frame. An already advanced floor requires neither local witness. -/
theorem protectedPrefixAt_batch {g : Time} {y : V} {i : Nat} {B : Beacon (Fintype.card V)}
    (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    (healthy : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot)
    (ready : ReadyRead ep r y (slotStart r B.slot + 6 * r.1.ΔAC))
    (input : let s := B.slot
      let x : Node := ⟨B.root, .pending⟩
      let t := slotStart r s + 6 * r.1.ΔAC
      let k := ((epbsSystem ep V).trace r).endCut t
      let L := Reads.atCut r y k
      let Ψ := Goldilocks.Node.frame L.node
      RunExtends r x ⟨Ψ.F.root, .pending⟩ ∨
      (∀ j e ℓ, r.2.events[j]? = some (.tick y t) →
        e.acPre = {(Reads.atCut r y j).node.ac with
          input := Blocks.encodeTxs (Model.mempool r.2.inbox y t)} →
        ℓ.frame = Goldilocks.Node.frame (Reads.atCut r y j).node →
        evtTime r j = t → (eventLog r y j)[0]? = some e →
        e.cut = .ac ℓ → ℓ.call = .tick →
        let sp := Family.params (Reads.atCut r y j)
        let A := eraseState e.acPre
        let Φ := eraseFrame ℓ.frame
        (Extends Φ x (AC.anchor sp A Φ t) ∨ Extends Φ (AC.anchor sp A Φ t) x) ∧
        (B ∈ Ψ.tree ∧ ∀ C ∈ L.node.fg.tree, Ψ.Anc Ψ.F C → Ψ.Anc C B →
          C ∈ Ψ.viableTree L.node.fg.tree)))
    {z : Time} (net : NetService r g z) (deadline : slotStart r B.slot + 6 * r.1.ΔAC ≤ z)
    (hzH : z ≤ r.2.horizon) (proposed : Proposed ep r i B) (opening : B ∈ HonestBlocks r)
    (unanimous : ∀ x j e ℓ em a, r.2.point.HonestAt x (evtTime r j) →
      e ∈ eventLog r x j → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head a →
      a.slot = B.slot → evtTime r j ≤ z → a.target = ⟨B.root, .pending⟩) :
    ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut
      (slotStart r B.slot + 6 * r.1.ΔAC)) ⟨B.root, .pending⟩ := by
  let s := B.slot
  let t := slotStart r s + 6 * r.1.ΔAC
  let k := ((epbsSystem ep V).trace r).endCut t
  let L := Reads.atCut r y k
  rcases input with floor | evidence
  · exact Or.inl floor
  obtain ⟨j, e, ℓ, hj, he, _, hc, htick, hev, hpre, hframe, ht, fields⟩ :=
    batch_regularCall_at_endCut hv ready
  let sp := Family.params (Reads.atCut r y j)
  have hjk : j < k := event_lt_endCut (List.getElem?_eq_some_iff.mp hev).1 hj.le
  have hk : k ≤ r.2.events.length := Nat.findGreatest_le _
  have hon := (ready.readyCut_endCut hv).2.2.1
  let Δ := r.1.ΔAC
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hg' : max g 0 ≤ slotStart r s := by linarith only [hg, hΔ]
  have joined := batch_joined_of_healthy hv healthy hg' ready hev
  obtain ⟨anchor, hB, lineViable⟩ := evidence j e ℓ hev hpre hframe hj he hc htick
  let Ψ := Goldilocks.Node.frame L.node
  have viable : B ∈ Ψ.viableTree Ψ.tree := by
    obtain ⟨_, hFB, W, _, hW, hBW⟩ :=
      lineViable B hB.1 (Goldilocks.Anc.restrict .refl hB.2) .refl
    exact ⟨hB, hFB, W, ⟨hW.1, hW.2.1⟩, hW, hBW⟩
  have endFloor := viable.2.1.mono fun _ h => store_subset_honestBlocks hv hk hon h.1
  have hFB := ((Family.F_anc_le hv y (show j + 1 ≤ k by omega)).mono
    (store_subset_honestBlocks hv hk hon)).trans endFloor
  have hgz : g ≤ slotStart r s := (le_max_left g 0).trans hg'
  have hfz : slotStart r s + 3 * Δ ≤ z := by linarith only [deadline, hΔ]
  have hs : 1 ≤ s := by
    by_contra! h
    have hzero : s = 0 := by omega
    change max g 0 + 4 * Δ ≤ slotStart r s at hg
    rw [hzero] at hg
    simp only [slotStart, Nat.cast_zero, mul_zero] at hg
    linarith only [hg, hΔ, le_max_right g (0 : Time)]
  have hprev : g ≤ slotStart r (s - 1) := by
    have hslot : ((s - 1 : Nat) : Time) = (s : Time) - 1 := by
      rw [Int.ofNat_sub hs, Int.ofNat_one]
    change g ≤ 4 * Δ * ((s - 1 : Nat) : Time)
    rw [hslot, mul_sub, mul_one]
    change max g 0 + 4 * Δ ≤ 4 * Δ * (s : Time) at hg
    linarith only [hg, le_max_left g (0 : Time)]
  have cast := openingCasts_of_unanimous hv healthy hzH hs hprev hfz unanimous
  have hkH : r.2.cutTime (j + 1) = t := hj
  have hobs : slotStart r s + Δ ≤ r.2.horizon := by linarith only [ready.2.1, hΔ]
  have hseat := seatHonestMajority_of_healthy healthy (s := s)
    (hg'.trans (le_add_of_nonneg_right hΔ.le)) hobs
  obtain ⟨hslot, hphase⟩ := batch_regularPhase (r := r) y j s
  have tally := regularTally_mem_talliesAt hv hev joined hslot hphase
  have sameOpening D (hD : D ∈ HonestBlocks r) (hr : D.root = B.root) : D = B :=
    (heldBlocks_coherent hv hnc).1
      (honestBlocks_subset_held hD) (honestBlocks_subset_held opening) hr
  obtain ⟨H, subset, size, faults, participants, supporters⟩ := openingTally_supporters
    (s := s) hv hnc net tally rfl rfl (hkH ▸ ready.2.2.1) hgz hfz
      (fun D hD hr => (sameOpening D hD hr).symm ▸ hFB)
      (fun D hD hr => congrArg (fun C => C.slot) (sameOpening D hD hr))
      cast hseat
  have hH : H.Nonempty := Finset.card_pos.mp (by
    have hcard := Finset.card_sdiff_of_subset subset
    omega)
  obtain ⟨m, hm⟩ := hH
  obtain ⟨a, _, _, hsup, har, _⟩ := supporters m hm
  obtain ⟨D, ⟨C, hC, rfl⟩, hr⟩ := batch_root_of_support hsup
  rw [har] at hr
  have hCeq := (heldBlocks_coherent hv hnc).1
    (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨y, j, hC.1⟩)
    (honestBlocks_subset_held opening) hr
  subst C
  let Φ := eraseFrame (Goldilocks.Node.frame (Reads.atCut r y j).node)
  have candidate : Confirmation.Candidate Φ s ⟨B.root, .pending⟩ :=
    ⟨eraseBlock B, ⟨B, hC, rfl⟩, anc_erase (Goldilocks.Anc.restrict .refl hC.2), rfl, Or.inl rfl⟩
  have hgen : B.root ≠ sp.genesisRoot := by
    obtain ⟨o, _, item, _, _, hp⟩ := proposed.2
    rw [hp]
    change Wire.taggedRoot ep.genesisRoot (r.2.hash item) ≠ ep.genesisRoot
    unfold Wire.taggedRoot
    split <;> omega
  have held : ∃ C ∈ Ψ.tree, C.root = B.root := ⟨B, viable.1, rfl⟩
  have above : Extends Ψ ⟨Ψ.F.root, .pending⟩ ⟨B.root, .pending⟩ := by
    have hb := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).2.1
    apply anchored_of_bound _ _ held
    · intro C hC
      exact Goldilocks.Anc.restrict .refl hC.2
    · exact boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hb C hC.1 P hP.1
  have joinedPre : AC.joined sp (eraseState e.acPre) t := by
    rw [hpre]
    exact joined
  obtain ⟨locks, record⟩ := fields joinedPre
  obtain ⟨finite, root, _, _, _⟩ := Family.frame_wellFormed_atCut r y j
  rw [hpre, hframe] at anchor locks record
  obtain ⟨written, lock⟩ :=
    regular_confirms_of_majority finite root candidate hgen anchor subset size faults
      participants supporters
  have hr := batchFrame_transport hv hnc hjk.le hk written held
  have hslot := (batch_regularPhase (r := r) y k s).1
  have hexp := AC.slot_le_fastExpiry (sp := sp) (A := eraseState e.acPre)
    (Φ := eraseFrame (Goldilocks.Node.frame (Reads.atCut r y j).node)) (t := t) (s := s) (by
      rw [(batch_regularPhase (r := r) y j s).1]; omega)
  rw [hpre] at hexp
  refine protectedPrefixAt_of_lock ⟨above, record.symm ▸ hr, ⟨B, viable, rfl, Or.inl rfl⟩,
    locks.symm ▸ lock, ?_, .refl, held⟩
  change (Family.params L).slot L.time ≤ _
  rw [ht, hslot]
  exact (batch_regularPhase (r := r) y j s).1 ▸ hexp

/-- Compatibility consumes comparability of actual sources, not comparability
with the opening. The floor is itself a source when there is no usable record. -/
theorem confirmedReads_compatible_of_sources {Q : Node → Prop} {y w : V} {j k : Nat}
    (rootUnique : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    (covers : ∀ v i, (v, i) ∈ [(y, j), (w, k)] →
      let L := Reads.atCut r v i
      let Φ := Goldilocks.Node.frame L.node
      let F : Node := ⟨Φ.F.root, .pending⟩
      Q F ∧ (∀ {x : Node}, Extends Φ x L.node.ac.latestConfirmed →
        ∃ a, Q a ∧ RunExtends r x a))
    (common : ∀ {a b : Node}, Q a → Q b → ∃ d, RunExtends r a d ∧ RunExtends r b d)
    : CompatibleNodes r (confirmedReadAtCut r y j)
        (confirmedReadAtCut r w k) := by
  have trans {a b c : Node} (hab : RunExtends r a b) (hbc : RunExtends r b c) :
      RunExtends r a c := by
    obtain ⟨B, hB, he⟩ := hab
    obtain ⟨_, _, he'⟩ := hbc
    exact ⟨B, hB, he.trans he'⟩
  have cover (v : V) (i : Nat) (hi : (v, i) ∈ [(y, j), (w, k)]) :
      ∃ a, Q a ∧ RunExtends r (confirmedReadAtCut r v i) a := by
    obtain ⟨hF, hRecord⟩ := covers v i hi
    rcases (confirmedReadAtCut_record_or_floor r v i).2 with h | h
    · obtain ⟨_, ⟨B, hB, _⟩, _⟩ := common hF hF
      exact ⟨_, hF, ⟨B, hB, h ▸ Relation.ReflTransGen.refl⟩⟩
    · exact hRecord h
  obtain ⟨a, ha, hya⟩ := cover y j List.mem_cons_self
  obtain ⟨b, hb, hwb⟩ := cover w k (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨d, had, hbd⟩ := common ha hb
  obtain ⟨B, hB, hy⟩ := trans hya had
  obtain ⟨_, _, hw⟩ := trans hwb hbd
  rcases extends_total (Φ := ⟨HonestBlocks r, B, ∅⟩) rootUnique hy hw with h | h
  · exact Or.inl ⟨B, hB, h⟩
  · exact Or.inr ⟨B, hB, h⟩

/-- Carry a fixed refined prefix through an interval. An advanced floor covers it
without needing the old record locally. Otherwise the record must survive
reframing or the last write, and the live anchor must still cover the prefix. -/
theorem ProtectedPrefixAt.interval {y : V} {i j : Nat} {x : Node} (hij : i ≤ j)
    (initial : ProtectedPrefixAt r y i x)
    (advance : ∀ k, i ≤ k → k < j →
      let L := Reads.atCut r y k
      let U := Reads.atCut r y (k + 1)
      let Φ := Goldilocks.Node.frame L.node
      let Ψ := Goldilocks.Node.frame U.node
      let F : Node := ⟨Φ.F.root, .pending⟩
      let G : Node := ⟨Ψ.F.root, .pending⟩
      RunExtends r F G ∧ (RunExtends r x G ∨
        (Extends Ψ G x ∧ Extends Ψ x (AC.anchor (Family.params U) U.node.ac Ψ U.time) ∧
          (Extends Φ x L.node.ac.latestConfirmed → Extends Ψ x U.node.ac.latestConfirmed)))) :
    ProtectedPrefixAt r y j x := by
  have trans {a b c : Node} (hab : RunExtends r a b) (hbc : RunExtends r b c) :
      RunExtends r a c := by
    obtain ⟨B, hB, he⟩ := hab
    obtain ⟨_, _, he'⟩ := hbc
    exact ⟨B, hB, he.trans he'⟩
  suffices keep : ∀ k, i ≤ k → k ≤ j → ProtectedPrefixAt r y k x from keep j hij le_rfl
  intro k hik
  induction k, hik using Nat.le_induction with
  | base => exact fun _ => initial
  | succ k hik ih =>
    intro hkj
    obtain ⟨hFG, hG | ⟨hG, hA, hR⟩⟩ := advance k hik hkj
    · exact Or.inl hG
    · rcases ih (Nat.le_of_succ_le hkj) with hF | ⟨_, hRec, _⟩
      · exact Or.inl (trans hF hFG)
      · exact Or.inr ⟨hG, hR hRec, hA⟩

/-- Transport a prefix through local record writes. If the record is unchanged, replay the
old refined path in the new frame as long as that frame still holds the prefix. -/
theorem ProtectedPrefixAt.interval_of_lastWrite (hv : (epbsSystem ep V).Valid r)
    {y : V} {i j : Nat} {x : Node} (hij : i ≤ j) (hj : j ≤ r.2.events.length)
    (honest : r.2.point.HonestAt y (r.2.cutTime j))
    (initial : ProtectedPrefixAt r y i x)
    (advance : ∀ k, i ≤ k → k < j →
      let L := Reads.atCut r y k
      let U := Reads.atCut r y (k + 1)
      let Ψ := Goldilocks.Node.frame U.node
      let G : Node := ⟨Ψ.F.root, .pending⟩
      RunExtends r x G ∨
        (Extends Ψ x (AC.anchor (Family.params U) U.node.ac Ψ U.time) ∧
          (∀ (p : Nat) (e : LogEntry (Family.params L))
            (ℓ : Goldilocks.ACLabel (epbsAC (Family.params L))),
            (eventLog r y k)[p]? = some e → e.cut = .ac ℓ →
            Compat.RecordWrite e ℓ (evtTime r k) U.node.ac.latestConfirmed →
            Extends Ψ x U.node.ac.latestConfirmed))) : ProtectedPrefixAt r y j x := by
  refine ProtectedPrefixAt.interval hij initial ?_
  intro k hik hkj
  have hs : k + 1 ≤ j := hkj
  have hlen := hs.trans hj
  have htime := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono _ _ hs hj
  have hon : HonestCut r y (k + 1) := ⟨hlen, fun hf => honest (r.2.point.faultyAt_mono htime hf)⟩
  have hf := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y (k + 1))).2.2.2
  have hb := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (k + 1))).2.1
  have floor := runExtends_of_floor_advance hv hon hb hf (Family.F_anc_succ hv y k)
  rcases advance k hik hkj with h | ⟨hanchor, write⟩
  · exact ⟨floor, Or.inl h⟩
  let U := Reads.atCut r y (k + 1)
  let Ψ := Goldilocks.Node.frame U.node
  have hx : ∃ X ∈ Ψ.tree, X.root = x.root := by
    by_cases h : x = AC.anchor (Family.params U) U.node.ac Ψ U.time
    · rw [h]
      rcases AC.anchor_cases (sp := Family.params U) (A := U.node.ac) (Φ := Ψ) (t := U.time) with
        ha | ⟨l, hl, ha⟩
      · exact ⟨Ψ.F, ⟨hf, .refl⟩, (congrArg Node.root ha).symm⟩
      · rw [← ha]
        exact AC.live_root hl
    · rcases hanchor.cases_head with eq | ⟨X, ⟨B, hB, hBr, _⟩, _⟩
      · exact (h eq).elim
      · exact ⟨B, hB, hBr⟩
  have hbelow : let Ψ := Goldilocks.Node.frame (Reads.atCut r y (k + 1)).node
      Extends Ψ ⟨Ψ.F.root, .pending⟩ x := by
    intro Ψ
    apply anchored_of_bound _ _ hx
    · intro C hC
      exact Goldilocks.Anc.restrict .refl hC.2
    · exact boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hb C hC.1 P hP.1
  refine ⟨floor, Or.inr ⟨hbelow, hanchor, fun h => ?_⟩⟩
  rcases Compat.lastWrite_atCut r hv y k with same | ⟨p, e, he, ℓ, hcut, hw⟩
  · rw [same]
    refine (extends_transport ?_ ?_ hx h).1
    · intro B hB C hC hr
      have hBt := store_tree_mono_le (Nat.le_succ k) (hkj.trans_le hj) hB.1
      change (Reads.atCut r y (k + 1)).node.fg.blocks B.root = some B at hBt
      have hCt := hC.1
      change (Reads.atCut r y (k + 1)).node.fg.blocks C.root = some C at hCt
      exact Option.some.inj (hBt.symm.trans (hr.symm ▸ hCt))
    · intro B hB C hC hp
      have hc := store_tree_mono_le (Nat.le_succ k) (hkj.trans_le hj) hC.1
      exact ⟨hc, hB.2.tail ⟨hB.1, hc, hp⟩⟩
  · exact write p e ℓ he hcut hw

/-- Full participation makes an honest later reader ready at an earlier represented
deadline, provided the earlier catch-up window is itself after GST. -/
theorem readyRead_earlier_of_healthy {g d t : Time} {y : V}
    (healthy : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hd : 0 ≤ d) (hdt : d ≤ t) (ready : ReadyRead ep r y t)
    (catchStart : max g 0 ≤ max 0 (d - (epbsSystem ep V).cDur (epbsContract ep) r - 1)) :
    ReadyRead ep r y d := by
  refine ⟨hd, hdt.trans ready.2.1, ?_, ?_⟩
  · exact fun hf => ready.2.2.1 (r.2.point.faultyAt_mono hdt hf)
  · intro u hu hud
    exact healthy.2.1.2 y u (catchStart.trans hu) (hud.trans (hdt.trans ready.2.1))
      (fun hf => ready.2.2.1 (r.2.point.faultyAt_mono (hud.trans hdt) hf))

/-- A drained slot leaves enough time after the reset snapshot for the full
catch-up window at its regular confirmation deadline. -/
theorem batch_catchStart_of_drain {g a : Time} {s : Nat} (ha : resetCut r g ≤ a)
    (hs : drainTime ep r a ≤ s) :
    max g 0 ≤ max 0 (slotStart r s + 6 * r.1.ΔAC -
      (epbsSystem ep V).cDur (epbsContract ep) r - 1) := by
  let Δ := r.1.ΔAC
  let L : Time := 4 * Δ
  let G := max g 0
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hL : 0 < L := Int.mul_pos (by decide) hΔ
  have hG : 0 ≤ G := le_max_right g 0
  have hq : 0 ≤ G / L := Int.ediv_nonneg hG hL.le
  have hsnap : L * (G / L + 3) ≤ a := by
    change L * (((G / L).toNat + 3 : Nat) : Time) ≤ a at ha
    push_cast at ha
    rwa [Int.toNat_of_nonneg hq] at ha
  have hdiv : G / L + 3 ≤ a / L := by
    apply (Int.le_ediv_iff_mul_le hL).2
    rwa [mul_comm]
  have hcast : G / L + 3 + 9 ≤ (s : Time) := by
    have hk : (2 : Time) ≤ (ep.k : Time) := by exact_mod_cast ep.two_le_k
    change (a / L).toNat + 2 * ep.k + 5 ≤ s at hs
    have hs' : ((a / L).toNat : Time) + 2 * (ep.k : Time) + 5 ≤ (s : Time) := by
      exact_mod_cast hs
    have hnon : 0 ≤ a / L := le_trans (by linarith only [hq]) hdiv
    rw [Int.toNat_of_nonneg hnon] at hs'
    linarith only [hk, hdiv, hs']
  have hm := mul_le_mul_of_nonneg_left hcast hL.le
  have hmod := Int.emod_lt_of_pos G hL
  have hrem := Int.emod_add_mul_ediv G L
  apply le_max_of_le_right
  change G ≤ L * (s : Time) + 6 * Δ - 19 * Δ - 1
  rw [mul_add, mul_add] at hm
  change G % L < 4 * Δ at hmod
  change G % L + L * (G / L) = G at hrem
  change L * (G / L) + (4 * Δ) * 3 + (4 * Δ) * 9 ≤ L * (s : Time) at hm
  have hΔ1 : (1 : Time) ≤ Δ := hΔ
  linarith only [hm, hmod, hrem, hΔ1]

/-- A reset signature above the snapshot's maximum signed height is later than the snapshot. -/
private theorem IsReset.after_snapshot {g a : Time} (h : IsReset r g a) : resetCut r g < a := by
  obtain ⟨y, i, att, hy, signed, height, time⟩ := h.1
  by_contra! hle
  have ht := time ▸ hle
  rw [max_eq_left ht] at hy
  have hh := signed_height_le_at_resetCut hy signed ht
  omega

/-- Put the later query's reader at the opening's actual regular deadline. -/
theorem readyRead_batch_of_drained {g a z t : Time} {s : Nat} {y : V}
    (drained : DrainedAt ep r g a s z)
    (hdt : slotStart r s + 6 * r.1.ΔAC ≤ t) (ready : ReadyRead ep r y t) :
    ReadyRead ep r y (slotStart r s + 6 * r.1.ΔAC) := by
  have hslot : 0 ≤ slotStart r s :=
    mul_nonneg (mul_nonneg (by decide) r.1.ΔAC_pos.le) (Int.natCast_nonneg s)
  have hd := add_nonneg hslot (mul_nonneg (by decide) r.1.ΔAC_pos.le : (0 : Time) ≤ 6 * r.1.ΔAC)
  exact readyRead_earlier_of_healthy drained.2.2.1 hd hdt ready
    (batch_catchStart_of_drain drained.2.2.2.1.2.1.after_snapshot.le drained.2.2.2.2.1)

/-- End-of-time cuts preserve the order of query times, including equal deadlines. -/
theorem read_endCut_le {d t : Time} (h : d ≤ t) :
    ((epbsSystem ep V).trace r).endCut d ≤ ((epbsSystem ep V).trace r).endCut t := by
  unfold Trace.endCut
  exact Nat.findGreatest_mono_left (fun _ hs => hs.trans h) _

/-- Transport opening protection from the exact batch deadline to a later time
read. The step supplier must preserve the refined prefix, not merely its root. -/
theorem ProtectedPrefixAt.read_later {y : V} {d t : Time} {x : Node} (hdt : d ≤ t)
    (hv : (epbsSystem ep V).Valid r) (ready : ReadyRead ep r y t)
    (initial : ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut d) x)
    (keep : let tr := (epbsSystem ep V).trace r
      tr.endCut d ≤ tr.endCut t →
      ProtectedPrefixAt r y (tr.endCut d) x → ProtectedPrefixAt r y (tr.endCut t) x) :
    RunExtends r x (confirmedRead r y t) := by
  obtain ⟨_, hk, hon, _⟩ := ready.readyCut_endCut hv
  exact runExtends_read_of_honest hv ⟨hk, hon⟩ (keep (read_endCut_le hdt) initial)

/-- Proposal inclusion separates the actual regular deadline from persistence
after it. The opening supplier applies to the ready reader at that deadline,
not to a hypothetical batch in the later reader's frame. -/
theorem proposal_read_of_protection {g a z t : Time} {y : V} {i : Nat}
    {B : Beacon (Fintype.card V)} (hv : (epbsSystem ep V).Valid r) (proposed : Proposed ep r i B)
    (drained : DrainedAt ep r g a B.slot z)
    (ht : evtTime r i + 6 * r.1.ΔAC ≤ t) (ready : ReadyRead ep r y t)
    (atDeadline : let d := slotStart r B.slot + 6 * r.1.ΔAC
      ReadyRead ep r y d →
      ProtectedPrefixAt r y (((epbsSystem ep V).trace r).endCut d) ⟨B.root, .pending⟩)
    (keep : let tr := (epbsSystem ep V).trace r
      let d := slotStart r B.slot + 6 * r.1.ΔAC
      tr.endCut d ≤ tr.endCut t →
      ProtectedPrefixAt r y (tr.endCut d) ⟨B.root, .pending⟩ →
      ProtectedPrefixAt r y (tr.endCut t) ⟨B.root, .pending⟩) :
    RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y t) := by
  rw [proposed.evtTime_eq_slotStart] at ht
  exact ProtectedPrefixAt.read_later ht hv ready
    (atDeadline (readyRead_batch_of_drained drained ht ready)) keep

end Consensus.EpbsGoldilocks

end
