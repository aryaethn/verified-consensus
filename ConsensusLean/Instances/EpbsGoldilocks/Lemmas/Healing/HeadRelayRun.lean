module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Calls
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Blocked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame

public section

/-! # Run invariants behind the head relay

`HeadFrame` lifted to event cuts: event times and deadlines, pool, tally, envelope and store
provenance at each event, restarts, and the reader's tick before a read. Part of
`Lemmas/Healing/HeadRelay.lean`'s proof. -/

namespace Consensus.EpbsGoldilocks
namespace Family

open AC Model Wire

variable {ep : EpbsParams} {p : Public}

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

theorem evtTime_of {e : Nat} {ev : Event V (protoOf (epbsFamily ep) r.1).Object}
    (he : r.2.events[e]? = some ev) : evtTime r e = ev.time := by
  simp [evtTime, Model.Run.cutTime, he]

/-- Event times are ordered by index. -/
theorem evtTime_le_evtTime (hv : (epbsSystem ep V).Valid r) {e e' : Nat} (h : e ≤ e')
    (he' : e' < r.2.events.length) : evtTime r e ≤ evtTime r e' := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · have hk := List.pairwise_iff_getElem.mp hv.sorted e e' (by omega) he' h
    rw [evtTime_of (List.getElem?_eq_getElem (by omega)), evtTime_of (List.getElem?_eq_getElem he')]
    rcases hk with hk | hk
    · exact hk.le
    · exact hk.1.le
  · exact le_rfl

/-- Node `y`'s event `e` is one of its ticks or deliveries. -/
def Sends (r : (epbsSystem ep V).Run) (y : V) (e : Nat) : Prop :=
  ∃ t, r.2.events[e]? = some (.tick y t) ∨ ∃ o, r.2.events[e]? = some (.deliver y o t)

theorem sends_iff {r : (epbsSystem ep V).Run} {y : V} {e : Nat} :
    Sends r y e ↔
      ∃ t, r.2.events[e]? = some (.tick y t) ∨ ∃ o, r.2.events[e]? = some (.deliver y o t) :=
  Iff.rfl

/-- The pool invariant of node `y` at cut `i`: distinct ballots, stamps from `0` within their
slot windows, each stamp at most the time of a tick or delivery of `y` before the cut. -/
def PoolInv (r : (epbsSystem ep V).Run) (y : V) (i : Nat) : Prop :=
  HeadsNodup (Reads.atCut r y i).node.ac ∧ SlotOk (Reads.atCut r y i) ∧
    ∀ x ∈ (Reads.atCut r y i).node.ac.heads, ∃ e < i, Sends r y e ∧ x.2 ≤ evtTime r e

theorem poolInv_iff {r : (epbsSystem ep V).Run} {y : V} {i : Nat} :
    PoolInv r y i ↔ HeadsNodup (Reads.atCut r y i).node.ac ∧ SlotOk (Reads.atCut r y i) ∧
    ∀ x ∈ (Reads.atCut r y i).node.ac.heads, ∃ e < i, Sends r y e ∧ x.2 ≤ evtTime r e := Iff.rfl

/-- A tick or delivery of `y` is a logged fragment at its time. -/
theorem HeadFrame.event (y : V) {i : Nat} {t : Time} (ht : 0 ≤ t)
    (he : r.2.events[i]? = some (.tick y t) ∨ ∃ o, r.2.events[i]? = some (.deliver y o t)) :
    HeadFrame t (Reads.atCut r y i) (Reads.atCut r y (i + 1)) (eventLog r y i) := by
  unfold Reads.atCut eventLog
  rcases he with he | ⟨o, he⟩
  · rw [r.2.stateBefore_succ he]
    simp only [he, Model.Run.step, Function.update_self, ite_true]
    rw [← CallLog.tickLog_state]
    exact HeadFrame.tick r.2 ht y _
  · rw [r.2.stateBefore_succ he]
    simp only [he, Model.Run.step, Function.update_self, ite_true]
    rw [← CallLog.deliverLog_state]
    exact HeadFrame.deliver r.2 ht y _ o

/-- Another node's event, or none, leaves `y`'s state and logs nothing for `y`. -/
theorem atCut_succ_other (y : V) {i : Nat}
    (h : ∀ ev, r.2.events[i]? = some ev → ev.node ≠ y) :
    Reads.atCut r y (i + 1) = Reads.atCut r y i ∧ eventLog r y i = [] := by
  constructor
  · unfold Reads.atCut
    cases he : r.2.events[i]? with
    | none =>
      simp only [Model.Run.stateBefore, List.take_add_one, he, Option.toList_none,
        List.append_nil]
      rfl
    | some ev =>
      have hn := h ev he
      rw [r.2.stateBefore_succ he]
      cases ev <;> simp only [Event.node] at hn <;>
        simp only [Model.Run.step, Function.update_of_ne (Ne.symm hn)] <;> rfl
  · unfold eventLog
    cases he : r.2.events[i]? with
    | none => rfl
    | some ev =>
      have hn := h ev he
      cases ev <;> simp only [Event.node] at hn <;> simp [Ne.symm hn]

/-- A restart of `y` empties its pool and logs only the silent restart call. -/
theorem atCut_succ_restart (y : V) {i : Nat} {w : Time}
    (he : r.2.events[i]? = some (.restart y w)) :
    (Reads.atCut r y (i + 1)).node.ac.heads = [] ∧ RestartAt r y i ∧
      ∀ e ∈ eventLog r y i, Silent e := by
  have hi : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hlog : eventLog r y i = (CallLog.restartLog r.2 (r.2.stateBefore i y) y w).2 := by
    simp [eventLog, he]
  refine ⟨?_, ?_, ?_⟩
  · unfold Reads.atCut
    rw [r.2.stateBefore_succ he]
    simp only [Model.Run.step]
    rw [Function.update_self]
    rfl
  · refine ⟨⟨.restart, Goldilocks.Node.frame (r.2.stateBefore i y).st.node, []⟩, ⟨hi, ?_⟩, rfl⟩
    rw [hlog]
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  · rw [hlog]
    simp only [CallLog.restartLog, CallLog.entries, Goldilocks.Node.restart, List.map_cons,
      List.map_nil, List.mem_singleton]
    rintro e rfl
    exact silent_ac rfl (fun _ h => by cases h) rfl

/-- The node's clock and pool before event `i` are bounded by any time not before the cut. -/
theorem poolBound_atCut (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    (hi : i < r.2.events.length) (hP : PoolInv r y i) :
    PoolBound (evtTime r i) (Reads.atCut r y i) := by
  obtain ⟨-, h0, hle, -, -⟩ := key_time_queuedHeads r hv y hi.le
  refine poolBound_iff.mpr ⟨h0, hle.trans ?_, fun x hx => ?_⟩
  · cases i with
    | zero =>
      have h0' := (hv.in_horizon _ (List.getElem_mem hi)).1
      rw [← evtTime_of (List.getElem?_eq_getElem hi)] at h0'
      exact h0'
    | succ i => exact evtTime_le_evtTime hv (Nat.le_succ i) hi
  · obtain ⟨e, he, -, hx⟩ := hP.2.2 x hx
    exact hx.trans (evtTime_le_evtTime hv he.le hi)

/-- **The pool invariant at every cut.** -/
theorem poolInv (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) : PoolInv r y i := by
  induction i with
  | zero =>
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · refine headsNodup_iff.mpr ?_
      change ([] : List (HeadVote (Fintype.card V) × Time)).map Prod.fst |>.Nodup
      exact List.nodup_nil
    · exact slotOk_iff.mpr fun x hx => by cases hx
    · cases hx
  | succ i ih =>
    by_cases hs : Sends r y i
    · obtain ⟨t, he⟩ := hs
      have hi : i < r.2.events.length := by
        rcases he with he | ⟨o, he⟩ <;> exact (List.getElem?_eq_some_iff.mp he).1
      have ht : evtTime r i = t := by
        rcases he with he | ⟨o, he⟩ <;> exact evtTime_of he
      have ht0 : 0 ≤ t := ht ▸ (evtTime_of (List.getElem?_eq_getElem hi)).symm ▸
        (hv.in_horizon _ (List.getElem_mem hi)).1
      have hF := HeadFrame.event y ht0 he
      have hb := poolBound_atCut hv y hi ih
      rw [ht] at hb
      have hb' := hF.bound hb
      refine ⟨hF.nodup ih.1, hF.slot hb ih.2.1, fun x hx => ⟨i, Nat.lt_succ_self i,
        ⟨t, he⟩, ht ▸ (poolBound_iff.mp hb').2.2 x hx⟩⟩
    · cases hev : r.2.events[i]? with
      | none =>
        obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hev] at h)
        unfold PoolInv
        rw [h1]
        exact ⟨ih.1, ih.2.1, fun x hx => (ih.2.2 x hx).imp fun e h => ⟨by omega, h.2⟩⟩
      | some ev =>
        by_cases hn : ev.node = y
        · cases ev with
          | tick w t =>
            have hn' : w = y := hn
            rw [hn'] at hev
            exact absurd ⟨t, Or.inl hev⟩ hs
          | deliver w o t =>
            have hn' : w = y := hn
            rw [hn'] at hev
            exact absurd ⟨t, Or.inr ⟨o, hev⟩⟩ hs
          | restart w t =>
            have hn' : w = y := hn
            rw [hn'] at hev
            have h0 := (atCut_succ_restart (r := r) y hev).1
            unfold PoolInv
            refine ⟨?_, slotOk_iff.mpr fun x hx => ?_, fun x hx => ?_⟩
            · refine headsNodup_iff.mpr ?_; rw [h0]; exact List.nodup_nil
            · rw [h0] at hx; cases hx
            · rw [h0] at hx; cases hx
        · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i)
            (fun ev' h => by rw [hev] at h; cases h; exact hn)
          unfold PoolInv
          rw [h1]
          exact ⟨ih.1, ih.2.1, fun x hx => (ih.2.2 x hx).imp fun e h => ⟨by omega, h.2⟩⟩


/-- With no restart of `y` in `[j₀, k)`, `y`'s pool only grows from cut `j₀` to cut `k`. -/
theorem heads_persist (hv : (epbsSystem ep V).Valid r) (y : V) {j₀ k : Nat}
    (hjk : j₀ ≤ k) (hno : ∀ j, j₀ ≤ j → j < k → ∀ w, r.2.events[j]? ≠ some (.restart y w)) :
    ∀ x ∈ (Reads.atCut r y j₀).node.ac.heads, x ∈ (Reads.atCut r y k).node.ac.heads := by
  induction k, hjk using Nat.le_induction with
  | base => exact fun x hx => hx
  | succ j hj ih =>
    intro x hx
    have hx' := ih (fun j' h1 h2 => hno j' h1 (by omega)) x hx
    cases hev : r.2.events[j]? with
    | none =>
      obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := j) (fun ev h => by simp [hev] at h)
      rw [h1]; exact hx'
    | some ev =>
      have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
      have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
      by_cases hn : ev.node = y
      · cases ev with
        | tick w t =>
          have hn' : w = y := hn
          rw [hn'] at hev
          exact (HeadFrame.event (t := t) y ht0 (Or.inl hev)).grow x hx'
        | deliver w o t =>
          have hn' : w = y := hn
          rw [hn'] at hev
          exact (HeadFrame.event (t := t) y ht0 (Or.inr ⟨o, hev⟩)).grow x hx'
        | restart w t =>
          have hn' : w = y := hn
          rw [hn'] at hev
          exact absurd hev (hno j hj (Nat.lt_succ_self j) t)
      · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := j)
          (fun ev' h => by rw [hev] at h; cases h; exact hn)
        rw [h1]; exact hx'

/-- The last restart of `y` up to `k` is one of its restarts up to `k`. -/
private theorem lastRestart_some {y : V} {k : Nat} {w : Time} (h : lastRestart r y k = some w) :
    ∃ j ≤ k, RestartAt r y j ∧ evtTime r j = w := by
  classical
  unfold lastRestart at h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hjr, hjR⟩ := List.mem_filter.mp (List.mem_of_getLast? hj)
  exact ⟨j, Nat.lt_succ_iff.mp (List.mem_range.mp hjr), of_decide_eq_true hjR, rfl⟩

/-- A deadline from `τ` is at most `max τ S + δ` when every restart up to the cut is at or
before `S`. -/
theorem deadline_le {y : V} {k : Nat} {τ δ S : Time}
    (h : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ S) : deadline r y k τ δ ≤ max τ S + δ := by
  unfold deadline
  cases hl : lastRestart r y k with
  | none =>
    have : τ ≤ max τ S := le_max_left τ S
    simp only [Option.elim_none]
    linarith
  | some w =>
    obtain ⟨j, hj, hR, rfl⟩ := lastRestart_some hl
    have : max τ (evtTime r j) ≤ max τ S := max_le_max le_rfl (h j hj hR)
    simp only [Option.elim_some]
    linarith

/-- A later cut's deadline is not earlier: its last restart is not earlier. -/
theorem deadline_mono (hv : (epbsSystem ep V).Valid r) {y : V} {k' k : Nat}
    (hk : k' ≤ k) (τ δ : Time) : deadline r y k' τ δ ≤ deadline r y k τ δ := by
  classical
  unfold deadline
  cases hl' : lastRestart r y k' with
  | none =>
    simp only [Option.elim_none]
    cases lastRestart r y k with
    | none => exact le_rfl
    | some w => simp only [Option.elim_some]; linarith [le_max_left τ w]
  | some w' =>
    obtain ⟨j', hj'k', hR', rfl⟩ := lastRestart_some hl'
    let l := (List.range (k+1)).filter (fun j => decide (RestartAt r y j))
    have hj'l : j' ∈ l :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hR'⟩
    obtain ⟨m, hm⟩ : ∃ m, l.getLast? = some m := by
      cases h : l.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h ▸ hj'l) List.not_mem_nil
      | some m => exact ⟨m, rfl⟩
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hm
    have hpw : l.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
    have hj'm : j' ≤ m := by
      rw [hys] at hj'l hpw
      rcases List.mem_append.mp hj'l with h | h
      · exact (List.pairwise_append.mp hpw).2.2 j' h m (List.mem_singleton_self m) |>.le
      · exact (List.mem_singleton.mp h).le
    have hmR : RestartAt r y m := by
      have := List.mem_of_getLast? hm
      exact of_decide_eq_true (List.mem_filter.mp this).2
    have hl : lastRestart r y k = some (evtTime r m) := by
      unfold lastRestart; rw [hm]; rfl
    rw [hl]
    simp only [Option.elim_some]
    obtain ⟨_, ⟨hml, -⟩, -⟩ := hmR
    have := evtTime_le_evtTime hv hj'm hml
    linarith [max_le_max (le_refl τ) this]

/-- A logged AC entry of `y` at event `e` that is not silent comes from a tick or delivery
of `y`. -/
theorem sends_of_entry {y : V} {e : Nat} {c : LogEntry _} (hc : c ∈ eventLog r y e)
    (hs : ¬ Silent c) : Sends r y e := by
  cases hev : r.2.events[e]? with
  | none =>
    obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := e) (fun ev h => by simp [hev] at h)
    rw [h2] at hc; cases hc
  | some ev =>
    by_cases hn : ev.node = y
    · cases ev with
      | tick w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact ⟨t, Or.inl hev⟩
      | deliver w o t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact ⟨t, Or.inr ⟨o, hev⟩⟩
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact absurd ((atCut_succ_restart (r := r) y hev).2.2 c hc) hs
    · obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := e)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      rw [h2] at hc; cases hc

/-- A restart leaves the tallies. -/
theorem atCut_succ_restart_tallies (y : V) {i : Nat} {w : Time}
    (he : r.2.events[i]? = some (.restart y w)) :
    (Reads.atCut r y (i + 1)).node.ac.tallies = (Reads.atCut r y i).node.ac.tallies := by
  unfold Reads.atCut
  rw [r.2.stateBefore_succ he]
  simp only [Model.Run.step]
  rw [Function.update_self]
  rfl

/-- **The tallies an event adds**, each with an emitted HEAD logged by the event's AC calls, at
a time where the pre-event state is joined. -/
theorem tallies_event (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    ∃ qs, (Reads.atCut r y (i + 1)).node.ac.tallies = qs ++ (Reads.atCut r y i).node.ac.tallies ∧
      ∀ q ∈ qs, ∀ h, q.emittedHead = some h →
        (∃ e ∈ eventLog r y i, ∃ ℓ, e.cut = .ac ℓ ∧ ∃ em ∈ ℓ.emits, em.msg = .head h) ∧
          AC.joined (params (Reads.atCut r y i)) (Reads.atCut r y i).node.ac q.time ∧
            AC.FullReady q h (Reads.atCut r y (i + 1)).node.ac ∧
            FrameAbove (Reads.atCut r y i) (Reads.atCut r y (i + 1)) q := by
  cases hev : r.2.events[i]? with
  | none =>
    obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hev] at h)
    exact ⟨[], by rw [h1]; rfl, by simp⟩
  | some ev =>
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    by_cases hn : ev.node = y
    · cases ev with
      | tick w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        obtain ⟨qs, hqs, hall⟩ :=
          tallyLog_iff.mp (HeadFrame.event (t := t) y ht0 (Or.inl hev)).tal
        exact ⟨qs, hqs, fun q hq h hh => let ⟨⟨e, he, ℓ, hc, hm, _⟩, hr⟩ := hall q hq h hh
          ⟨⟨e, he, ℓ, hc, hm⟩, hr⟩⟩
      | deliver w o t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        obtain ⟨qs, hqs, hall⟩ :=
          tallyLog_iff.mp (HeadFrame.event (t := t) y ht0 (Or.inr ⟨o, hev⟩)).tal
        exact ⟨qs, hqs, fun q hq h hh => let ⟨⟨e, he, ℓ, hc, hm, _⟩, hr⟩ := hall q hq h hh
          ⟨⟨e, he, ℓ, hc, hm⟩, hr⟩⟩
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact ⟨[], atCut_succ_restart_tallies y hev, by simp⟩
    · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      exact ⟨[], by rw [h1]; rfl, by simp⟩

theorem mem_talliesAt (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    (∃ e ∈ eventLog r y i, ∃ ℓ, e.cut = .ac ℓ ∧ ∃ em ∈ ℓ.emits, em.msg = .head h) ∧
      AC.joined (params (Reads.atCut r y i)) (Reads.atCut r y i).node.ac q.time ∧
        AC.FullReady q h (Reads.atCut r y (i + 1)).node.ac ∧
        FrameAbove (Reads.atCut r y i) (Reads.atCut r y (i + 1)) q := by
  obtain ⟨qs, hqs, hall⟩ := tallies_event hv y i
  simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
    List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
  exact hall q (List.mem_reverse.mp hq) h hh

/-- The new tallies of an event with an emitted HEAD read the erased frame of the logged AC
call that emits it. -/
theorem tallies_event_frame (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    ∃ qs, (Reads.atCut r y (i + 1)).node.ac.tallies = qs ++ (Reads.atCut r y i).node.ac.tallies ∧
      ∀ q ∈ qs, ∀ h, q.emittedHead = some h →
        ∃ e ∈ eventLog r y i, ∃ ℓ, e.cut = .ac ℓ ∧ (∃ em ∈ ℓ.emits, em.msg = .head h) ∧
          q.frame = eraseFrame ℓ.frame := by
  cases hev : r.2.events[i]? with
  | none =>
    obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hev] at h)
    exact ⟨[], by rw [h1]; rfl, by simp⟩
  | some ev =>
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    by_cases hn : ev.node = y
    · cases ev with
      | tick w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        obtain ⟨qs, hqs, hall⟩ :=
          tallyLog_iff.mp (HeadFrame.event (t := t) y ht0 (Or.inl hev)).tal
        exact ⟨qs, hqs, fun q hq h hh => (hall q hq h hh).1⟩
      | deliver w o t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        obtain ⟨qs, hqs, hall⟩ :=
          tallyLog_iff.mp (HeadFrame.event (t := t) y ht0 (Or.inr ⟨o, hev⟩)).tal
        exact ⟨qs, hqs, fun q hq h hh => (hall q hq h hh).1⟩
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact ⟨[], atCut_succ_restart_tallies y hev, by simp⟩
    · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      exact ⟨[], by rw [h1]; rfl, by simp⟩

/-- **A recorded emission reads its emitting call's erased frame**: a tally of event `i` with an
emitted HEAD was recorded by a logged AC call of the event that emits it, on that call's erased
frame. -/
theorem mem_talliesAt_frame (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    ∃ e ∈ eventLog r y i, ∃ ℓ, e.cut = .ac ℓ ∧ (∃ em ∈ ℓ.emits, em.msg = .head h) ∧
      q.frame = eraseFrame ℓ.frame := by
  obtain ⟨qs, hqs, hall⟩ := tallies_event_frame hv y i
  simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
    List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
  exact hall q (List.mem_reverse.mp hq) h hh

/-- A restart call of `y` is a restart event of `y`. -/
theorem restart_event (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (h : RestartAt r y j) : ∃ w, r.2.events[j]? = some (.restart y w) := by
  obtain ⟨ℓ, ⟨-, e, he, hecut⟩, hℓ⟩ := h
  cases hev : r.2.events[j]? with
  | none =>
    obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := j) (fun ev h => by simp [hev] at h)
    rw [h2] at he; cases he
  | some ev =>
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    by_cases hn : ev.node = y
    · cases ev with
      | tick w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact absurd hℓ ((HeadFrame.event (t := t) y ht0 (Or.inl hev)).nores e he ℓ hecut)
      | deliver w o t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact absurd hℓ ((HeadFrame.event (t := t) y ht0 (Or.inr ⟨o, hev⟩)).nores e he ℓ hecut)
      | restart w t =>
        have hn' : w = y := hn
        subst hn'
        exact ⟨t, rfl⟩
    · obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := j)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      rw [h2] at he; cases he

/-- **An event's new pool entries are admitted by it, stamped at its time.** -/
theorem admitted_event (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat)
    {x : HeadVote (Fintype.card V) × Time} (hx : x ∈ (Reads.atCut r y (j + 1)).node.ac.heads)
    (hxn : x ∉ (Reads.atCut r y j).node.ac.heads) :
    SendOrAdmitAt r y j (.head x.1) ∧ x.2 = evtTime r j := by
  cases hev : r.2.events[j]? with
  | none =>
    obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := j) (fun ev h => by simp [hev] at h)
    rw [h1] at hx; exact absurd hx hxn
  | some ev =>
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    have hT : evtTime r j = ev.time := evtTime_of hev
    -- the stamp: C-AC's `Stamp` through the event
    have hstamp (hnr : ∀ t, r.2.events[j]? ≠ some (.restart y t)) : x.2 = evtTime r j := by
      have hc0 := Family.nodeChain_atCut r y j
      have h := Family.nodeStepOn_succ_exact r hv
        (Compat.moved_step r (Reads.atCut r y j) (hT ▸ ht0) _) y j
        (fun e he _ => by rw [hev] at he; cases he; exact hT.symm) hnr
        ⟨Compat.moved_refl hc0, Compat.grows_refl _,
          Compat.stamp_iff.mpr fun e he => Or.inl he⟩
      exact ((Compat.stamp_iff.mp h.2.2) x hx).resolve_left hxn
    by_cases hn : ev.node = y
    · cases ev with
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        rw [(atCut_succ_restart (r := r) y hev).1] at hx; cases hx
      | tick w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        obtain ⟨e, he, hE⟩ := (HeadFrame.event (t := t) y ht0 (Or.inl hev)).admit
          (poolInv hv y j).1 x hx hxn
        obtain ⟨ℓ, hℓ, hE⟩ := admitEntry_iff.mp hE
        refine ⟨⟨trivial, hjl, e, he, ℓ, hℓ, hE⟩, hstamp fun t' h => ?_⟩
        rw [hev] at h; cases h
      | deliver w o t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        obtain ⟨e, he, hE⟩ := (HeadFrame.event (t := t) y ht0 (Or.inr ⟨o, hev⟩)).admit
          (poolInv hv y j).1 x hx hxn
        obtain ⟨ℓ, hℓ, hE⟩ := admitEntry_iff.mp hE
        refine ⟨⟨trivial, hjl, e, he, ℓ, hℓ, hE⟩, hstamp fun t' h => ?_⟩
        rw [hev] at h; cases h
    · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := j)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      rw [h1] at hx; exact absurd hx hxn

/-- **An envelope new at an event was sent or admitted by the node there.** Restarts keep the
envelopes. -/
private theorem envelope_admitted_event (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat)
    {P : Envelope (Fintype.card V)} (h1 : (Reads.atCut r y (j + 1)).node.ac.holds P)
    (h0 : ¬ (Reads.atCut r y j).node.ac.holds P) : SendOrAdmitAt r y j (.envelope P) := by
  cases hev : r.2.events[j]? with
  | none =>
    obtain ⟨h, -⟩ := atCut_succ_other (r := r) y (i := j) (fun ev h => by simp [hev] at h)
    rw [h] at h1; exact absurd h1 h0
  | some ev =>
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    by_cases hn : ev.node = y
    · cases ev with
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        have he : (Reads.atCut r y (j + 1)).node.ac.envelopes =
            (Reads.atCut r y j).node.ac.envelopes := by
          unfold Reads.atCut
          rw [r.2.stateBefore_succ hev]
          simp only [Model.Run.step]
          rw [Function.update_self]
          rfl
        unfold State.holds at h0 h1; rw [he] at h1; exact absurd h1 h0
      | tick w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        obtain ⟨e, he, hE⟩ := (HeadFrame.event (t := t) y ht0 (Or.inl hev)).eadm
          P h1 h0
        obtain ⟨ℓ, hℓ, hr, hE⟩ := envAdmit_iff.mp hE
        exact ⟨trivial, hjl, e, he, ℓ, hℓ, Or.inr ⟨hr, hE⟩⟩
      | deliver w o t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        obtain ⟨e, he, hE⟩ := (HeadFrame.event (t := t) y ht0 (Or.inr ⟨o, hev⟩)).eadm
          P h1 h0
        obtain ⟨ℓ, hℓ, hr, hE⟩ := envAdmit_iff.mp hE
        exact ⟨trivial, hjl, e, he, ℓ, hℓ, Or.inr ⟨hr, hE⟩⟩
    · obtain ⟨h, -⟩ := atCut_succ_other (r := r) y (i := j)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      rw [h] at h1; exact absurd h1 h0

/-- **A held envelope was sent or admitted by the node** at an earlier event. -/
theorem envelope_admitted (hv : (epbsSystem ep V).Valid r) (y : V) {m : Nat}
    {P : Envelope (Fintype.card V)} (h : (Reads.atCut r y m).node.ac.holds P) :
    ∃ i < m, SendOrAdmitAt r y i (.envelope P) := by
  induction m with
  | zero =>
    obtain ⟨u, hu⟩ := h
    change (P, u) ∈ ([] : List (Envelope (Fintype.card V) × Time)) at hu
    cases hu
  | succ m ih =>
    by_cases hm : (Reads.atCut r y m).node.ac.holds P
    · obtain ⟨i, hi, hs⟩ := ih hm
      exact ⟨i, by omega, hs⟩
    · exact ⟨m, by omega, envelope_admitted_event hv y m h hm⟩

/-- **An accepted block's source object.** When `y` accepts `Q` at event `k`, its `seen` after
the event holds a signed proposal object `x` whose beacon is `Q`, and `x` is a part of an object
delivered to `y`, or an object `y` released, at an event up to `k` (`RunCuts.Src`). Parts are
transitive (`Model.Obj.Contains`), so wrapped and retried proposals are covered; `y`'s own
proposals are the release case. -/
theorem accept_source (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    {Q : Beacon (Fintype.card V)} (hA : AcceptAt r y k Q) :
    ∃ x ∈ (Reads.atCut r y (k + 1)).seen, ∃ i key s digest, x.msg = .item i ∧
      x.auth = .signed key (.proposer s) ∧ i.beacon ep.genesisRoot digest key = Q ∧
      ((∃ j ≤ k, ∃ O τ, r.2.events[j]? = some (.deliver y O τ) ∧ x ∈ O.parts) ∨
        ∃ j ≤ k, ∃ τ, r.2.SendsAt y j τ ∧ x ∈ r.2.releasesAt j) := by
  obtain ⟨-, e, he, hc⟩ := hA
  obtain ⟨x, hx, hxs⟩ :
      ∃ x ∈ (Reads.atCut r y (k + 1)).seen, AcceptSource ep Q x := by
    cases hev : r.2.events[k]? with
    | none =>
      obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := k) (fun ev h => by simp [hev] at h)
      rw [h2] at he; cases he
    | some ev =>
      have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
      by_cases hn : ev.node = y
      · cases ev with
        | tick w t =>
          have hn' : w = y := hn
          rw [hn'] at hev
          exact (HeadFrame.event (t := t) y ht0 (Or.inl hev)).asrc Q ⟨e, he, hc⟩
        | deliver w o t =>
          have hn' : w = y := hn
          rw [hn'] at hev
          exact (HeadFrame.event (t := t) y ht0 (Or.inr ⟨o, hev⟩)).asrc Q ⟨e, he, hc⟩
        | restart w t =>
          have hn' : w = y := hn
          rw [hn'] at hev
          have hlog : eventLog r y k = (CallLog.restartLog r.2 (r.2.stateBefore k y) y t).2 := by
            simp [eventLog, hev]
          rw [hlog] at he
          simp only [CallLog.restartLog, CallLog.entries, Goldilocks.Node.restart, List.map_cons,
            List.map_nil, List.mem_singleton] at he
          subst he
          cases hc
      · obtain ⟨-, h2⟩ := atCut_succ_other (r := r) y (i := k)
          (fun ev' h => by rw [hev] at h; cases h; exact hn)
        rw [h2] at he; cases he
  obtain ⟨i, key, s, digest, hm, ha, hb⟩ := acceptSource_iff.mp hxs
  refine ⟨x, hx, i, key, s, digest, hm, ha, hb, ?_⟩
  have hsrc := (FGProjection.Calls.held_iff.mp
    (FGProjection.RunCuts.held_stateBefore r.2 (k + 1) y)).1 x hx
  rcases (FGProjection.RunCuts.src_iff r.2).mp hsrc.self with
    ⟨j, hj, O, τ, hO, hxO⟩ | ⟨j, hj, τ, hS, hxS⟩
  · exact Or.inl ⟨j, by omega, O, τ, hO, hxO⟩
  · exact Or.inr ⟨j, by omega, τ, hS, hxS⟩

private theorem talliesAt_nil {y : V} {i : Nat}
    (h : (Reads.atCut r y (i + 1)).node.ac.tallies = (Reads.atCut r y i).node.ac.tallies)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) : False := by
  simp only [Reads.talliesAt, h, Nat.sub_self, List.take_zero, List.reverse_nil] at hq
  cases hq

/-- **A regular tally of an event** comes from a tick of the event on a state `A` whose pool lies
between the cuts around it, with the cut's restart time, at a time at most the event's. -/
theorem regular_event (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .regular) :
    i < r.2.events.length ∧ eventLog r y i ≠ [] ∧ (∀ w, r.2.events[i]? ≠ some (.restart y w)) ∧
      q.time ≤ evtTime r i ∧ ∃ A : State (Fintype.card V),
        AC.RegTally (sp := params (Reads.atCut r y i)) A q ∧
        (∀ x ∈ (Reads.atCut r y i).node.ac.heads, x ∈ A.heads) ∧
        (∀ x ∈ A.heads, x ∈ (Reads.atCut r y (i + 1)).node.ac.heads) ∧
        A.restartTime = (Reads.atCut r y i).node.ac.restartTime ∧
        RegFrame (Reads.atCut r y i) (Reads.atCut r y (i + 1)) A q := by
  cases hev : r.2.events[i]? with
  | none =>
    obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hev] at h)
    exact (talliesAt_nil (by rw [h1]) hq).elim
  | some ev =>
    have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    have hT : evtTime r i = ev.time := evtTime_of hev
    have hb := poolBound_atCut hv y hil (poolInv hv y i)
    by_cases hn : ev.node = y
    · have main (hF : HeadFrame ev.time (Reads.atCut r y i) (Reads.atCut r y (i + 1))
          (eventLog r y i)) (hnr : ∀ w, r.2.events[i]? ≠ some (.restart y w)) :
          i < r.2.events.length ∧ eventLog r y i ≠ [] ∧
          (∀ w, r.2.events[i]? ≠ some (.restart y w)) ∧ q.time ≤ evtTime r i ∧
          ∃ A : State (Fintype.card V), AC.RegTally (sp := params (Reads.atCut r y i)) A q ∧
            (∀ x ∈ (Reads.atCut r y i).node.ac.heads, x ∈ A.heads) ∧
            (∀ x ∈ A.heads, x ∈ (Reads.atCut r y (i + 1)).node.ac.heads) ∧
            A.restartTime = (Reads.atCut r y i).node.ac.restartTime ∧
            RegFrame (Reads.atCut r y i) (Reads.atCut r y (i + 1)) A q := by
        obtain ⟨qs, hqs, hall⟩ := regLog_iff.mp hF.reg
        simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
          List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
        obtain ⟨e, he, ℓ, -, -, hR, h1, h2, h3, h4, h5⟩ := hall q (List.mem_reverse.mp hq) hk
        exact ⟨hil, List.ne_nil_of_mem he, hnr, hT ▸ h4 (hT ▸ hb), e.acPre, hR, h1, h2, h3, h5⟩
      cases ev with
      | tick w t =>
        obtain rfl : w = y := hn
        have := main (HeadFrame.event (t := t) w ht0 (Or.inl hev)) fun w' h => by
          rw [hev] at h; cases h
        simpa only [hev] using this
      | deliver w o t =>
        obtain rfl : w = y := hn
        have := main (HeadFrame.event (t := t) w ht0 (Or.inr ⟨o, hev⟩)) fun w' h => by
          rw [hev] at h; cases h
        simpa only [hev] using this
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact (talliesAt_nil (atCut_succ_restart_tallies y hev) hq).elim
    · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      exact (talliesAt_nil (by rw [h1]) hq).elim

/-- **A voter tally of an event** is read by a walk of an AC call of the event on a state `A`
whose pool lies between the cuts around it, with the cut's restart time, at a time at most the
event's. -/
theorem voter_event (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .voter) :
    i < r.2.events.length ∧ eventLog r y i ≠ [] ∧ (∀ w, r.2.events[i]? ≠ some (.restart y w)) ∧
      q.time ≤ evtTime r i ∧ ∃ A : State (Fintype.card V),
        AC.VoterTally (sp := params (Reads.atCut r y i)) A q ∧
        (∀ x ∈ (Reads.atCut r y i).node.ac.heads, x ∈ A.heads) ∧
        (∀ x ∈ A.heads, x ∈ (Reads.atCut r y (i + 1)).node.ac.heads) ∧
        A.restartTime = (Reads.atCut r y i).node.ac.restartTime ∧
        RegFrame (Reads.atCut r y i) (Reads.atCut r y (i + 1)) A q := by
  cases hev : r.2.events[i]? with
  | none =>
    obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hev] at h)
    exact (talliesAt_nil (by rw [h1]) hq).elim
  | some ev =>
    have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    have hT : evtTime r i = ev.time := evtTime_of hev
    have hb := poolBound_atCut hv y hil (poolInv hv y i)
    by_cases hn : ev.node = y
    · have main (hF : HeadFrame ev.time (Reads.atCut r y i) (Reads.atCut r y (i + 1))
          (eventLog r y i)) (hnr : ∀ w, r.2.events[i]? ≠ some (.restart y w)) :
          i < r.2.events.length ∧ eventLog r y i ≠ [] ∧
          (∀ w, r.2.events[i]? ≠ some (.restart y w)) ∧ q.time ≤ evtTime r i ∧
          ∃ A : State (Fintype.card V), AC.VoterTally (sp := params (Reads.atCut r y i)) A q ∧
            (∀ x ∈ (Reads.atCut r y i).node.ac.heads, x ∈ A.heads) ∧
            (∀ x ∈ A.heads, x ∈ (Reads.atCut r y (i + 1)).node.ac.heads) ∧
            A.restartTime = (Reads.atCut r y i).node.ac.restartTime ∧
            RegFrame (Reads.atCut r y i) (Reads.atCut r y (i + 1)) A q := by
        obtain ⟨qs, hqs, hall⟩ := voterLog_iff.mp hF.voter
        simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
          List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
        obtain ⟨⟨e, he, -⟩, W, hV, h3, h1, h2, h4, h5⟩ := hall q (List.mem_reverse.mp hq) hk
        exact ⟨hil, List.ne_nil_of_mem he, hnr, hT ▸ h4 (hT ▸ hb), W, hV, h1, h2, h3, h5⟩
      cases ev with
      | tick w t =>
        obtain rfl : w = y := hn
        have := main (HeadFrame.event (t := t) w ht0 (Or.inl hev)) fun w' h => by
          rw [hev] at h; cases h
        simpa only [hev] using this
      | deliver w o t =>
        obtain rfl : w = y := hn
        have := main (HeadFrame.event (t := t) w ht0 (Or.inr ⟨o, hev⟩)) fun w' h => by
          rw [hev] at h; cases h
        simpa only [hev] using this
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact (talliesAt_nil (atCut_succ_restart_tallies y hev) hq).elim
    · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      exact (talliesAt_nil (by rw [h1]) hq).elim

/-- **The store log of every event**: `StoreLog` from the cut before it to the cut after it, at
its time. -/
private theorem storeLog_event (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    StoreLog (evtTime r i) (Reads.atCut r y i) (Reads.atCut r y (i + 1)) (eventLog r y i) := by
  cases hev : r.2.events[i]? with
  | none =>
    obtain ⟨h1, h2⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hev] at h)
    rw [h1, h2]
    exact .of_eq (fun _ => rfl) rfl (fun _ => rfl) fun _ he => (nomatch he)
  | some ev =>
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    have hT : evtTime r i = ev.time := evtTime_of hev
    by_cases hn : ev.node = y
    · cases ev with
      | tick w t =>
        obtain rfl : w = y := hn
        rw [hT]; exact (HeadFrame.event (t := t) w ht0 (Or.inl hev)).store
      | deliver w o t =>
        obtain rfl : w = y := hn
        rw [hT]; exact (HeadFrame.event (t := t) w ht0 (Or.inr ⟨o, hev⟩)).store
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        have hlog : eventLog r y i = (CallLog.restartLog r.2 (r.2.stateBefore i y) y t).2 := by
          simp [eventLog, hev]
        have hst : Reads.atCut r y (i + 1) =
            (CallLog.restartLog r.2 (r.2.stateBefore i y) y t).1.st := by
          unfold Reads.atCut
          rw [r.2.stateBefore_succ hev]
          simp only [Model.Run.step]
          rw [Function.update_self]
          rfl
        rw [hlog, hst]
        refine .of_eq (fun _ => rfl) rfl (fun hE => AC.eraseState_blocks hE) ?_
        simp only [CallLog.restartLog, CallLog.entries, Goldilocks.Node.restart, List.map_cons,
          List.map_nil, List.mem_singleton]
        rintro e rfl D h
        cases h
    · obtain ⟨h1, h2⟩ := atCut_succ_other (r := r) y (i := i)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      rw [h1, h2]
      exact .of_eq (fun _ => rfl) rfl (fun _ => rfl) fun _ he => (nomatch he)

/-- **Readiness at acceptance across an event, per entry**: every block new in a node's store
over event `i` is accepted by an entry of the event's log, and a FULL-binding parent's payload is
ready in that entry's own pre-state (`AcceptLog`). -/
theorem acceptLog_event (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    AcceptLog (Reads.atCut r y i) (Reads.atCut r y (i + 1)) (eventLog r y i) := by
  cases hev : r.2.events[i]? with
  | none =>
    obtain ⟨h1, h2⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hev] at h)
    rw [h1, h2]
    exact .of_eq fun _ => rfl
  | some ev =>
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    by_cases hn : ev.node = y
    · cases ev with
      | tick w t =>
        obtain rfl : w = y := hn
        exact (HeadFrame.event (t := t) w ht0 (Or.inl hev)).accept
      | deliver w o t =>
        obtain rfl : w = y := hn
        exact (HeadFrame.event (t := t) w ht0 (Or.inr ⟨o, hev⟩)).accept
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        have hlog : eventLog r y i = (CallLog.restartLog r.2 (r.2.stateBefore i y) y t).2 := by
          simp [eventLog, hev]
        have hst : Reads.atCut r y (i + 1) =
            (CallLog.restartLog r.2 (r.2.stateBefore i y) y t).1.st := by
          unfold Reads.atCut
          rw [r.2.stateBefore_succ hev]
          simp only [Model.Run.step]
          rw [Function.update_self]
          rfl
        rw [hlog, hst]
        exact .of_eq fun _ => rfl
    · obtain ⟨h1, h2⟩ := atCut_succ_other (r := r) y (i := i)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      rw [h1, h2]
      exact .of_eq fun _ => rfl

theorem fg_blocks_mono (hv : (epbsSystem ep V).Valid r) (y : V) {i m : Nat} (h : i ≤ m)
    {ρ : Nat} {X : Beacon (Fintype.card V)}
    (hX : (Reads.atCut r y i).node.fg.blocks ρ = some X) :
    (Reads.atCut r y m).node.fg.blocks ρ = some X := by
  induction m, h using Nat.le_induction with
  | base => exact hX
  | succ m _ ih => exact (storeLog_iff.mp (storeLog_event hv y m)).1 ρ X ih

/-- **The finalized block only advances**: across one event, the new finalized block descends
from the old one in the new store (a restart keeps the store). -/
theorem F_anc_succ (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    Goldilocks.Anc (Reads.atCut r y (i + 1)).node.fg.tree (Reads.atCut r y i).node.fg.F
      (Reads.atCut r y (i + 1)).node.fg.F := by
  cases hev : r.2.events[i]? with
  | none =>
    obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hev] at h)
    rw [h1]; exact .refl
  | some ev =>
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    by_cases hn : ev.node = y
    · cases ev with
      | tick w t =>
        obtain rfl : w = y := hn
        exact (HeadFrame.event (t := t) w ht0 (Or.inl hev)).fmono
      | deliver w o t =>
        obtain rfl : w = y := hn
        exact (HeadFrame.event (t := t) w ht0 (Or.inr ⟨o, hev⟩)).fmono
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        have hst : Reads.atCut r y (i + 1) =
            (CallLog.restartLog r.2 (r.2.stateBefore i y) y t).1.st := by
          unfold Reads.atCut
          rw [r.2.stateBefore_succ hev]
          simp only [Model.Run.step]
          rw [Function.update_self]
          rfl
        rw [hst]
        exact .refl
    · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      rw [h1]; exact .refl

/-- `F_anc_succ` across cuts `i ≤ m`. -/
theorem F_anc_le (hv : (epbsSystem ep V).Valid r) (y : V) {i m : Nat} (h : i ≤ m) :
    Goldilocks.Anc (Reads.atCut r y m).node.fg.tree (Reads.atCut r y i).node.fg.F
      (Reads.atCut r y m).node.fg.F := by
  induction m, h using Nat.le_induction with
  | base => exact .refl
  | succ m _ ih =>
    exact (ih.mono fun X hX => fg_blocks_mono hv y (Nat.le_succ m) hX).trans (F_anc_succ hv y m)

theorem tree_first (y : V) {m : Nat} {D : Beacon (Fintype.card V)}
    (hD : D ∈ (Reads.atCut r y m).node.fg.tree) :
    D ∈ (Reads.atCut r y 0).node.fg.tree ∨ ∃ i < m, D ∉ (Reads.atCut r y i).node.fg.tree ∧
      D ∈ (Reads.atCut r y (i + 1)).node.fg.tree := by
  induction m with
  | zero => exact Or.inl hD
  | succ m ih =>
    by_cases h : D ∈ (Reads.atCut r y m).node.fg.tree
    · rcases ih h with h0 | ⟨i, hi, h1, h2⟩
      · exact Or.inl h0
      · exact Or.inr ⟨i, by omega, h1, h2⟩
    · exact Or.inr ⟨m, by omega, h, hD⟩

/-- A block new in a node's store at an event was accepted by it then, with its parent stored and
its payload ready when it binds the parent FULL. -/
theorem new_block (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    {D : Beacon (Fintype.card V)} (h1 : D ∉ (Reads.atCut r y i).node.fg.tree)
    (h2 : D ∈ (Reads.atCut r y (i + 1)).node.fg.tree) :
    AcceptAt r y i D ∧ ∃ ρ C, D.parent = some ρ ∧
      (Reads.atCut r y (i + 1)).node.fg.blocks ρ = some C ∧
      (D.acPayload.parentPayload = some C.acPayload.bid.digest →
        ReadyPayload C (Reads.atCut r y (i + 1)).node.ac.holds
          (Reads.atCut r y (i + 1)).node.ac.sampled id) := by
  obtain ⟨⟨e, he, hc⟩, rest⟩ := (storeLog_iff.mp (storeLog_event hv y i)).2.1 D h2 h1
  have hil : i < r.2.events.length := by
    by_contra hn
    have hnone : r.2.events[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    have : eventLog r y i = [] := by simp [eventLog, hnone]
    rw [this] at he; cases he
  exact ⟨⟨hil, e, he, hc⟩, rest⟩

theorem accept_tree (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {D : Beacon (Fintype.card V)} (h : AcceptAt r y i D) :
    D ∈ (Reads.atCut r y (i + 1)).node.fg.tree :=
  (storeLog_iff.mp (storeLog_event hv y i)).2.2.1 D h.2

theorem tree_zero_parent {y : V} {D : Beacon (Fintype.card V)}
    (h : D ∈ (Reads.atCut r y 0).node.fg.tree) : D.parent = none := by
  have h0 : (Reads.atCut r y 0).node.fg =
      Goldilocks.Store.init (epbsAC (params (Reads.atCut r y 0))).genesisPayload := rfl
  change (Reads.atCut r y 0).node.fg.blocks D.root = some D at h
  rw [h0] at h
  unfold Goldilocks.Store.init at h
  dsimp only at h
  split_ifs at h
  obtain rfl := (Option.some.inj h).symm
  simp [Goldilocks.Params.genesisBlock]

/-- **An event's ancestors of a stored block are stored**: a later store's ancestors of a block in
an earlier, reachable store are in the earlier store. -/
theorem anc_stored (hv : (epbsSystem ep V).Valid r) (y : V) {m j : Nat} (hmj : m ≤ j)
    {P X : Beacon (Fintype.card V)} (hP : P ∈ (Reads.atCut r y m).node.fg.tree)
    (hX : (Reads.atCut r y j).node.fg.Anc X P) : X ∈ (Reads.atCut r y m).node.fg.tree := by
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y m)).1
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hreach
  induction hX using Relation.ReflTransGen.head_induction_on with
  | refl => exact hP
  | @head X' Y hpar _ ih =>
    obtain ⟨hXj, hYj, hYp⟩ := hpar
    -- `Y` is stored at `m`, so its parent is
    have hYm := ih
    rcases (hacc.2.2.2 Y hYm).cases_tail with hg | ⟨Z, -, hZ⟩
    · subst hg; simp [Goldilocks.Params.genesisBlock] at hYp
    · obtain ⟨hZm, -, hYZ⟩ := hZ
      have hr : Z.root = X'.root := Option.some.inj (hYZ.symm.trans hYp)
      have hZj := fg_blocks_mono hv y hmj (hZm : (Reads.atCut r y m).node.fg.blocks Z.root = some Z)
      have hXj' : (Reads.atCut r y j).node.fg.blocks X'.root = some X' := hXj
      rw [hr, hXj'] at hZj
      obtain rfl := Option.some.inj hZj
      exact hZm

/-- **The AC block log at every cut**: erased entries, each stamped at most the time of every
event from the one before the cut on. -/
private theorem blocks_inv (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    ∀ x ∈ (Reads.atCut r y i).node.ac.blocks, eraseBlock x.1 = x.1 ∧
      ∀ k, i ≤ k + 1 → k < r.2.events.length → x.2 ≤ evtTime r k := by
  induction i with
  | zero =>
    intro x hx
    change x ∈ [((params (Reads.atCut r y 0)).toParams.genesisBlock
      (epbsAC (params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at hx
    obtain rfl := List.mem_singleton.mp hx
    refine ⟨rfl, fun k _ hk => ?_⟩
    have h0 := (hv.in_horizon _ (List.getElem_mem hk)).1
    rw [← evtTime_of (List.getElem?_eq_getElem hk)] at h0
    exact h0
  | succ i ih =>
    by_cases hil : i < r.2.events.length
    · have hb := poolBound_atCut hv y hil (poolInv hv y i)
      obtain ⟨hg, he, hs⟩ :=
        (storeLog_iff.mp (storeLog_event hv y i)).2.2.2.2 fun x hx => (ih x hx).1
      intro x hx
      refine ⟨he x hx, fun k hk hkl => ?_⟩
      exact (hs hb (fun x hx => (ih x hx).2 i (by omega) hil) x hx).trans
        (evtTime_le_evtTime hv (by omega) hkl)
    · have hnone : r.2.events[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hnone] at h)
      rw [h1]
      exact fun x hx => ⟨(ih x hx).1, fun k hk hkl => (ih x hx).2 k (by omega) hkl⟩

/-- AC block entries are erased. -/
theorem blocks_erased (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    ∀ x ∈ (Reads.atCut r y i).node.ac.blocks, eraseBlock x.1 = x.1 :=
  fun x hx => (blocks_inv hv y i x hx).1

/-- AC block entries persist. -/
theorem blocks_persist (hv : (epbsSystem ep V).Valid r) (y : V) {m m' : Nat}
    (h : m ≤ m') {x : Beacon (Fintype.card V) × Time}
    (hx : x ∈ (Reads.atCut r y m).node.ac.blocks) : x ∈ (Reads.atCut r y m').node.ac.blocks := by
  induction m', h using Nat.le_induction with
  | base => exact hx
  | succ m' _ ih =>
    exact ((storeLog_iff.mp (storeLog_event hv y m')).2.2.2.2
      fun x hx => (blocks_inv hv y m' x hx).1).1 x ih

/-- AC block entries are stamped at most the time of every event from the one before the cut on. -/
theorem blocks_stamp_le (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    ∀ x ∈ (Reads.atCut r y i).node.ac.blocks, ∀ k, i ≤ k + 1 → k < r.2.events.length →
      x.2 ≤ evtTime r k :=
  fun x hx => (blocks_inv hv y i x hx).2

/-- A block stored at cut `m + 1` has an AC block entry by then, stamped at most event `m`'s
time, and kept at every later cut. -/
theorem stored_block_entry (hv : (epbsSystem ep V).Valid r) (y : V) {m m' : Nat}
    (hm : m < r.2.events.length) (hmm : m + 1 ≤ m') {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r y (m + 1)).node.fg.tree) :
    ∃ u, (eraseBlock B, u) ∈ (Reads.atCut r y m').node.ac.blocks ∧ u ≤ evtTime r m := by
  obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y (m + 1))).1 B hB
  exact ⟨u, blocks_persist hv y hmm hu, (blocks_inv hv y (m + 1) _ hu).2 m le_rfl hm⟩

/-- **An optimistic tally of an event** read in its slot before `ts s + 2Δ`, with its supporters
in the pool after the event. -/
theorem optimistic_event (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) (hk : q.kind = .optimistic) :
    AC.OptTally (sp := params (Reads.atCut r y i)) (Reads.atCut r y (i + 1)).node.ac q := by
  cases hev : r.2.events[i]? with
  | none =>
    obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i) (fun ev h => by simp [hev] at h)
    exact (talliesAt_nil (by rw [h1]) hq).elim
  | some ev =>
    have ht0 : 0 ≤ ev.time := (hv.in_horizon ev (List.mem_of_getElem? hev)).1
    by_cases hn : ev.node = y
    · have main (t' : Time) (hF : HeadFrame t' (Reads.atCut r y i) (Reads.atCut r y (i + 1))
          (eventLog r y i)) :
          AC.OptTally (sp := params (Reads.atCut r y i)) (Reads.atCut r y (i + 1)).node.ac q := by
        obtain ⟨qs, hqs, hall⟩ := optFrame_iff.mp hF.opt
        simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
          List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
        exact hall q (List.mem_reverse.mp hq) hk
      cases ev with
      | tick w t =>
        obtain rfl : w = y := hn
        exact main t (HeadFrame.event (t := t) w ht0 (Or.inl hev))
      | deliver w o t =>
        obtain rfl : w = y := hn
        exact main t (HeadFrame.event (t := t) w ht0 (Or.inr ⟨o, hev⟩))
      | restart w t =>
        have hn' : w = y := hn
        rw [hn'] at hev
        exact (talliesAt_nil (atCut_succ_restart_tallies y hev) hq).elim
    · obtain ⟨h1, -⟩ := atCut_succ_other (r := r) y (i := i)
        (fun ev' h => by rw [hev] at h; cases h; exact hn)
      exact (talliesAt_nil (by rw [h1]) hq).elim

private theorem foldLog_cons_ne_nil {α β γ : Type} (f : β → α → β × List γ) (start : β)
    (x : α) (xs : List α) (h : (f start x).2 ≠ []) :
    (CallLog.foldLog f start (x :: xs)).2 ≠ [] := by
  unfold CallLog.foldLog
  rw [List.foldl_cons]
  generalize hr : (let u := f (start, ([] : List γ)).1 x; (u.1, ([] : List γ) ++ u.2)) = r0
  have h0 : r0.2 ≠ [] := by rw [← hr]; simpa using h
  clear hr
  induction xs generalizing r0 with
  | nil => exact h0
  | cons y ys ih =>
    exact ih _ (by simp only [ne_eq, List.append_eq_nil_iff, not_and]; exact fun h' => absurd h' h0)

/-- A tick event logs its tick duty's AC call. -/
theorem tick_isCall (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat} {t : Time}
    (hk : r.2.events[k]? = some (Event.tick y t)) : IsCall r y k := by
  refine ⟨(List.getElem?_eq_some_iff.mp hk).1, ?_⟩
  have haw : r.1.awake y t = true := hv.tick_awake y t (List.mem_of_getElem? hk)
  have hsel : r.2.ownKey y ∈ r.2.sel Role.localDuty := by
    have h := hv.selValid Role.localDuty
    change r.2.sel Role.localDuty = Finset.univ at h
    rw [h]; exact Finset.mem_univ _
  simp only [eventLog, hk, ite_true]
  unfold CallLog.tickLog
  simp only [haw, ite_true]
  intro hnil
  have h1 := (List.append_eq_nil_iff.mp hnil).1
  revert h1
  unfold CallLog.runDutiesLog
  have hd : (Model.protoOf (epbsFamily ep) r.1).duties t = Duty.tick t :: _ := rfl
  rw [hd]
  refine foldLog_cons_ne_nil _ _ _ _ ?_
  have hrole : (Model.protoOf (epbsFamily ep) r.1).role (Duty.tick t) = Role.localDuty := rfl
  simp only [CallLog.dutyStepLog, hrole, hsel, ite_true, CallLog.actLog, CallLog.entries,
    List.map_cons, List.map_nil, ne_eq, List.cons_append, reduceCtorEq, not_false_eq_true]

/-- **A node ticks at a time before one of its calls** when it did not restart in between: it
was awake then, since a wake in between is a restart (`ExecutionValid.wake_restart`), which comes
before the call's tick or delivery at the same time. -/
theorem tick_before (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} {T : Time}
    (hc : IsCall r y i) (hnr : ∀ w, r.2.events[i]? ≠ some (.restart y w)) (hT0 : 0 ≤ T)
    (hTi : T ≤ evtTime r i) (hh : r.2.point.HonestAt y (evtTime r i))
    (hrs : ∀ j ≤ i, RestartAt r y j → evtTime r j < T) :
    ∃ k : Nat, r.2.events[k]? = some (Event.tick y T) := by
  obtain ⟨hil, hne⟩ := hc
  -- the call is a tick or delivery of `y`, so `y` is awake then
  have hR : r.1.awake y (evtTime r i) = true := by
    cases hev : r.2.events[i]? with
    | none => exact absurd (by simp [eventLog, hev]) hne
    | some ev =>
      rw [evtTime_of hev]
      have hmem := List.mem_of_getElem? hev
      cases ev with
      | tick w t =>
        by_cases hw : y = w
        · subst hw; exact hv.tick_awake _ _ hmem
        · exact absurd (by simp [eventLog, hev, hw]) hne
      | deliver w o t =>
        by_cases hw : y = w
        · subst hw; exact hv.deliver_awake _ _ _ hmem
        · exact absurd (by simp [eventLog, hev, hw]) hne
      | restart w t =>
        by_cases hw : y = w
        · subst hw; exact absurd hev (hnr t)
        · exact absurd (by simp [eventLog, hev, hw]) hne
  have hH : evtTime r i ≤ r.2.horizon := by
    have := (hv.in_horizon _ (List.getElem_mem hil)).2
    rwa [← evtTime_of (List.getElem?_eq_getElem hil)] at this
  have hhT : r.2.point.HonestAt y T := fun hf => hh (r.2.point.faultyAt_mono hTi hf)
  suffices haw : r.1.awake y T = true by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp
      (hv.tick_total y T hT0 (hTi.trans hH) hhT haw)
    exact ⟨k, hk⟩
  by_contra hn
  have hn' : r.1.awake y T = false := by simpa using hn
  -- the first awake time after `T`, a wake
  classical
  have hex : ∃ d : Nat, r.1.awake y (T + d) = true ∧ T + d ≤ evtTime r i :=
    ⟨(evtTime r i - T).toNat, by rw [Int.toNat_of_nonneg (by linarith)]; simp [hR]⟩
  let d := Nat.find hex
  obtain ⟨hdA, hdR⟩ := Nat.find_spec hex
  have hd0 : d ≠ 0 := by
    intro h0
    have : r.1.awake y (T + d) = true := hdA
    rw [h0] at this; simp only [Nat.cast_zero, add_zero] at this; rw [hn'] at this; cases this
  have hprev : r.1.awake y (T + d - 1) = false := by
    have hlt : d - 1 < d := by omega
    have := Nat.find_min hex hlt
    have hc : ((d - 1 : Nat) : Time) = (d : Time) - 1 := by
      push_cast [Nat.one_le_iff_ne_zero.mpr hd0]; ring
    rw [hc] at this
    by_cases hA : r.1.awake y (T + d - 1) = true
    · exact absurd ⟨by rw [show T + ((d : Time) - 1) = T + d - 1 by ring]; exact hA,
        by linarith⟩ this
    · simpa using hA
  have hwake : Wakes r.1 y (T + d) := ⟨hdA, hprev⟩
  have hpos : 0 < T + d := by
    have : (0 : Time) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
    linarith
  have hhw : r.2.point.HonestAt y (T + d) := fun hf => hh (r.2.point.faultyAt_mono hdR hf)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp
    (hv.wake_restart y (T + d) hpos (hdR.trans hH) hhw hwake)
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hj).1
  -- the restart is not after the call: restarts come first at a time
  have hji : j ≤ i := by
    by_contra hlt
    have hk := List.pairwise_iff_getElem.mp hv.sorted i j hil hjl (by omega)
    rw [List.getElem?_eq_some_iff.mp hj |>.2] at hk
    have hT' := evtTime_of (List.getElem?_eq_getElem hil)
    rcases hk with hk | ⟨hk, hp⟩
    · change r.2.events[i].time < T + d at hk; rw [← hT'] at hk; linarith
    · revert hp
      cases hev : r.2.events[i] with
      | restart w t =>
        have hy : w = y := by
          have := hne; simp [eventLog, List.getElem?_eq_getElem hil, hev] at this
          exact this.1.symm
        subst hy
        exact absurd (by rw [List.getElem?_eq_getElem hil, hev]) (hnr t)
      | tick w t => simp [Event.phase]
      | deliver w o t => simp [Event.phase]
  have hRj : RestartAt r y j := (atCut_succ_restart (r := r) y hj).2.1
  have := hrs j hji hRj
  rw [evtTime_of hj] at this
  change T + d < T at this
  have : (0 : Time) ≤ d := by positivity
  linarith

end Run

end Family

end Consensus.EpbsGoldilocks

end
