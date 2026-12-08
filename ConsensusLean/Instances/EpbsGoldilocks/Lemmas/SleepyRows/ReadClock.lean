module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Batch
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.HonestBallots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun

/-! # The reader's clock at a read after its slot-`m` update

At the read cut `endCut u` the reader's clock is between its update tick `t_m + 6Δ` and `u`:
it ticks then, and every later event of it before the cut is in `[t_m + 6Δ, u]`. The helpers
are those of `Healthy/OptimisticReads` (`time_succ`), private there. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- Events before the cut that ends time `u` are at most `u`. -/
private theorem evtTime_le_of_lt_endCut' (hv : (epbsSystem ep V).Valid r) {u : Time} {j : Nat}
    (h : j < ((epbsSystem ep V).trace r).endCut u) : evtTime r j ≤ u := by
  have hk : ((epbsSystem ep V).trace r).endCut u ≤ r.2.events.length := Nat.findGreatest_le _
  have hne : ((epbsSystem ep V).trace r).endCut u ≠ 0 := by omega
  have hle : r.2.cutTime (((epbsSystem ep V).trace r).endCut u) ≤ u :=
    Nat.findGreatest_of_ne_zero rfl hne
  obtain ⟨k, hk'⟩ : ∃ k, ((epbsSystem ep V).trace r).endCut u = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [hk'] at h hk hle
  exact (Family.evtTime_le_evtTime hv (Nat.le_of_lt_succ h) (by omega)).trans hle

set_option linter.unusedSectionVars false in
/-- The node's tick and delivery duties at `t` carry no other time. -/
private theorem duty_time' {t : Time} {d : Duty}
    (hd : d ∈ (protoOf (epbsFamily ep) r.1).duties t ∨
      d ∈ (protoOf (epbsFamily ep) r.1).deliverDuties t) {u : Time}
    (hu : d = .receive u) : u = t := by
  have hd' : d ∈ (List.append ([.tick t] ++
      (if t > 0 ∧ t % (4*r.1.ΔAC) = 0 then [.propose (t / (4*r.1.ΔAC)).toNat] else []) ++
      (if t % (4*r.1.ΔAC) = 2*r.1.ΔAC then [.offer ((t / (4*r.1.ΔAC)).toNat+1)] else []))
      [.receive t, .release, .attest, .retry] : List Duty) ∨
      d ∈ ([.receive t, .release] : List Duty) := hd
  subst hu
  rcases hd' with hd | hd <;> (try split_ifs at hd) <;>
    simp only [List.append_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Duty.receive.injEq, reduceCtorEq, false_or] at hd <;> exact hd

/-- One event keeps the node's clock in `[lo, hi]` when the event's time is there; a tick or
restart sets the clock, a delivery's receive duty too, after a processing that keeps it. -/
private theorem time_succ {v : V} {i : Nat} {lo hi : Time}
    (hT : ∀ e, r.2.events[i]? = some e → e.node = v → lo ≤ e.time ∧ e.time ≤ hi)
    (hQ : (lo ≤ (Reads.atCut r v i).time ∧ (Reads.atCut r v i).time ≤ hi) ∨
      ∃ t, r.2.events[i]? = some (.tick v t)) :
    lo ≤ (Reads.atCut r v (i + 1)).time ∧ (Reads.atCut r v (i + 1)).time ≤ hi := by
  let Q := fun L : Family.Local ep (pubOf r.1) => lo ≤ L.time ∧ L.time ≤ hi
  have hact : ∀ t (L : Family.Local ep (pubOf r.1)) (d : Duty),
      (d ∈ (protoOf (epbsFamily ep) r.1).duties t ∨
        d ∈ (protoOf (epbsFamily ep) r.1).deliverDuties t) →
      lo ≤ t ∧ t ≤ hi → Q L → Q (Family.act L d).1 := by
    intro t L d hd ht hL
    have h := congrArg Prod.snd (Family.act_key_time L d)
    cases d with
    | receive u =>
      dsimp only at h
      change lo ≤ (Family.act L (.receive u)).1.time ∧ (Family.act L (.receive u)).1.time ≤ hi
      rw [h, duty_time' hd rfl]
      exact ht
    | _ => dsimp only at h; change lo ≤ (Family.act L _).1.time ∧ _ ≤ hi; rw [h]; exact hL
  have hrec : ∀ (L : Family.Local ep (pubOf r.1)) o ds, Q L → Q (Family.recordOwn L o ds) := by
    intro L o ds hL
    have h := congrArg Prod.snd (Family.recordOwn_key_time L o ds)
    change lo ≤ (Family.recordOwn L o ds).time ∧ (Family.recordOwn L o ds).time ≤ hi
    dsimp only at h
    rw [h]
    exact hL
  unfold Reads.atCut at hQ ⊢
  cases he : r.2.events[i]? with
  | none =>
    have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
    have hQ' : Q (r.2.stateBefore i v).st := by
      rcases hQ with h | ⟨t, ht⟩
      · exact h
      · rw [he] at ht; cases ht
    unfold Run.stateBefore at hQ' ⊢
    rwa [List.take_of_length_le (hlen.trans (Nat.le_succ i)), ← List.take_of_length_le hlen]
  | some e =>
    rw [r.2.stateBefore_succ he]
    by_cases hw : e.node = v
    · have hTe := hT e he hw
      cases e with
      | tick w t =>
        change w = v at hw
        subst w
        rw [Run.step, Function.update_self]
        exact r.2.tick_invariant Q _ v t (fun L d hd hL => hact t L d (Or.inl hd) hTe hL)
          (fun L o ds _ hL => hrec L o ds hL) hTe
      | deliver w o t =>
        change w = v at hw
        subst w
        have hQ' : Q (r.2.stateBefore i v).st := by
          rcases hQ with h | ⟨t', ht⟩
          · exact h
          · rw [he] at ht; cases ht
        rw [Run.step, Function.update_self]
        exact r.2.deliver_invariant Q _ v o t (fun L d hd hL => hact t L d (Or.inr hd) hTe hL)
          (fun L x ds _ hL => hrec L x ds hL) hQ'
      | restart w t =>
        change w = v at hw
        subst w
        rw [Run.step, Function.update_self]
        exact hTe
    · have hQ' : Q (r.2.stateBefore i v).st := by
        rcases hQ with h | ⟨t', ht⟩
        · exact h
        · rw [he] at ht; cases ht; exact absurd rfl hw
      cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact hQ'

/-- **A node's clock at a later cut is at least the time of each of its earlier events**: a
tick or restart sets the clock to its time, a delivery's receive duty too
(`Family.atCut_time_of_sends`), and later events of the node are not earlier. -/
theorem clock_ge_of_event (hv : (epbsSystem ep V).Valid r) {y : V} {j k : Nat}
    {e : Event V (protoOf (epbsFamily ep) r.1).Object} (he : r.2.events[j]? = some e)
    (hn : e.node = y) (hjk : j < k) :
    e.time ≤ (Reads.atCut r y k).time := by
  have hev : r.2.ExecutionValid := hv
  have hH : e.time ≤ r.2.horizon := (hev.in_horizon _ (List.mem_of_getElem? he)).2
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hbase : e.time ≤ (Reads.atCut r y (j + 1)).time ∧
      (Reads.atCut r y (j + 1)).time ≤ r.2.horizon := by
    cases e with
    | tick w t =>
      change w = y at hn
      subst hn
      exact time_succ (fun e' he' _ => by
        rw [he] at he'; cases he'; exact ⟨le_rfl, hH⟩) (Or.inr ⟨_, he⟩)
    | deliver w o t =>
      change w = y at hn
      subst hn
      rw [Family.atCut_time_of_sends hv (Or.inr ⟨o, he⟩)]
      exact ⟨le_rfl, hH⟩
    | restart w t =>
      change w = y at hn
      subst hn
      unfold Reads.atCut
      rw [r.2.stateBefore_succ he, Run.step, Function.update_self]
      exact ⟨le_rfl, hH⟩
  have key : ∀ i, j + 1 ≤ i → i ≤ k →
      e.time ≤ (Reads.atCut r y i).time ∧ (Reads.atCut r y i).time ≤ r.2.horizon := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => hbase
    | succ i hi ih =>
      intro hik
      refine time_succ (fun e' he' _ => ?_) (Or.inl (ih (by omega)))
      have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he').1
      have := Family.evtTime_le_evtTime hv (show j ≤ i by omega) hil
      rw [Family.evtTime_of he, Family.evtTime_of he'] at this
      exact ⟨this, (hev.in_horizon _ (List.mem_of_getElem? he')).2⟩
  exact (key k (Nat.succ_le_of_lt hjk) le_rfl).1

/-- **The reader's clock at any cut after its slot-`m` update tick** is in `[t_m + 6Δ, u]` when
each of its events between the tick and the cut is at most `u`. -/
theorem readClock_at (hv : (epbsSystem ep V).Valid r) {y : V} {g m k : Nat} {u : Time}
    (hk : r.2.events[g]? = some (.tick y (updateTime r m))) (hgk : g < k)
    (hdu : updateTime r m ≤ u)
    (hev : ∀ j, g < j → j < k → ∀ e, r.2.events[j]? = some e → e.node = y → e.time ≤ u) :
    updateTime r m ≤ (Reads.atCut r y k).time ∧ (Reads.atCut r y k).time ≤ u := by
  have hgt : evtTime r g = updateTime r m := Family.evtTime_of hk
  have hbase : updateTime r m ≤ (Reads.atCut r y (g + 1)).time ∧
      (Reads.atCut r y (g + 1)).time ≤ u :=
    time_succ (fun e he _ => by
      rw [hk] at he; cases he; exact ⟨le_rfl, hdu⟩) (Or.inr ⟨_, hk⟩)
  have key : ∀ i, g + 1 ≤ i → i ≤ k →
      updateTime r m ≤ (Reads.atCut r y i).time ∧ (Reads.atCut r y i).time ≤ u := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => hbase
    | succ j hj ih =>
      intro hjk
      refine time_succ (fun e he hn => ?_) (Or.inl (ih (by omega)))
      have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
      rw [← Family.evtTime_of he]
      exact ⟨hgt ▸ Family.evtTime_le_evtTime hv (by omega) hjl,
        Family.evtTime_of he ▸ hev j (by omega) (by omega) e he hn⟩
  exact key k (Nat.succ_le_of_lt hgk) le_rfl

/-- **The reader's clock at a read after its slot-`m` update is in `[t_m + 6Δ, u]`**, hence in
the read window `[t_m + 6Δ, t_m + 10Δ)`. -/
theorem readClock (hv : (epbsSystem ep V).Valid r) {y : V} {g m : Nat} {u : Time}
    (hk : r.2.events[g]? = some (.tick y (updateTime r m)))
    (hdu : updateTime r m ≤ u) (hud : u < updateTime r m + 4 * r.1.ΔAC) :
    updateTime r m ≤ (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).time ∧
      (Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).time <
        updateTime r m + 4 * r.1.ΔAC := by
  have hgl : g < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have hgt : evtTime r g = updateTime r m := Family.evtTime_of hk
  have hgK : g < ((epbsSystem ep V).trace r).endCut u := event_lt_endCut hgl (hgt ▸ hdu)
  have hbase : updateTime r m ≤ (Reads.atCut r y (g + 1)).time ∧
      (Reads.atCut r y (g + 1)).time ≤ u :=
    time_succ (fun e he _ => by
      rw [hk] at he; cases he; exact ⟨le_rfl, hdu⟩) (Or.inr ⟨_, hk⟩)
  have key : ∀ i, g + 1 ≤ i → i ≤ ((epbsSystem ep V).trace r).endCut u →
      updateTime r m ≤ (Reads.atCut r y i).time ∧ (Reads.atCut r y i).time ≤ u := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => hbase
    | succ j hj ih =>
      intro hju
      refine time_succ (fun e he _ => ?_) (Or.inl (ih (by omega)))
      have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
      rw [← Family.evtTime_of he]
      exact ⟨hgt ▸ Family.evtTime_le_evtTime hv (by omega) hjl,
        evtTime_le_of_lt_endCut' hv (by omega)⟩
  obtain ⟨h1, h2⟩ := key _ (Nat.succ_le_of_lt hgK) le_rfl
  exact ⟨h1, lt_of_le_of_lt h2 hud⟩

end Consensus.EpbsGoldilocks

end
