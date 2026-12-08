module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Regular
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Tick
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The regular update tick in the run

A node's tick at `t_m + 6Δ = t_{m+1} + 2Δ` logs, as its first call, the AC tick that runs the
regular update of slot `m`; no later call of the event writes the record. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- The time of the regular update of slot `m`: `t_m + 6Δ = t_{m+1} + 2Δ`. -/
abbrev updateTime (r : (epbsSystem ep V).Run) (m : Nat) : Time := 4 * r.1.ΔAC * m + 6 * r.1.ΔAC

variable {r : (epbsSystem ep V).Run}

/-- The slot of an update time. -/
theorem slot_updateTime (L : Family.Local ep (Model.pubOf r.1)) (m : Nat) :
    (Family.params L).slot (updateTime r m) = m + 1 := by
  have hΔ := r.1.ΔAC_pos
  have h0 : 0 ≤ updateTime r m := by unfold updateTime; positivity
  have h := ProtocolBlocks.slot_eq (Family.params L) h0
  have hq : updateTime r m / (4 * (Family.params L).Δ) = (m + 1 : Nat) := by
    change (4 * r.1.ΔAC * m + 6 * r.1.ΔAC) / (4 * r.1.ΔAC) = _
    rw [show 4 * r.1.ΔAC * m + 6 * r.1.ΔAC = 2 * r.1.ΔAC + 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) by
      push_cast; ring]
    rw [Int.add_mul_ediv_left _ _ (by positivity : (4 * r.1.ΔAC) ≠ 0)]
    rw [Int.ediv_eq_zero_of_lt (by positivity) (by linarith), zero_add]
  rw [hq] at h
  exact_mod_cast h

private theorem foldl_acc {α β γ : Type} (f : β → α → β × List γ) (xs : List α) (b : β)
    (acc : List γ) :
    (xs.foldl (fun (r : β × List γ) x => let u := f r.1 x; (u.1, r.2 ++ u.2)) (b, acc)).2 =
      acc ++ (xs.foldl (fun (r : β × List γ) x => let u := f r.1 x; (u.1, r.2 ++ u.2))
        (b, [])).2 := by
  induction xs generalizing b acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.nil_append]
    rw [ih, ih (acc := (f b x).2), List.append_assoc]

private theorem foldLog_cons {α β γ : Type} (f : β → α → β × List γ) (s : β) (x : α)
    (xs : List α) :
    (CallLog.foldLog f s (x :: xs)).2 = (f s x).2 ++ (CallLog.foldLog f (f s x).1 xs).2 := by
  unfold CallLog.foldLog
  rw [List.foldl_cons]
  exact foldl_acc f xs _ _

/-- The duties at an update time: the tick first, then duties that neither tick nor receive at
another time. -/
private theorem duties_update (m : Nat) :
    ∃ rest, (protoOf (epbsFamily ep) r.1).duties (updateTime r m) = .tick (updateTime r m) :: rest ∧
      ∀ d ∈ rest, (∀ t, d ≠ .tick t) ∧ ∀ t, d = .receive t → t = updateTime r m := by
  classical
  let d := updateTime r m
  change ∃ rest, [Duty.tick d] ++
      (if d > 0 ∧ d % (4 * r.1.ΔAC) = 0 then [Duty.propose (d / (4 * r.1.ΔAC)).toNat] else []) ++
      (if d % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then [Duty.offer ((d / (4 * r.1.ΔAC)).toNat + 1)]
        else []) ++ [.receive d, .release, .attest, .retry] = .tick d :: rest ∧ _
  have nt : ∀ e : Duty, (∀ t, e ≠ .receive t) → ∀ t, e = .receive t → t = d :=
    fun e h t he => absurd he (h t)
  refine ⟨_, rfl, ?_⟩
  intro e he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · split at he
      · obtain rfl := List.mem_singleton.mp he
        exact ⟨fun _ h => Duty.noConfusion h, nt _ fun _ h => Duty.noConfusion h⟩
      · cases he
    · split at he
      · obtain rfl := List.mem_singleton.mp he
        exact ⟨fun _ h => Duty.noConfusion h, nt _ fun _ h => Duty.noConfusion h⟩
      · cases he
  · rcases List.mem_cons.mp he with rfl | he
    · exact ⟨fun _ h => Duty.noConfusion h, fun _ h => (Duty.receive.inj h).symm⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨fun _ h => Duty.noConfusion h, nt _ fun _ h => Duty.noConfusion h⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨fun _ h => Duty.noConfusion h, nt _ fun _ h => Duty.noConfusion h⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨fun _ h => Duty.noConfusion h, nt _ fun _ h => Duty.noConfusion h⟩
    · cases he

variable (r) in
/-- **The update tick's first logged call reads the slot-`m` HEADs of the pre-tick pool.** Its
pre-state is the node's AC state at the cut, and it consumes every HEAD of slot `m`. -/
theorem tick_consumes (hv : (epbsSystem ep V).Valid r) {y : V} {k m : Nat}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m)))
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m)) :
    ∃ e, (eventLog r y k)[0]? = some e ∧ e.acPre.heads = (Reads.atCut r y k).node.ac.heads ∧
      e.acPre.envelopes = (Reads.atCut r y k).node.ac.envelopes ∧
      (∀ a : HeadVote (Fintype.card V), a.slot = m → Consumes e (evtTime r k) (.head a)) ∧
      ∀ P : Envelope (Fintype.card V),
        (∃ B ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, P.Binds B id) →
        Consumes e (evtTime r k) (.envelope P) := by
  classical
  let P := protoOf (epbsFamily ep) r.1
  let d := updateTime r m
  let nd := r.2.stateBefore k y
  let start : Model.Node P := ⟨P.clock nd.st d (mempool r.2.inbox y d), nd.seen⟩
  let L : Family.Local ep (pubOf r.1) := start.st
  have hmem : Event.tick y d ∈ r.2.events := List.mem_of_getElem? hk
  have hawake : r.1.awake y d = true := hv.tick_awake y d hmem
  have hsel : r.2.ownKey y ∈ r.2.sel (P.role (.tick d)) := by
    change r.2.ownKey y ∈ r.2.sel .localDuty
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  obtain ⟨rest, hds, -⟩ := duties_update (r := r) m
  let sp := Family.params L
  let A' := eraseState L.node.ac
  let Φ' := eraseFrame (Goldilocks.Node.frame L.node)
  have hΔ : 0 < sp.Δ := r.1.ΔAC_pos
  have hslot : sp.slot d = m + 1 := slot_updateTime L m
  have ht : d = sp.ts (sp.slot d) + 2 * sp.Δ := by
    rw [hslot]
    change 4 * r.1.ΔAC * m + 6 * r.1.ΔAC = 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC
    push_cast; ring
  have hj' : AC.joined sp A' d := hjoin
  obtain ⟨⟨pre, htal⟩, -⟩ := AC.tick_update (Φ := Φ') L.key hj' hΔ ht (by rw [hslot]; omega)
  rw [hslot, Nat.add_sub_cancel] at htal
  let r0 := Goldilocks.Node.acCall L.key L.node d .tick
  let e0 : LogEntry (Family.params L) := ⟨.duty (.tick d), r0.2, L.node.ac, r0.1.ac⟩
  have hlog : ∃ tail, eventLog r y k = e0 :: tail := by
    have h1 : eventLog r y k = (CallLog.tickLog r.2 nd y d).2 := by
      unfold eventLog
      rw [hk]
      simp
      rfl
    rw [h1]
    unfold CallLog.tickLog
    simp only [hawake, ↓reduceIte]
    unfold CallLog.runDutiesLog
    rw (config := {transparency := .default}) [hds, foldLog_cons]
    unfold CallLog.dutyStepLog
    rw [ite_eq_left hsel]
    exact ⟨_, rfl⟩
  obtain ⟨tail, htail⟩ := hlog
  rw [htail]
  have hjk : AC.joined sp e0.acPre (evtTime r k) := by
    rw [show evtTime r k = d by simp only [evtTime, Model.Run.cutTime, hk]; rfl]
    exact hj'
  have hrow : AC.regularTally Φ' A' d m ∈
      e0.acPost.tallies.take (e0.acPost.tallies.length - e0.acPre.tallies.length) := by
    change AC.regularTally Φ' A' d m ∈ (AC.tick sp A' Φ' d L.key).1.tallies.take
      ((AC.tick sp A' Φ' d L.key).1.tallies.length - A'.tallies.length)
    rw [htal]
    simp only [List.length_append, List.length_cons]
    rw [show pre.length + (A'.tallies.length + 1) - A'.tallies.length = pre.length + 1 by omega]
    exact List.mem_iff_getElem.mpr ⟨pre.length, by simp, by simp⟩
  refine ⟨e0, rfl, by rfl, by rfl, fun a ha => ⟨_, rfl, hjk, Or.inl ⟨_, hrow, ?_⟩⟩,
    fun P hP => ⟨_, rfl, hjk, Or.inl (List.ne_nil_of_mem hrow), hP⟩⟩
  rw [AC.regularTally_slot, ha]

variable (r) in
/-- **The update tick runs the regular update of slot `m` on the pre-tick state.** Its result
is a slotted confirmation of `y` at the tick, and if not vetoed it is below the record after
the tick. -/
theorem tick_regular (hv : (epbsSystem ep V).Valid r) {y : V} {k m : Nat}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m)))
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m)) {c : Node}
    (hc : Confirmation.getConfirmation (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node))
      m (AC.regularView (eraseState (Reads.atCut r y k).node.ac)
        (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) m) = some c) :
    (∃ p, SlottedConfirmation r y k p m c) ∧
      (¬ AC.veto (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
          (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) (updateTime r m) c →
        RunExtends r c (Reads.atCut r y (k + 1)).node.ac.latestConfirmed) := by
  classical
  let P := protoOf (epbsFamily ep) r.1
  let d := updateTime r m
  let nd := r.2.stateBefore k y
  let start : Model.Node P := ⟨P.clock nd.st d (mempool r.2.inbox y d), nd.seen⟩
  let L : Family.Local ep (Model.pubOf r.1) := start.st
  have hmem : Event.tick y d ∈ r.2.events := List.mem_of_getElem? hk
  have hawake : r.1.awake y d = true := hv.tick_awake y d hmem
  have hsel : r.2.ownKey y ∈ r.2.sel (P.role (.tick d)) := by
    change r.2.ownKey y ∈ r.2.sel .localDuty
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  obtain ⟨rest, hds, hrest⟩ := duties_update (r := r) m
  let sp := Family.params L
  let A' := eraseState L.node.ac
  let Φ' := eraseFrame (Goldilocks.Node.frame L.node)
  have hΔ : 0 < sp.Δ := r.1.ΔAC_pos
  have hslot : sp.slot d = m + 1 := slot_updateTime L m
  have ht : d = sp.ts (sp.slot d) + 2 * sp.Δ := by
    rw [hslot]
    change 4 * r.1.ΔAC * m + 6 * r.1.ΔAC = 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC
    push_cast; ring
  have hj' : AC.joined sp A' d := hjoin
  obtain ⟨⟨pre, htal⟩, hlat⟩ := AC.tick_update (Φ := Φ') L.key hj' hΔ ht (by rw [hslot]; omega)
  rw [hslot, Nat.add_sub_cancel] at htal hlat
  have hc' : Confirmation.getConfirmation Φ' m (AC.regularView A' Φ' m) = some c := by
    rw [AC.regularView_eq] at hc ⊢
    exact hc
  refine ⟨?_, fun hveto => ?_⟩
  · -- the tick's AC call is the event's first logged call
    let r0 := Goldilocks.Node.acCall L.key L.node d .tick
    let e0 : LogEntry (Family.params L) := ⟨.duty (.tick d), r0.2, L.node.ac, r0.1.ac⟩
    have hlog : ∃ tail, eventLog r y k = e0 :: tail := by
      have h1 : eventLog r y k = (CallLog.tickLog r.2 nd y d).2 := by
        unfold eventLog
        rw [hk]
        simp
        rfl
      rw [h1]
      unfold CallLog.tickLog
      simp only [hawake, ↓reduceIte]
      unfold CallLog.runDutiesLog
      rw (config := {transparency := .default}) [hds, foldLog_cons]
      unfold CallLog.dutyStepLog
      rw [ite_eq_left hsel]
      exact ⟨_, rfl⟩
    obtain ⟨tail, htail⟩ := hlog
    have hentry : ∃ e, (eventLog r y k)[0]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧
        ∃ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
          q.kind = .regular ∧ q.slot = m ∧
            Confirmation.getConfirmation q.frame q.slot q.heads = some c := by
      rw [htail]
      refine ⟨e0, rfl, _, rfl, AC.regularTally Φ' A' d m, ?_, AC.regularTally_kind _,
        AC.regularTally_slot _, ?_⟩
      · change AC.regularTally Φ' A' d m ∈ (AC.tick sp A' Φ' d L.key).1.tallies.take
          ((AC.tick sp A' Φ' d L.key).1.tallies.length - A'.tallies.length)
        rw [htal]
        simp only [List.length_append, List.length_cons]
        rw [show pre.length + (A'.tallies.length + 1) - A'.tallies.length = pre.length + 1 by omega]
        exact List.mem_iff_getElem.mpr ⟨pre.length, by simp, by simp⟩
      · rw [AC.regularTally_frame, AC.regularTally_slot, AC.regularTally_heads]
        exact hc'
    obtain ⟨e, he, ℓ, hℓ, q, hq, hkq, hsq, hx⟩ := hentry
    exact ⟨0, SlottedConfirmation.of_regular he hℓ hq hkq hsq hx⟩
  · -- the record after the event is the regular update's record
    let X := (AC.regular sp A' Φ' d m).latestConfirmed
    let Q : Family.Local ep (pubOf r.1) → Prop := fun st => Family.stamp st = (X, d)
    have hlate : ∀ st, Q st → Family.LateAt st := by
      intro st hst
      have htime : st.time = d := by
        have h2 := congrArg Prod.snd ((Family.stamp_def st).symm.trans hst)
        exact h2
      refine (Family.lateAt_iff st).mpr ?_
      rw [htime]
      exact ht.symm.le
    have hstate : Reads.atCut r y (k + 1) = (r.2.tick nd y d).1.st := by
      change (r.2.stateBefore (k + 1) y).st = _
      rw [r.2.stateBefore_succ hk]
      simp only [Run.step, Function.update_self]
      rfl
    have hrec : ∀ (s : Family.Local ep (pubOf r.1)) o hs, Q s → Q (P.recordOwn s o hs) :=
      fun s o hs h => (Family.stamp_recordOwn s (hlate s h) o hs).trans h
    have hmid : Q (r.2.dutyStep y start (.tick d)).1.st := by
      rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_left hsel]
      apply releaseAll_invariant Q _ _ _ _ (fun s o hs _ h => hrec s o hs h)
      change Family.stamp (Family.act L (.tick d)).1 = (X, d)
      rw [Family.stamp_def]
      exact Prod.ext hlat rfl
    have hfin : Q (r.2.tick nd y d).1.st := by
      rw (config := {transparency := .default}) [r.2.tick_of_awake nd y d hawake]
      apply releaseAll_invariant Q _ _ _ _ (fun s o hs _ h => hrec s o hs h)
      rw (config := {transparency := .default}) [hds, r.2.runDuties_cons]
      refine r.2.runDuties_invariant Q y rest _ ?_ (fun s o hs _ h => hrec s o hs h) hmid
      intro s e he h
      have ht' : s.time = d := congrArg Prod.snd ((Family.stamp_def s).symm.trans h)
      exact (Family.stamp_act s (hlate s h) e (hrest e he).1
        (fun t he' => ((hrest e he).2 t he').trans ht'.symm)).trans h
    have hX : (Reads.atCut r y (k + 1)).node.ac.latestConfirmed = X := by
      rw [hstate]
      exact congrArg Prod.fst ((Family.stamp_def _).symm.trans hfin)
    rw [hX]
    have hrecd : Extends Φ' c X := AC.regular_records hc' hveto
    have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
    have hcut : HonestCut r y k := by
      refine ⟨hkl.le, fun hf => hv.honest_only _ hmem (r.2.faultyAt_mono ?_ hf)⟩
      have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
      have h1 := hl.cutTime_mono k (k + 1) (Nat.le_succ k) hkl
      have h2 : r.2.cutTime (k + 1) = d := by simp only [Model.Run.cutTime, hk]; rfl
      exact h1.trans h2.le
    obtain ⟨-, -, hFm, -, -⟩ := Family.frame_wellFormed_atCut r y k
    exact ⟨_, frame_honest hv hcut _ hFm,
      extends_mono (Ψ := ⟨HonestBlocks r, _, ∅⟩) (frame_honest hv hcut) hrecd⟩


end Consensus.EpbsGoldilocks

end
