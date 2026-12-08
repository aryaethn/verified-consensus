module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Sleepy
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Growing
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedReader
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Dynasty.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

open Classical in
private noncomputable def lastOwn (v : V) (i : Nat) : Nat :=
  Nat.findGreatest (fun q => q = 0 ∨ ∃ e, rho.events[q - 1]? = some e ∧ e.node = v) i

open Classical in
private theorem lastOwn_spec (v : V) (i : Nat) :
    lastOwn S epochOf rho v i ≤ i ∧ (lastOwn S epochOf rho v i = 0 ∨
      ∃ e, rho.events[lastOwn S epochOf rho v i - 1]? = some e ∧ e.node = v) := by
  unfold lastOwn
  exact ⟨Nat.findGreatest_le i, Nat.findGreatest_spec
    (P := fun q => q = 0 ∨ ∃ e, rho.events[q - 1]? = some e ∧ e.node = v)
    (m := 0) (Nat.zero_le i) (Or.inl rfl)⟩

open Classical in
private theorem lastOwn_mono (v : V) {i j : Nat} (hij : i ≤ j) :
    lastOwn S epochOf rho v i ≤ lastOwn S epochOf rho v j := by
  unfold lastOwn
  exact Nat.findGreatest_mono_right _ hij

open Classical in
private theorem stateAt_lastOwn (v : V) (i : Nat) :
    stateAt S epochOf rho hn v i = stateAt S epochOf rho hn v (lastOwn S epochOf rho v i) := by
  have hq := (lastOwn_spec S epochOf rho v i).1
  suffices h : ∀ m, lastOwn S epochOf rho v i ≤ m → m ≤ i →
      stateAt S epochOf rho hn v m = stateAt S epochOf rho hn v (lastOwn S epochOf rho v i) from
    h i hq le_rfl
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ m hm ih =>
    intro hmi
    have hnot := Nat.findGreatest_is_greatest (P := fun q => q = 0 ∨
      ∃ e, rho.events[q - 1]? = some e ∧ e.node = v) (Nat.lt_succ_of_le hm) hmi
    simp only [not_or, not_exists, not_and] at hnot
    cases he : rho.events[m]? with
    | none =>
      simpa only [stateAt, Model.Run.stateBefore, List.take_add_one, he,
        Option.toList_none, List.append_nil] using ih (by omega)
    | some e =>
      have hnv := hnot.2 e he
      have hs : rho.step (rho.stateBefore m) e v = rho.stateBefore m v := by
        cases e <;> simp only [Model.Event.node] at hnv <;>
          simp only [Model.Run.step, Function.update_of_ne (Ne.symm hnv)]
      simpa only [stateAt, rho.stateBefore_succ he, hs] using ih (by omega)

private theorem time_before_boundary (hv : rho.ExecutionValid) {i : Nat}
    (hi : i ≤ rho.events.length) {k : Nat} (hk : k < nativeCutMap S epochOf rho hn i) :
    (nativeTrace S epochOf rho hn).time k ≤ rho.cutTime i := by
  rw [nativeCutMap_eq] at hk
  obtain ⟨e, he, hei, hidx, hp⟩ := nativeAddress_origin S epochOf rho hn
    (List.getElem?_eq_getElem hk)
  have hg := List.getElem?_eq_getElem hp
  have ht := nativeTrace_at S epochOf rho hn he hg
  rw [hidx, ht.2.1, timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hg)]
  cases i with
  | zero => omega
  | succ i =>
    have hi' := List.getElem?_eq_getElem (show i < rho.events.length by omega)
    simp only [Model.Run.cutTime, hi']
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hei) with hlt | heq
    · exact (Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt
        rho hv he hi' hlt).elim le_of_lt (fun h => h.1.le)
    · rw [heq, hi'] at he
      exact (congrArg Model.Event.time (Option.some.inj he)).ge

private theorem time_at_boundary (hv : rho.ExecutionValid) {i : Nat}
    (hi : i ≤ rho.events.length) :
    rho.cutTime i ≤ (nativeTrace S epochOf rho hn).time (nativeCutMap S epochOf rho hn i) := by
  cases hc : (nativeTrace S epochOf rho hn).label (nativeCutMap S epochOf rho hn i) with
  | none =>
    rw [nativeTrace_time_none S epochOf rho hn hc]
    have hb := ((Model.sysOf_laws schema
      (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) V).trace ⟨E, rho⟩
          hv).cutTime_le_horizon i hi
    exact hb.trans (le_add_of_nonneg_right (by decide))
  | some c =>
    obtain ⟨a, j, e, he, hg, hk, _⟩ := nativeTrace_origin S epochOf rho hn hc
    have hia : i ≤ a := by
      by_contra! h
      have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
      rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he] at hm
      have hj := (List.getElem?_eq_some_iff.mp hg).1
      omega
    have ht := nativeTrace_at S epochOf rho hn he hg
    rw [hk, ht.2.1, timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hg)]
    cases i with
    | zero => exact (hv.in_horizon _ (List.mem_of_getElem? he)).1
    | succ i =>
      have hi' := List.getElem?_eq_getElem (show i < rho.events.length by omega)
      simp only [Model.Run.cutTime, hi']
      exact (Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt
        rho hv hi' he (by omega)).elim le_of_lt (fun h => h.1.le)

/-- An engine boundary never exposes the middle of a native top-level group. -/
theorem projectedTrace_engine_boundary (y : Fin (Fintype.card V)) (i : Nat) :
    Regimes.Boundary (projectedTrace S epochOf rho hn) y (nativeCutMap S epochOf rho hn i) := by
  rintro ⟨c, hc⟩
  have hl := hc.2
  rw [projectedTrace_label] at hl
  obtain ⟨a, j, e, he, hg, hk, _⟩ := nativeTrace_origin S epochOf rho hn hl
  have hai : i ≤ a := by
    by_contra! h
    have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
    rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he] at hm
    have hj := (List.getElem?_eq_some_iff.mp hg).1
    omega
  have hm := nativeCutMap_mono S epochOf rho hn hai
  have hj : j = 0 := by omega
  rw [projectedTrace_pos, hk, (nativeTrace_at S epochOf rho hn he hg).2.2.2.1, hj,
    nativeSegmentStart_zero]

private theorem native_engine_read_point_lastOwn (hv : rho.ExecutionValid) {v : V} {i : Nat}
    (hi : i ≤ rho.events.length) :
    let q := lastOwn S epochOf rho v i
    Regimes.ReadPoint (projectedTrace S epochOf rho hn)
        (nativeCutMap S epochOf rho hn q) (stateAt S epochOf rho hn v i).envelope.now ∧
      Regimes.Boundary (projectedTrace S epochOf rho hn) (rho.ownKey v)
        (nativeCutMap S epochOf rho hn q) ∧
      (projectedTrace S epochOf rho hn).state (rho.ownKey v) (nativeCutMap S epochOf rho hn q) =
        project (stateAt S epochOf rho hn v i).node ∧
      ∀ g : Out, (chainTrace rho).read g v i =
        outOf ((projectedTrace S epochOf rho hn).state (rho.ownKey v)
          (nativeCutMap S epochOf rho hn q)) (stateAt S epochOf rho hn v i).envelope.now g := by
  intro q
  have hq := (lastOwn_spec S epochOf rho v i).1
  have hs := stateAt_lastOwn S epochOf rho hn v i
  have ht : rho.cutTime q = (stateAt S epochOf rho hn v i).envelope.now := by
    rw [hs]
    have hspec := (lastOwn_spec S epochOf rho v i).2
    change rho.cutTime q = (stateAt S epochOf rho hn v q).envelope.now
    change q = 0 ∨ ∃ e, rho.events[q - 1]? = some e ∧ e.node = v at hspec
    generalize q = r at hspec ⊢
    cases r with
    | zero => rfl
    | succ k =>
      obtain ⟨e, he, hev⟩ := hspec.resolve_left (by omega)
      simp only [Nat.add_sub_cancel] at he
      rw [now_after_local_event S epochOf rho hn hv he hev]
      simp only [Model.Run.cutTime, he]
  have hstate : (projectedTrace S epochOf rho hn).state (rho.ownKey v)
      (nativeCutMap S epochOf rho hn q) = project (stateAt S epochOf rho hn v i).node := by
    rw [projectedTrace_state_boundary, Model.Run.ownKey, rho.key.apply_symm_apply, hs]
  refine ⟨⟨?_, ?_⟩, projectedTrace_engine_boundary S epochOf rho hn _ q, hstate, ?_⟩
  · intro k hk
    rw [projectedTrace_time, ← ht]
    exact time_before_boundary S epochOf rho hn hv (hq.trans hi) hk
  · rw [projectedTrace_time, ← ht]
    exact time_at_boundary S epochOf rho hn hv (hq.trans hi)
  · intro g
    rw [hstate, read_eq_out S epochOf rho hn, project_eq]
    rfl

/-- Native engine reads are observed after the reader's last own event, at
its stored clock, not after unrelated events at a later clock. -/
theorem native_engine_read_point (hv : rho.ExecutionValid) {v : V} {i : Nat}
    (hi : i ≤ rho.events.length) :
    ∃ q ≤ i, Regimes.ReadPoint (projectedTrace S epochOf rho hn)
        (nativeCutMap S epochOf rho hn q) (stateAt S epochOf rho hn v i).envelope.now ∧
      Regimes.Boundary (projectedTrace S epochOf rho hn) (rho.ownKey v)
        (nativeCutMap S epochOf rho hn q) ∧
      (projectedTrace S epochOf rho hn).state (rho.ownKey v) (nativeCutMap S epochOf rho hn q) =
        project (stateAt S epochOf rho hn v i).node ∧
      ∀ g : Out, (chainTrace rho).read g v i =
        outOf ((projectedTrace S epochOf rho hn).state (rho.ownKey v)
          (nativeCutMap S epochOf rho hn q)) (stateAt S epochOf rho hn v i).envelope.now g :=
  ⟨_, (lastOwn_spec S epochOf rho v i).1, native_engine_read_point_lastOwn S epochOf rho hn hv hi⟩

/-- At the end of an observation time, all native micro-cuts through that
time have executed, and the next cut is a top-level boundary. -/
theorem projectedTrace_endCut_read_point (hv : rho.ExecutionValid) {t : Time}
    (ht : 0 ≤ t) (hth : t ≤ rho.horizon) (y : Fin (Fintype.card V)) :
    Regimes.CutAfter (projectedTrace S epochOf rho hn)
        (nativeCutMap S epochOf rho hn ((chainTrace rho).endCut t)) t ∧
      Regimes.Boundary (projectedTrace S epochOf rho hn) y
        (nativeCutMap S epochOf rho hn ((chainTrace rho).endCut t)) := by
  classical
  let n := (chainTrace rho).endCut t
  have hnle : n ≤ rho.events.length := Nat.findGreatest_le _
  have hnTime : rho.cutTime n ≤ t :=
    Nat.findGreatest_spec (P := fun i => rho.cutTime i ≤ t)
      (Nat.zero_le _) (by simpa only [Model.Run.cutTime] using ht)
  refine ⟨⟨?_, ?_⟩, projectedTrace_engine_boundary S epochOf rho hn y n⟩
  · intro k hk
    rw [projectedTrace_time]
    exact (time_before_boundary S epochOf rho hn hv hnle hk).trans hnTime
  · rw [projectedTrace_time]
    cases hc : (nativeTrace S epochOf rho hn).label (nativeCutMap S epochOf rho hn n) with
    | none =>
      rw [nativeTrace_time_none S epochOf rho hn hc]
      exact hth.trans_lt (lt_add_of_pos_right _ (by decide))
    | some c =>
      obtain ⟨a, j, e, he, hg, hk, _⟩ := nativeTrace_origin S epochOf rho hn hc
      have hna : n ≤ a := by
        by_contra! h
        have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
        rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he] at hm
        have hj := (List.getElem?_eq_some_iff.mp hg).1
        omega
      rw [hk, (nativeTrace_at S epochOf rho hn he hg).2.1,
        timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hg)]
      by_contra! het
      have hbound : a + 1 ≤ n := Nat.le_findGreatest
        (show a + 1 ≤ rho.events.length by
          have := (List.getElem?_eq_some_iff.mp he).1
          omega)
        (show rho.cutTime (a + 1) ≤ t by simpa only [Model.Run.cutTime, he] using het)
      omega

private theorem native_engine_ready_read_point_lastOwn (hv : rho.ExecutionValid) {v : V} {i : Nat}
    (hi : i ≤ rho.events.length) {c : Time} (hc : 0 ≤ c)
    (hr : rho.point.Ready (c + 1) v (rho.cutTime i)) :
    let q := lastOwn S epochOf rho v i
    Regimes.ReadPoint (projectedTrace S epochOf rho hn)
        (nativeCutMap S epochOf rho hn q) (stateAt S epochOf rho hn v i).envelope.now ∧
      Regimes.Boundary (projectedTrace S epochOf rho hn) (rho.ownKey v)
        (nativeCutMap S epochOf rho hn q) ∧
      0 ≤ (stateAt S epochOf rho hn v i).envelope.now ∧
      (stateAt S epochOf rho hn v i).envelope.now ≤ rho.horizon ∧
      Regimes.Growing.ReadyAt (projectedTrace S epochOf rho hn)
        (fun t => {y | rho.key y ∉ rho.faultyAt t}) c (rho.ownKey v)
        (stateAt S epochOf rho hn v i).envelope.now ∧
      ∀ g : Out, (chainTrace rho).read g v i =
        outOf ((projectedTrace S epochOf rho hn).state (rho.ownKey v)
          (nativeCutMap S epochOf rho hn q)) (stateAt S epochOf rho hn v i).envelope.now g := by
  intro q
  obtain ⟨hrp, hb, _, hread⟩ := native_engine_read_point_lastOwn S epochOf rho hn hv hi
  obtain ⟨ht0, hti⟩ := now_bounds_cut S epochOf rho hn hv v hi
  have hih := ((Model.sysOf_laws schema
    (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) V).trace ⟨E, rho⟩
      hv).cutTime_le_horizon i hi
  have hth : (stateAt S epochOf rho hn v i).envelope.now ≤ rho.horizon := hti.trans hih
  have hready := ready_at_stored_now S epochOf rho hn hv hi hc hr
  refine ⟨hrp, hb, ht0, hth, ⟨?_, ?_⟩, hread⟩
  · change rho.key (rho.ownKey v) ∉ rho.faultyAt _
    rw [Model.Run.ownKey, rho.key.apply_symm_apply]
    exact hready.1
  · intro τ hlo hhi
    rw [projectedTrace_awake, nativeTrace_awake_iff]
    rw [Model.Run.ownKey, rho.key.apply_symm_apply]
    exact ⟨hready.2 τ hlo hhi, (le_max_left _ _).trans hlo, hhi.trans hth⟩

/-- The native reader retains the stock one-unit readiness slack at an
arbitrary engine cut, while interpreting every output on the native state. -/
theorem native_engine_ready_read_point (hv : rho.ExecutionValid) {v : V} {i : Nat}
    (hi : i ≤ rho.events.length) {c : Time} (hc : 0 ≤ c)
    (hr : rho.point.Ready (c + 1) v (rho.cutTime i)) :
    ∃ q ≤ i, Regimes.ReadPoint (projectedTrace S epochOf rho hn)
        (nativeCutMap S epochOf rho hn q) (stateAt S epochOf rho hn v i).envelope.now ∧
      Regimes.Boundary (projectedTrace S epochOf rho hn) (rho.ownKey v)
        (nativeCutMap S epochOf rho hn q) ∧
      0 ≤ (stateAt S epochOf rho hn v i).envelope.now ∧
      (stateAt S epochOf rho hn v i).envelope.now ≤ rho.horizon ∧
      Regimes.Growing.ReadyAt (projectedTrace S epochOf rho hn)
        (fun t => {y | rho.key y ∉ rho.faultyAt t}) c (rho.ownKey v)
        (stateAt S epochOf rho hn v i).envelope.now ∧
      ∀ g : Out, (chainTrace rho).read g v i =
        outOf ((projectedTrace S epochOf rho hn).state (rho.ownKey v)
          (nativeCutMap S epochOf rho hn q)) (stateAt S epochOf rho hn v i).envelope.now g :=
  ⟨_, (lastOwn_spec S epochOf rho v i).1,
    native_engine_ready_read_point_lastOwn S epochOf rho hn hv hi hc hr⟩

/-- Two ready engine reads of one reader at cuts `i ≤ j` are observed at native
read points in the same order, so cut-indexed native monotonicity applies. -/
theorem native_engine_ready_read_points_mono (hv : rho.ExecutionValid) {v : V} {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ rho.events.length) {c : Time} (hc : 0 ≤ c)
    (hri : rho.point.Ready (c + 1) v (rho.cutTime i))
    (hrj : rho.point.Ready (c + 1) v (rho.cutTime j)) :
    ∃ qi qj, qi ≤ qj ∧
      (Regimes.ReadPoint (projectedTrace S epochOf rho hn)
          (nativeCutMap S epochOf rho hn qi) (stateAt S epochOf rho hn v i).envelope.now ∧
        Regimes.Boundary (projectedTrace S epochOf rho hn) (rho.ownKey v)
          (nativeCutMap S epochOf rho hn qi) ∧
        0 ≤ (stateAt S epochOf rho hn v i).envelope.now ∧
        (stateAt S epochOf rho hn v i).envelope.now ≤ rho.horizon ∧
        Regimes.Growing.ReadyAt (projectedTrace S epochOf rho hn)
          (fun t => {y | rho.key y ∉ rho.faultyAt t}) c (rho.ownKey v)
          (stateAt S epochOf rho hn v i).envelope.now ∧
        ∀ g : Out, (chainTrace rho).read g v i =
          outOf ((projectedTrace S epochOf rho hn).state (rho.ownKey v)
            (nativeCutMap S epochOf rho hn qi)) (stateAt S epochOf rho hn v i).envelope.now g) ∧
      (Regimes.ReadPoint (projectedTrace S epochOf rho hn)
          (nativeCutMap S epochOf rho hn qj) (stateAt S epochOf rho hn v j).envelope.now ∧
        Regimes.Boundary (projectedTrace S epochOf rho hn) (rho.ownKey v)
          (nativeCutMap S epochOf rho hn qj) ∧
        0 ≤ (stateAt S epochOf rho hn v j).envelope.now ∧
        (stateAt S epochOf rho hn v j).envelope.now ≤ rho.horizon ∧
        Regimes.Growing.ReadyAt (projectedTrace S epochOf rho hn)
          (fun t => {y | rho.key y ∉ rho.faultyAt t}) c (rho.ownKey v)
          (stateAt S epochOf rho hn v j).envelope.now ∧
        ∀ g : Out, (chainTrace rho).read g v j =
          outOf ((projectedTrace S epochOf rho hn).state (rho.ownKey v)
            (nativeCutMap S epochOf rho hn qj)) (stateAt S epochOf rho hn v j).envelope.now g) :=
  ⟨_, _, lastOwn_mono S epochOf rho v hij,
    native_engine_ready_read_point_lastOwn S epochOf rho hn hv (hij.trans hj) hc hri,
    native_engine_ready_read_point_lastOwn S epochOf rho hn hv hj hc hrj⟩

/-- A ready end-of-time reader has clock exactly equal to the observation
time, so its native engine output uses the strict end-cut read point. -/
theorem native_ready_endCut_read_point (hv : rho.ExecutionValid) {v : V}
    {c t : Time} (hc : 0 ≤ c) (ht : 0 ≤ t) (hth : t ≤ rho.horizon)
    (hr : rho.point.Ready c v t) :
    let n := (chainTrace rho).endCut t
    Regimes.CutAfter (projectedTrace S epochOf rho hn) (nativeCutMap S epochOf rho hn n) t ∧
      Regimes.Boundary (projectedTrace S epochOf rho hn) (rho.ownKey v)
        (nativeCutMap S epochOf rho hn n) ∧
      (stateAt S epochOf rho hn v n).envelope.now = t ∧
      ∀ g : Out, (chainTrace rho).read g v n =
        outOf ((projectedTrace S epochOf rho hn).state (rho.ownKey v)
          (nativeCutMap S epochOf rho hn n)) t g := by
  classical
  let n := (chainTrace rho).endCut t
  have hnle : n ≤ rho.events.length := Nat.findGreatest_le _
  have hnTime : rho.cutTime n ≤ t :=
    Nat.findGreatest_spec (P := fun i => rho.cutTime i ≤ t)
      (Nat.zero_le _) (by simpa only [Model.Run.cutTime] using ht)
  have hw : E.awake v t = true := hr.2 t
    (max_le ht (by linarith)) le_rfl
  obtain ⟨i, he⟩ := List.mem_iff_getElem?.mp (hv.tick_total v t ht hth hr.1 hw)
  have hin : i + 1 ≤ n := Nat.le_findGreatest
    (show i + 1 ≤ rho.events.length by
      have := (List.getElem?_eq_some_iff.mp he).1
      omega)
    (show rho.cutTime (i + 1) ≤ t by simp only [Model.Run.cutTime, he, Model.Event.time]; rfl)
  have hclock : (stateAt S epochOf rho hn v n).envelope.now = t := by
    apply le_antisymm ((now_bounds_cut S epochOf rho hn hv v hnle).2.trans hnTime)
    have hm := now_mono S epochOf rho hn hv v hin
    dsimp only at hm
    rw [now_after_local_event S epochOf rho hn hv (v := v) he rfl] at hm
    exact hm
  obtain ⟨hcut, hb⟩ := projectedTrace_endCut_read_point S epochOf rho hn hv ht hth (rho.ownKey v)
  refine ⟨hcut, hb, hclock, ?_⟩
  intro g
  rw [projectedTrace_state_boundary, Model.Run.ownKey, rho.key.apply_symm_apply,
    read_eq_out S epochOf rho hn, hclock, project_eq]
  rfl

end Consensus.Goldilocks.Dynasty
end
