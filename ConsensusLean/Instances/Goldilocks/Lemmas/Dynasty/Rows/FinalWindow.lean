module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DutyProposal
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.FinCases

public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape Blocks
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

noncomputable abbrev HealthyQueryAt.grid {cap : Capability}
    (Q : HealthyQueryAt S A V cfg M cap) :=
  (AsChainShape.goldilocks S (fun n => (cfg.policies M n).toFGPolicy)
    (Model.pubOf Q.run.1)).skel.grid

noncomputable abbrev HealthyQueryAt.start {cap : Capability}
    (Q : HealthyQueryAt S A V cfg M cap) :=
  (WSys (AsChainShape.goldilocks S (fun n => (cfg.policies M n).toFGPolicy)) V).ready
    (goldilocksContract A (contract_coefficients S A)) Q.gst Q.run

noncomputable abbrev HealthyQueryAt.duration {cap : Capability}
    (Q : HealthyQueryAt S A V cfg M cap) :=
  (WSys (AsChainShape.goldilocks S (fun n => (cfg.policies M n).toFGPolicy)) V).cDur
    (goldilocksContract A (contract_coefficients S A)) Q.run

/-- The progress premise is the capability's own pattern recurrence through the window end. -/
theorem query_recurrence (Q : HealthyQueryAt S A V cfg M cap) :
    PatternRecurrence Q.run.2.point Q.run.2.key
      (fun s => Q.run.2.sel (.proposer s)) Q.grid
      ⟨if cap = .final then finalWindow A else Pattern.single, Q.index, 1⟩
      Q.duration Q.start Q.stop :=
  Q.progress

theorem final_query_recurrence (Q : FinalQueryAt S A V cfg M) :
    PatternRecurrence Q.run.2.point Q.run.2.key
      (fun s => Q.run.2.sel (.proposer s)) Q.grid ⟨finalWindow A, Q.index, 1⟩
      Q.duration Q.start Q.run.2.horizon := by
  have h := query_recurrence Q.toHealthyQueryAt
  rw [Q.stop_eq] at h
  exact h

theorem final_query_after_ready (Q : HealthyQueryAt S A V cfg M cap) : max Q.start 0 ≤ Q.query := by
  have hm := Q.mature
  have hd := Q.run.1.ΔAC_pos
  have hd1 : (1 : Time) ≤ Q.run.1.ΔAC := hd
  have hg := le_max_right Q.gst 0
  change max (max Q.gst 0 + 19 * Q.run.1.ΔAC + 1) 0 ≤ Q.query
  change max Q.gst 0 + ((19 + healMargin S A Q.index : Nat) : Time) * Q.run.1.ΔAC ≤ Q.query at hm
  have hx : (1 : Time) ≤ (healMargin S A Q.index : Nat) := by
    have : 1 ≤ healMargin S A Q.index := by unfold healMargin; omega
    exact_mod_cast this
  push_cast at hm
  apply max_le <;> nlinarith

theorem final_pattern_fits (Q : FinalQueryAt S A V cfg M) :
    Q.query + ((⟨finalWindow A, Q.index, 1⟩ : Recurrence).len : Time) * Q.grid.slotLen +
      Q.params.Δ ≤ Q.deadline := by
  have hspan : (finalWindow A).span = 3 * A.finalSlots := by
    simp only [Pattern.span, finalWindow, List.foldr_cons, List.foldr_nil]
    omega
  have hr := Q.reserve
  change Q.query + ((4 * ((Q.index : Nat) + 3 * A.finalSlots) + 1 + 1 : Nat) : Time) *
    Q.run.1.ΔAC ≤ Q.deadline at hr
  rw [Recurrence.len, hspan]
  change Q.query + (((Q.index : Nat) + 3 * A.finalSlots : Nat) : Time) *
    (4 * Q.run.1.ΔAC) + Q.run.1.ΔAC ≤ Q.deadline
  push_cast at hr ⊢
  nlinarith [Q.run.1.ΔAC_pos]

/-- Actual-run recurrence supplies four positive-slot duties, strictly fresh
at the query and the first within the outer index of it, with publication slack
before the actual reader cut. -/
theorem final_window_duties_within (Q : FinalQueryAt S A V cfg M) :
    ∃ start : Nat, Q.grid.slotTime start ≤ Q.query + ((Q.index : Nat) : Time) * Q.grid.slotLen ∧
      ∀ a : Fin 4,
      let s := start + a.val * A.finalSlots
      0 < s ∧ Q.query < Q.grid.slotTime s ∧
      Q.grid.slotTime s + Q.params.Δ ≤ Q.deadline ∧
      HonestReadyIn Q.run.2.point Q.run.2.key (fun s => Q.run.2.sel (.proposer s)) s
        Q.duration (Q.grid.slotTime s) Q.run.1.ΔAC := by
  have hfit := final_pattern_fits Q
  have hΔ := Q.params.toParams.hΔ
  have hD : 0 < Q.params.Δ := hΔ
  have hhor : Q.run.2.point.horizon = Q.run.2.horizon := rfl
  obtain ⟨start, hq, hend, hds⟩ := final_query_recurrence Q Q.query
    (final_query_after_ready Q.toHealthyQueryAt)
    (by linarith [Q.deadline_bounded]) (by rw [hhor]; linarith [Q.deadline_bounded])
  have hspan : (finalWindow A).span = 3 * A.finalSlots := by
    simp only [Pattern.span, finalWindow, List.foldr_cons, List.foldr_nil]
    omega
  have hslot : ∀ a : Fin 4, a.val * A.finalSlots ∈ (finalWindow A).offsets := by
    intro a
    have ha := a.isLt
    simp only [finalWindow, List.mem_cons]
    fin_cases a <;> simp
  have hmono : Monotone Q.grid.slotTime := by
    intro s t h
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) Q.grid.slotLen_pos.le
  have hstop : Q.grid.slotTime (start + (finalWindow A).span) + Q.params.Δ ≤ Q.deadline := by
    simp only [TimeGrid.slotTime, Nat.cast_add] at hend hfit ⊢
    have he : (⟨finalWindow A, Q.index, 1⟩ : Recurrence).len =
        (Q.index : Nat) + (finalWindow A).span := rfl
    rw [he] at hfit
    push_cast at hfit
    nlinarith
  refine ⟨start, hend, fun a => ?_⟩
  dsimp only
  have hoff : a.val * A.finalSlots ≤ (finalWindow A).span := by
    rw [hspan]
    exact Nat.mul_le_mul_right _ (by have := a.isLt; omega)
  have hafter := hq.trans_le (hmono (Nat.le_add_right start (a.val * A.finalSlots)))
  refine ⟨?_, hafter,
    (add_le_add_left (hmono (Nat.add_le_add_left hoff start)) _).trans hstop, ?_⟩
  · have hquery := (le_max_right Q.start 0).trans (final_query_after_ready Q.toHealthyQueryAt)
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz] at hafter
    change Q.query < (0 : Time) * Q.grid.slotLen at hafter
    simp only [zero_mul] at hafter
    exact (not_lt_of_ge hquery) hafter
  · have hh := hds _ (hslot a)
    change HonestReadyIn _ _ _ _ _ _ ((1 : Time) * Q.run.1.ΔAC) at hh
    simpa only [one_mul] using hh

/-- Actual-run recurrence supplies four positive-slot duties, strictly fresh
at the query, with publication slack before the actual reader cut. -/
theorem final_window_duties (Q : FinalQueryAt S A V cfg M) :
    ∃ start : Nat, ∀ a : Fin 4,
      let s := start + a.val * A.finalSlots
      0 < s ∧ Q.query < Q.grid.slotTime s ∧
      Q.grid.slotTime s + Q.params.Δ ≤ Q.deadline ∧
      HonestReadyIn Q.run.2.point Q.run.2.key (fun s => Q.run.2.sel (.proposer s)) s
        Q.duration (Q.grid.slotTime s) Q.run.1.ΔAC :=
  let ⟨start, _, h⟩ := final_window_duties_within Q
  ⟨start, h⟩

/-- Environmental readiness transports to the projected native history,
including the finite observation horizon of every awake observation. -/
theorem final_ready_projected (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {t : Time} (ht : t ≤ Q.run.2.horizon)
    (hr : Q.run.2.point.Ready Q.duration (Q.run.2.key y) t) :
    Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration y t := by
  refine ⟨?_, fun u hu hut => ?_⟩
  · rw [Q.mem_keys]
    rw [min_eq_left ht]
    exact hr.1
  · apply (projectedTrace_awake _ _ _ _ _ _).mpr
    apply (Simulation.nativeTrace_awake_iff _ _ _ _ _ _).mpr
    exact ⟨hr.2 u hu hut, (le_max_left 0 _).trans hu, hut.trans ht⟩

/-- A selected ready duty has a real engine tick. This supplies its engine
index only; successful AC proposal and own-block admission are separate facts. -/
theorem final_duty_tick (Q : HealthyQueryAt S A V cfg M cap)
    {s : Nat} {y : Fin (Fintype.card V)}
    (ht0 : 0 ≤ Q.grid.slotTime s)
    (ht : Q.grid.slotTime s ≤ Q.run.2.horizon)
    (hr : Q.run.2.point.Ready Q.duration (Q.run.2.key y) (Q.grid.slotTime s)) :
    ∃ i : Nat, Q.run.2.events[i]? =
      some (Model.Event.tick (Q.run.2.key y) (Q.grid.slotTime s)) := by
  apply List.mem_iff_getElem?.mp
  exact Q.valid.tick_total _ _ ht0 ht hr.1
    (hr.2 _ (by
      apply max_le ht0
      change Q.grid.slotTime s - Q.duration - 1 ≤ Q.grid.slotTime s
      change Q.grid.slotTime s - 19 * Q.run.1.ΔAC - 1 ≤ Q.grid.slotTime s
      linarith [Q.run.1.ΔAC_pos]) le_rfl)

/-- A ready selected duty in the extracted finality window returns an actual
AC proposal, not just a scheduled opportunity. -/
theorem final_duty_returns (Q : HealthyQueryAt S A V cfg M cap)
    {s : Nat} {y : Fin (Fintype.card V)} (hs : 0 < s)
    (ht : Q.grid.slotTime s ≤ Q.run.2.horizon)
    (hsel : y ∈ Q.run.2.sel (.proposer s))
    (hr : Q.run.2.point.Ready Q.duration (Q.run.2.key y) (Q.grid.slotTime s)) :
    let tr := Simulation.nativeACTrace S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn
    ∃ k l d p, tr.CallAt y k l ∧ l.call = .proposal ∧
      tr.time k = Q.params.ts s ∧
      ((goldilocksNode Q.params).proposal (tr.state y k) l.frame
        (Q.params.ts s)).2 = some (d, p) := by
  have htime : Q.grid.slotTime s = Q.params.ts s := by
    change (s : Time) * (4 * Q.run.1.ΔAC) = 4 * Q.run.1.ΔAC * (s : Time)
    ring
  have hΔ := Q.run.1.ΔAC_pos
  obtain ⟨i, he⟩ := final_duty_tick Q
    (by change 0 ≤ (s : Time) * (4 * Q.run.1.ΔAC); positivity) ht hr
  rw [htime] at he
  have hk : Q.run.2.ownKey (Q.run.2.key y) = y := Q.run.2.key.symm_apply_apply y
  have hc : 4 * Q.params.Δ ≤ Q.duration + 1 := by
    change 4 * Q.run.1.ΔAC ≤ 19 * Q.run.1.ΔAC + 1
    linarith [Q.run.1.ΔAC_pos]
  have hw : ∀ u, max 0 (Q.params.ts s - Q.duration - 1) ≤ u →
      u ≤ Q.params.ts s →
      (Simulation.nativeACTrace S (fun n => (cfg.policies M n).toFGPolicy)
        Q.run.2 Q.hn).awake (Q.run.2.ownKey (Q.run.2.key y)) u := by
    intro u hu hut
    rw [hk, Simulation.nativeACTrace_awake_iff, Simulation.nativeTrace_awake_iff]
    rw [htime] at hr ht
    exact ⟨hr.2 u hu hut, (le_max_left 0 _).trans hu, hut.trans ht⟩
  have hp := scheduled_proposal_returns S (fun n => (cfg.policies M n).toFGPolicy)
    Q.run.2 Q.hn Q.valid hs he (by rw [hk]; exact hsel) hc hw
  simpa only [hk] using hp
end Consensus.Goldilocks.Dynasty.FinalProgress
