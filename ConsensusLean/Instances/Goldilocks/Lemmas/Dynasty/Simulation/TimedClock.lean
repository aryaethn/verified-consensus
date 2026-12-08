module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Clock
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem clock_of_between (v : V) (t : Time) (j : Nat)
    (hj : rho.events[j]? = some (.tick v t) ∨ rho.events[j]? = some (.restart v t)) :
    ∀ i, j < i → (∀ k, j < k → k < i → ∀ e, rho.events[k]? = some e → e.time = t) →
      lastClock S epochOf rho v i = t
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | i + 1, hji, hb => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hji with hji | rfl
    · have ih := clock_of_between v t j hj i hji (fun k h1 h2 => hb k h1 (by omega))
      rw [lastClock_succ]
      cases he : rho.events[i]? with
      | none => exact ih
      | some e =>
        have ht := hb i hji (Nat.lt_succ_self i) e he
        cases e <;> simp only [Model.Event.time] at ht <;>
          simp only [ht, ih, ite_self]
    · rcases hj with hj | hj <;> simp [lastClock_succ, hj]

/-- A valid delivery runs after the receiver's tick at the same time. This uses
only the schedule, not an FG replay or the registry's quorum predicate. -/
theorem lastClock_of_deliver (hv : rho.ExecutionValid) (v : V) {i : Nat}
    {o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
        {t : Time}
    (he : rho.events[i]? = some (.deliver v o t)) : lastClock S epochOf rho v i = t := by
  have hm := List.mem_of_getElem? he
  have hh := hv.honest_only _ hm
  have ht := hv.in_horizon _ hm
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp
    (hv.tick_total v t ht.1 ht.2 hh (hv.deliver_awake v o t hm))
  have hji : j < i := by
    rcases lt_trichotomy j i with h | rfl | h
    · exact h
    · rw [he] at hj; cases hj
    · have := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv he hj h
      simp [Model.Event.keyLe, Model.Event.time, Model.Event.phase] at this
  apply clock_of_between S epochOf rho v t j (Or.inl hj) i hji
  intro k h1 h2 e hk
  have h₁ := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv hj hk h1
  have h₂ := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv hk he h2
  simp only [Model.Event.keyLe] at h₁ h₂
  change t < e.time ∨ t = e.time ∧ 1 ≤ e.phase at h₁
  change e.time < t ∨ e.time = t ∧ e.phase ≤ 2 at h₂
  exact le_antisymm (h₂.elim le_of_lt (fun h => h.1.le))
    (h₁.elim le_of_lt (fun h => h.1.le))

/-- Every completed local event leaves the clock at the event time, including
deliveries, which do not themselves write the clock. -/
theorem now_after_local_event (hv : rho.ExecutionValid) {v : V} {i : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) (hev : e.node = v) :
    (stateAt S epochOf rho hn v (i + 1)).envelope.now = e.time := by
  rw [now_eq_lastClock, lastClock_succ, he]
  cases e <;> simp only [Model.Event.node] at hev <;> subst v
  · simp [Model.Event.time]
  · exact lastClock_of_deliver S epochOf rho hv _ he
  · simp [Model.Event.time]

/-- Clock monotonicity includes restarts and cuts after the end of the run. -/
theorem now_mono (hv : rho.ExecutionValid) (v : V) :
    Monotone (fun i => (stateAt S epochOf rho hn v i).envelope.now) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [now_eq_lastClock S epochOf rho hn v (i + 1), lastClock_succ]
  cases he : rho.events[i]? with
  | none => exact (now_eq_lastClock S epochOf rho hn v i).le
  | some e =>
    have hb := now_le_event S epochOf rho hn hv v he
    have hi := (now_eq_lastClock S epochOf rho hn v i).le
    cases e <;> simp only <;> first | exact hi | split <;> assumption

/-- At any valid engine cut the retained clock is between zero and cut time. -/
theorem now_bounds_cut (hv : rho.ExecutionValid) (v : V) {i : Nat}
    (hi : i ≤ rho.events.length) :
    0 ≤ (stateAt S epochOf rho hn v i).envelope.now ∧
      (stateAt S epochOf rho hn v i).envelope.now ≤ rho.cutTime i := by
  have h0 := now_mono S epochOf rho hn hv v (Nat.zero_le i)
  change 0 ≤ (stateAt S epochOf rho hn v i).envelope.now at h0
  refine ⟨h0, ?_⟩
  cases i with
  | zero => exact le_rfl
  | succ i =>
    have he := List.getElem?_eq_getElem (show i < rho.events.length by omega)
    simp only [Model.Run.cutTime, he]
    rw [now_eq_lastClock S epochOf rho hn v (i + 1), lastClock_succ, he]
    have hb := now_le_event S epochOf rho hn hv v he
    rw [now_eq_lastClock] at hb
    have ht := (hv.in_horizon _ (List.mem_of_getElem? he)).1
    cases hevent : rho.events[i] <;>
      simp only [hevent, Model.Event.time] at hb ⊢ <;>
      first | exact hb | split <;> first | exact le_rfl | exact hb

end Consensus.Goldilocks.Dynasty.Simulation

end
