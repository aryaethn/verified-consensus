module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Model

public section

/-! # Deadlines after restarts, over any node run trace

The relay deadline `max(τ, w_y) + Δ'` depends only on the latest restart through the observation
cut. These facts apply to any `NodeAC` and require no assumptions about honest nodes. -/

namespace Consensus.Goldilocks.RunTrace

variable {P : Params} {A : NodeAC P} {tr : RunTrace A}

/-- A finite latest wake is the time of a restart through the observation cut. -/
theorem lastWake_eq_coe {y : Fin P.n} {k : Nat} {w : Time}
    (h : tr.lastWake y k = (w : WithBot Time)) :
    ∃ k' ≤ k, tr.RestartAt y k' ∧ tr.time k' = w := by
  induction k with
  | zero =>
    unfold lastWake at h
    split_ifs at h with hr
    · exact ⟨0, le_rfl, hr, WithBot.coe_injective h⟩
    · simp at h
  | succ k ih =>
    unfold lastWake at h
    split_ifs at h with hr
    · exact ⟨_, le_rfl, hr, WithBot.coe_injective h⟩
    · obtain ⟨k', hk', h'⟩ := ih h
      exact ⟨k', hk'.trans (Nat.le_succ k), h'⟩

/-- With monotone cut times, the latest wake bounds every restart through the cut. -/
theorem time_le_lastWake (hmono : Monotone tr.time) {y : Fin P.n} {k c : Nat}
    (hk : k ≤ c) (hr : tr.RestartAt y k) : (tr.time k : WithBot Time) ≤ tr.lastWake y c := by
  induction c, hk using Nat.le_induction with
  | base => cases k <;> simp [lastWake, hr]
  | succ c hc ih =>
    by_cases hw : tr.RestartAt y (c + 1)
    · simp only [lastWake, hw, ite_true]
      exact WithBot.coe_le_coe.mpr (hmono (Nat.le_succ_of_le hc))
    · simpa only [lastWake, hw, ite_false] using ih

variable (tr)

/-- A restart can only postpone the source-time deadline. -/
theorem self_add_le_deadline (y : Fin P.n) (k : Nat) (τ Δ' : Time) :
    τ + Δ' ≤ tr.deadline y k τ Δ' := by
  unfold deadline
  cases tr.lastWake y k with
  | bot => exact le_rfl
  | coe w => exact add_le_add (le_max_left τ w) le_rfl

/-- The delivery deadline is monotone in its delivery parameter. -/
theorem deadline_mono_delta (y : Fin P.n) (k : Nat) (τ : Time) {Δ₁ Δ₂ : Time}
    (h : Δ₁ ≤ Δ₂) : tr.deadline y k τ Δ₁ ≤ tr.deadline y k τ Δ₂ := by
  unfold deadline
  exact add_le_add le_rfl h

/-- Later observation cuts can only increase a recipient's deadline when cut times are monotone. -/
theorem deadline_mono_cut_of_time_mono (hmono : Monotone tr.time) (y : Fin P.n) (τ Δ : Time) :
    Monotone (fun j => tr.deadline y j τ Δ) := by
  apply monotone_nat_of_le_succ
  intro c
  change tr.deadline y c τ Δ ≤ tr.deadline y (c + 1) τ Δ
  unfold deadline
  rw [lastWake]
  split
  · cases heq : tr.lastWake y c with
    | bot => exact add_le_add (le_max_left _ _) le_rfl
    | coe w =>
      obtain ⟨k, hk, _, rfl⟩ := lastWake_eq_coe heq
      exact add_le_add (max_le_max le_rfl (hmono (Nat.le_succ_of_le hk))) le_rfl
  · exact le_rfl

end Consensus.Goldilocks.RunTrace

namespace Consensus.Goldilocks.Compose

variable {P : Params} {A : NodeAC P} {tr : RunTrace A}

/-- With every restart up to cut `c` at or before `a`, the deadline of `τ` is at most
`max(τ, a) + Δ'`. -/
theorem deadline_le_of_restarts {y : Fin P.n} {c : Nat} {a : Time}
    (h : ∀ k ≤ c, tr.RestartAt y k → tr.time k ≤ a) (τ Δ' : Time) :
    tr.deadline y c τ Δ' ≤ max τ a + Δ' := by
  unfold RunTrace.deadline
  rcases hw : tr.lastWake y c with _ | w
  · exact add_le_add (le_max_left τ a) le_rfl
  · obtain ⟨k, hk, hr, rfl⟩ := RunTrace.lastWake_eq_coe hw
    exact add_le_add (max_le_max le_rfl (h k hk hr)) le_rfl

end Consensus.Goldilocks.Compose
