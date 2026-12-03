module
public import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Obligations/OutageArmingSteps.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- The cover label of an outage start `b₀`: the label whose update `t_j + 6Δ` is the first
after `b₀` (archive `coverLabel` for `b₀ ≥ 6Δ`). -/
def coverLabel (sp : ACParams) (b₀ : Time) : Nat := sp.slot (b₀ - 2 * sp.Δ)

theorem coverLabel_eq (sp : ACParams) (b₀ : Time) :
    coverLabel sp b₀ = sp.slot (b₀ - 2 * sp.Δ) := by rfl

/-- The cover gates: the update of `j₀ − 1` is by `b₀`, that of `j₀` after it. -/
theorem coverLabel_gates {b₀ : Time} (hb : 2 * sp.Δ ≤ b₀) :
    sp.ts (coverLabel sp b₀) + 2 * sp.Δ ≤ b₀ ∧ b₀ < sp.ts (coverLabel sp b₀) + 6 * sp.Δ := by
  have hu : 0 ≤ b₀ - 2 * sp.Δ := by linarith
  have h1 := (ProtocolBlocks.ts_le_iff_le_slot sp hu (coverLabel sp b₀)).2 le_rfl
  have h2 : ¬ sp.ts ((coverLabel sp b₀ : Int) + 1) ≤ b₀ - 2 * sp.Δ := fun h => by
    have := (ProtocolBlocks.ts_le_iff_le_slot sp hu _).1 h
    rw [coverLabel_eq] at this
    omega
  simp only [ACParams.ts] at h1 h2 ⊢
  constructor <;> linarith

/-- (A3)/(A4) The outage lag puts every armed origin label more than `k` labels before the cover
label, and the cover label after `k`. -/
theorem armed_label_lt {T b₀ : Time} {σ : Nat} (hT : 0 ≤ T)
    (hlag : T + (4 * sp.k + 6) * sp.Δ ≤ b₀) (hσ : sp.ts σ ≤ T) :
    σ + sp.k < coverLabel sp b₀ ∧ sp.k < coverLabel sp b₀ := by
  have hΔ := sp.toParams.hΔ
  have hk : (0 : Time) ≤ sp.k := by positivity
  obtain ⟨-, hlt⟩ := coverLabel_gates (sp := sp) (b₀ := b₀) (by linarith [mul_nonneg hk hΔ.le])
  have h1 : sp.ts ((σ : Int) + sp.k) < sp.ts (coverLabel sp b₀) := by
    simp only [ACParams.ts] at hσ hlt ⊢
    linarith
  have h2 : sp.ts (sp.k : Int) < sp.ts (coverLabel sp b₀) := by
    have h0 : (0 : Time) ≤ sp.ts σ := by simp only [ACParams.ts]; positivity
    simp only [ACParams.ts] at hσ hlt h0 ⊢
    linarith
  have h1' := (ProtocolBlocks.ts_lt_iff sp).1 h1
  have h2' := (ProtocolBlocks.ts_lt_iff sp).1 h2
  constructor <;> omega

end Consensus.ProtocolBlocks

end
