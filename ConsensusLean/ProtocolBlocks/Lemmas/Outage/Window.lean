module
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.CoverLabel
import ConsensusLean.Lemmas.Tactic.Linarith

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Growing/Outage/Window.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks


open Goldilocks.AC (ACParams)

/-- The outage window starts one arming lag before the outage, clamped to the horizon. -/
def outageWinStart (sp : ACParams) (b₀ hor : Time) : Time :=
  min (max 0 (b₀ - (4 * sp.k + 6) * sp.Δ)) hor

/-- The outage window ends one arming lag after the stop, clamped to the horizon. -/
def outageWinEnd (sp : ACParams) (b₁ hor : Time) : Time :=
  min (b₁ + (4 * sp.k + 6) * sp.Δ) hor

theorem outageWinStart_eq (sp : ACParams) (b₀ hor : Time) :
    outageWinStart sp b₀ hor = min (max 0 (b₀ - (4 * sp.k + 6) * sp.Δ)) hor := by rfl

theorem outageWinEnd_eq (sp : ACParams) (b₁ hor : Time) :
    outageWinEnd sp b₁ hor = min (b₁ + (4 * sp.k + 6) * sp.Δ) hor := by rfl

theorem outageWinEnd_le_horizon (sp : ACParams) (b₁ hor : Time) :
    outageWinEnd sp b₁ hor ≤ hor := by rw [outageWinEnd_eq]; exact min_le_right _ _

/-- The first slot label whose vote offset reaches the stop. -/
noncomputable def outageRestoredLabel (sp : ACParams) (b₁ : Time) : Nat := by
  classical
  exact if h : ∃ s : Nat, b₁ ≤ sp.ts s + sp.Δ then Nat.find h else 0

theorem outageRestoredLabel_eq (sp : ACParams) (b₁ : Time) :
    outageRestoredLabel sp b₁ = (by
      classical
      exact if h : ∃ s : Nat, b₁ ≤ sp.ts s + sp.Δ then Nat.find h else 0) := by
  classical
  rfl

variable {sp : ACParams} {T b₀ b₁ hor : Time}

/-- The cover-label gates, budget, widened window and retained look-back in node units. -/
theorem outage_window_numbers (hT : 0 ≤ T) (hlag : T + (4 * sp.k + 6) * sp.Δ ≤ b₀)
    (hb : b₀ ≤ b₁) (hbud : b₁ ≤ b₀ + (4 * (sp.k : Time) - 5) * sp.Δ)
    (hhor : 0 ≤ hor) :
    let j₀ := coverLabel sp b₀
    (sp.ts j₀ + 2 * sp.Δ ≤ b₀ ∧ b₀ < sp.ts (j₀ + 1 : Nat) + 2 * sp.Δ ∧
      b₁ - b₀ ≤ (4 * (sp.k : Time) - 5) * sp.Δ ∧ b₀ ≤ b₁ ∧
      b₁ ≤ sp.ts (j₀ + sp.k : Nat) + sp.Δ ∧ sp.ts j₀ + sp.Δ < b₁ ∧
      ∀ t, t ≤ sp.ts (j₀ + sp.k : Nat) + 6 * sp.Δ → t ≤ hor →
        t ≤ outageWinEnd sp b₁ hor) ∧
    (0 ≤ outageWinStart sp b₀ hor ∧
      outageWinStart sp b₀ hor ≤ sp.ts ((j₀ : Int) - sp.k) ∧
      ∀ d ≤ 6 * sp.Δ, sp.ts j₀ + d ≤ hor → sp.ts j₀ + d ≤ outageWinEnd sp b₁ hor) ∧
    max 0 (outageWinEnd sp b₁ hor - (12 * sp.k + 7) * sp.Δ) ≤
      outageWinStart sp b₀ hor := by
  intro j₀
  have hΔ := sp.toParams.hΔ
  have hk : (0 : Time) ≤ sp.k := by positivity
  have hb0 : 2 * sp.Δ ≤ b₀ := by linarith [mul_nonneg hk hΔ.le]
  obtain ⟨hg₁, hg₂⟩ := coverLabel_gates (sp := sp) hb0
  have hkj := (armed_label_lt (σ := 0) hT hlag
    (by simpa [Goldilocks.AC.ACParams.ts] using hT)).2
  have hkj' : (sp.k : Int) < j₀ := by exact_mod_cast hkj
  have hjnonneg : (0 : Time) ≤ (j₀ : Int) - sp.k := by
    exact_mod_cast (show (0 : Int) ≤ (j₀ : Int) - sp.k by omega)
  change 4 * sp.Δ * (j₀ : Int) + 2 * sp.Δ ≤ b₀ at hg₁
  change b₀ < 4 * sp.Δ * (j₀ : Int) + 6 * sp.Δ at hg₂
  rw [outageWinStart_eq, outageWinEnd_eq]
  simp only [Goldilocks.AC.ACParams.ts]
  push_cast
  refine ⟨⟨hg₁, by linarith, by linarith, hb, by linarith, by linarith,
    fun t ht hth => le_min (by linarith) hth⟩,
    ⟨le_min (le_max_left _ _) hhor, (min_le_left _ _).trans (max_le ?_ ?_),
      fun d hd hdh => le_min (by linarith [mul_nonneg hk hΔ.le]) hdh⟩, ?_⟩
  · exact mul_nonneg (by positivity) hjnonneg
  · linarith
  · have hz := min_le_left (b₁ + (4 * sp.k + 6) * sp.Δ) hor
    have hzh := min_le_right (b₁ + (4 * sp.k + 6) * sp.Δ) hor
    have hη : (0 : Time) ≤ (12 * sp.k + 7) * sp.Δ := by positivity
    exact le_min (max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _)))
      (max_le hhor (by linarith))

theorem outageRestoredLabel_spec (hT : 0 ≤ T)
    (hlag : T + (4 * sp.k + 6) * sp.Δ ≤ b₀) (hb : b₀ ≤ b₁)
    (hbud : b₁ ≤ b₀ + (4 * (sp.k : Time) - 5) * sp.Δ) :
    b₁ ≤ sp.ts (outageRestoredLabel sp b₁) + sp.Δ ∧
      ∀ s : Nat, b₁ ≤ sp.ts s + sp.Δ → outageRestoredLabel sp b₁ ≤ s := by
  classical
  have hn := (outage_window_numbers hT hlag hb hbud (hor := 0) le_rfl).1.2.2.2.2.1
  have h : ∃ s : Nat, b₁ ≤ sp.ts s + sp.Δ := ⟨_, hn⟩
  simp only [outageRestoredLabel_eq, h, ↓reduceDIte]
  exact ⟨Nat.find_spec h, fun s hs => Nat.find_min' h hs⟩

end Consensus.ProtocolBlocks

end
