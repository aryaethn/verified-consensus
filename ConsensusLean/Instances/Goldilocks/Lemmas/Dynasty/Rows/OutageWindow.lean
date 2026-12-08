module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Window
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.ContractTimes
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The outage window on the native dynasty run

`native_outage_window`: the Goldilocks contract's outage premise on a native run gives every
window number of the outage lock premises, on the proof window `[a, z]` (the outage widened by
`(4k + 6)Δ` on both sides, clamped to `[0, horizon]`), with the premise's look-back
`η·ΔAC = (12k + 7)Δ` and participation catch-up `max cDur (η·ΔAC − 1)`: the node lag, the
cover-label gates and budget, the restored label, the window cover, the look-back and catch-up
covering the window, and every slot start of the cover band inside the look-back. -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Compose.Growing

/-- **The native outage window**: the outage premise's times, on the run's horizon and delay,
discharge the window numbers and inequalities of the outage lock premises. -/
theorem native_outage_window (S : Setup) (A : ContractAssumptions S) {V : Type} [Fintype V]
    [DecidableEq V] (epochOf : Nat → Nat) {E : Env V}
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) {X : External (WSys (AsChainShape.goldilocks S epochOf) V).toSystem}
    {T b₀ b₁ : Time}
    (h : (WSys (AsChainShape.goldilocks S epochOf) V).Outage X
      (goldilocksContract A (contract_coefficients S A)) T b₀ b₁ ⟨E, rho⟩) :
    let sp := S.params (Model.pubOf E) hn
    let j₀ := Compose.coverLabel sp b₀
    let a := outageWinStart sp b₀ rho.horizon
    let z := outageWinEnd sp b₁ rho.horizon
    let η := ((goldilocksContract A (contract_coefficients S A)).params.η : Time) * E.ΔAC
    let c := max ((WSys (AsChainShape.goldilocks S epochOf) V).cDur
      (goldilocksContract A (contract_coefficients S A)) ⟨E, rho⟩) (η - 1)
    0 ≤ T ∧ T + (4 * sp.k + 6) * sp.Δ ≤ b₀ ∧
    (sp.ts j₀ + 2 * sp.Δ ≤ b₀ ∧ b₀ < sp.ts (j₀ + 1 : Nat) + 2 * sp.Δ ∧
      b₁ - b₀ ≤ (4 * (sp.k : Time) - 5) * sp.Δ ∧ b₀ ≤ b₁ ∧
      b₁ ≤ sp.ts (j₀ + sp.k : Nat) + sp.Δ ∧ sp.ts (j₀ : Nat) + sp.Δ < b₁ ∧
      ∀ t, t ≤ sp.ts (j₀ + sp.k : Nat) + 6 * sp.Δ → t ≤ rho.horizon → t ≤ z) ∧
    (b₁ ≤ sp.ts (outageRestoredLabel sp b₁) + sp.Δ ∧
      ∀ s : Nat, b₁ ≤ sp.ts s + sp.Δ → outageRestoredLabel sp b₁ ≤ s) ∧
    0 ≤ a ∧ a ≤ sp.ts ((j₀ : Int) - sp.k) ∧
    (∀ d ≤ 6 * sp.Δ, sp.ts j₀ + d ≤ rho.horizon → sp.ts j₀ + d ≤ z) ∧
    0 ≤ z ∧ z ≤ rho.horizon ∧ 0 < η ∧
    max 0 (z - η) ≤ a ∧ max 0 (z - c - 1) ≤ a ∧
    (∀ m, j₀ ≤ m → m ≤ j₀ + sp.k → sp.ts m ≤ rho.horizon →
      max 0 (z - η) ≤ sp.ts m ∧ sp.ts m ≤ z) ∧
    8 * sp.Δ ≤ c + 1 := by
  intro sp j₀ a z η c
  have hΔ := sp.toParams.hΔ
  have hhor : 0 ≤ rho.horizon := hv.horizon_nonneg
  obtain ⟨hT, hlag, hb, hbud⟩ :=
    goldilocksContract_outage_times (sp := sp) rfl rfl h.times
  have nums := outage_window_numbers hT hlag hb hbud hhor
  have hηeq : η = (12 * sp.k + 7) * sp.Δ := by
    change ((12 * S.k + 7 : Nat) : Time) * E.ΔAC = (12 * (S.k : Time) + 7) * E.ΔAC
    push_cast
    rfl
  have hcD : (WSys (AsChainShape.goldilocks S epochOf) V).cDur
      (goldilocksContract A (contract_coefficients S A)) ⟨E, rho⟩ = 19 * sp.Δ := by
    change ((contract_catchUp S A : Nat) : Time) * E.ΔAC = 19 * E.ΔAC
    rw [show (contract_catchUp S A : Nat) = 19 from rfl]
    norm_num
  have hk : (0 : Time) ≤ sp.k := by positivity
  have hηpos : 0 < η := by rw [hηeq]; positivity
  have hlook : max 0 (z - η) ≤ a := by rw [hηeq]; exact nums.2.2
  have hcη : η - 1 ≤ c := le_max_right _ _
  refine ⟨hT, hlag, nums.1, outageRestoredLabel_spec hT hlag hb hbud, nums.2.1.1, nums.2.1.2.1,
    nums.2.1.2.2, ?_, outageWinEnd_le_horizon sp b₁ rho.horizon, hηpos, hlook,
    (max_le_max le_rfl (by linarith)).trans hlook, fun m h₁ h₂ hq => ?_, ?_⟩
  · change 0 ≤ outageWinEnd sp b₁ rho.horizon
    rw [outageWinEnd_eq]
    exact le_min (by linarith [mul_nonneg (show (0 : Time) ≤ 4 * sp.k + 6 by positivity) hΔ.le])
      hhor
  · rw [hηeq]
    exact outage_slot_in_lookBack hT hlag hb hbud hhor h₁ h₂ hq
  · have : 19 * sp.Δ ≤ c := hcD ▸ le_max_left _ _
    linarith

end Consensus.Goldilocks.Dynasty
end
