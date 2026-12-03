module
public import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Obligations/OutageGateSlot.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

variable (sp : Goldilocks.AC.ACParams)

/-- **The latest gate of a read at `t`** from the recovery point `b + 9Δ` (`b ≥ 0`): the slot
`s = slot(t − 6Δ)` has `b ≤ t_s + Δ` and `t_s + 6Δ ≤ t < t_s + 10Δ`. -/
theorem outage_latest_gate {b t : Time} (hb : 0 ≤ b) (ht : b + 9 * sp.Δ ≤ t) :
    ∃ s : Nat, b ≤ sp.ts s + sp.Δ ∧ sp.ts s + 6 * sp.Δ ≤ t ∧ t < sp.ts s + 10 * sp.Δ := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have h6 : 0 ≤ t - 6 * sp.Δ := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = sp.slot (t - 6 * sp.Δ) := ⟨_, rfl⟩
  have hs₁ : 4 * sp.Δ * s ≤ t - 6 * sp.Δ := by
    have := (ProtocolBlocks.ts_le_iff_le_slot sp h6 (s : Int)).2 (by rw [hs])
    simpa only [Goldilocks.AC.ACParams.ts] using this
  have hs₂ : t - 6 * sp.Δ < 4 * sp.Δ * s + 4 * sp.Δ := by
    by_contra hh
    have := (ProtocolBlocks.ts_le_iff_le_slot sp h6 ((s : Int) + 1)).1 (by
      simp only [Goldilocks.AC.ACParams.ts]; linarith)
    omega
  refine ⟨s, ?_, ?_, ?_⟩ <;> simp only [Goldilocks.AC.ACParams.ts] <;> linarith

/-- **The restarts around a gate.** With `t_s + 6Δ ≤ t < t_s + 10Δ`: the gate tick `t_s + 6Δ` is in
slot `s + 1`, so `t_{slot(t_s + 6Δ) − 1} = t_s`; and `slot t ≤ s + 2`, so
`t_{slot t − 1} ≤ t_s + 6Δ`. -/
theorem outage_gate_restarts {s : Nat} {t : Time} (h₁ : sp.ts s + 6 * sp.Δ ≤ t)
    (h₂ : t < sp.ts s + 10 * sp.Δ) :
    sp.ts ((sp.slot (sp.ts s + 6 * sp.Δ) : Int) - 1) = sp.ts s ∧
      sp.ts ((sp.slot t : Int) - 1) ≤ sp.ts s + 6 * sp.Δ := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hs0 : (0 : Time) ≤ 4 * sp.Δ * s := by positivity
  simp only [Goldilocks.AC.ACParams.ts] at h₁ h₂
  have ht0 : 0 ≤ t := by linarith
  have hslt : (sp.slot t : Int) ≤ s + 2 := by
    by_contra hh
    have := (ProtocolBlocks.ts_le_iff_le_slot sp ht0 ((s : Int) + 3)).2 (by omega)
    simp only [Goldilocks.AC.ACParams.ts] at this
    linarith
  have hslu : sp.slot (sp.ts s + 6 * sp.Δ) = s + 1 :=
    ProtocolBlocks.slot_of_mem sp (s + 1)
      (by simp only [Goldilocks.AC.ACParams.ts]; push_cast; linarith)
      (by simp only [Goldilocks.AC.ACParams.ts]; push_cast; linarith)
  refine ⟨by rw [hslu]; push_cast; ring_nf, ?_⟩
  have h₃ : 4 * sp.Δ * ((sp.slot t : Int) - 1) ≤ 4 * sp.Δ * ((s : Int) + 1) :=
    mul_le_mul_of_nonneg_left (show (sp.slot t : Int) - 1 ≤ (s : Int) + 1 by omega)
      (by linarith)
  simp only [Goldilocks.AC.ACParams.ts]
  linarith

end Consensus.ProtocolBlocks

end
