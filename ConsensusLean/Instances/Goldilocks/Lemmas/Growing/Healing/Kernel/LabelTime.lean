module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Label timing of AC writes

An AC write of label `m` happens at `t_m + 6Δ` (an update) or inside slot `m` (an optimistic
write). These two facts place it relative to a later slot start, for any trace. -/

namespace Consensus.Goldilocks.Healing.Growing.Outcome

open AC (ACParams)

variable {sp : ACParams}

/-- A write of a label below `u`, made by the late-vote deadline of slot `u`, is before `t_u`. -/
theorem time_lt_ts_of_label {t : Time} {m u : Nat} (h0 : 0 ≤ t)
    (h : t = sp.ts m + 6 * sp.Δ ∨ sp.slot t = m) (hmu : m < u)
    (htr : t ≤ sp.ts u + sp.Δ) : t < sp.ts u := by
  rcases h with ht | hsl
  · have htwo : (m : Int) + 2 ≤ u := by
      have := Compose.ts_add_two_le (ht ▸ htr)
      exact_mod_cast this
    have hDelta := sp.toParams.hΔ
    rw [ht]
    simp only [ACParams.ts] at htr ⊢
    linarith only [mul_le_mul_of_nonneg_left htwo (show (0 : Time) ≤ 4 * sp.Δ by linarith),
      hDelta]
  · by_contra hc
    have := (AC.ts_le_iff_le_slot sp h0 u).mp (not_lt.mp hc)
    omega

/-- A write made by `t_u` has a label at most `u`, and below `u` unless it is an optimistic write
of slot `u` made at `t_u` itself. -/
theorem label_lt_of_le_ts {t : Time} {m u : Nat} (h0 : 0 ≤ t)
    (h : t = sp.ts m + 6 * sp.Δ ∨ sp.slot t = m) (hrt : t ≤ sp.ts u)
    (hne : sp.slot t = m → m = u → t = sp.ts u → False) : m < u := by
  have hΔ := sp.toParams.hΔ
  rcases h with ht | hsl
  · exact_mod_cast (AC.ts_lt_iff sp).mp (show sp.ts m < sp.ts u by linarith only [ht, hrt, hΔ])
  · have hts : sp.ts m ≤ t := (AC.ts_le_iff_le_slot sp h0 m).mpr (by omega)
    have hle : m ≤ u := by exact_mod_cast (AC.ts_le_iff sp).mp (hts.trans hrt)
    rcases hle.lt_or_eq with hlt | rfl
    · exact hlt
    · exact (hne hsl rfl (le_antisymm hrt hts)).elim

end Consensus.Goldilocks.Healing.Growing.Outcome

end
