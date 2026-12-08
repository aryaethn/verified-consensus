module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWindow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.ResetCoefficients
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Arith
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The selected final query's reset budget -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
open Goldilocks.Obligations

variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- The selected four-frame budget fits the numerical reset coefficient.
This arithmetic does not assert existence of a native reset. -/
theorem final_reset_budget (Q : HealthyQueryAt S A V cfg M cap) :
    Q.start +
      (16 * (healthyDrainLen S Q.index.1 : Time) +
        24 * ((Q.params.toParams.δt + (Q.index.1 : Nat) - 1 : Nat) : Time) + 52) *
          Q.params.Δ + 4 * (A.signGap : Time) * Q.params.Δ ≤
      Q.start + (healthyResetCoeff S Q.index.1 : Time) * Q.params.Δ +
        4 * (A.signGap : Time) * Q.params.Δ := by
  have hpos : 1 ≤ (Q.index.1 : Nat) := Q.index.1.pos
  have hsub : S.δt + (Q.index.1 : Nat) - 1 + 1 = S.δt + (Q.index.1 : Nat) := by omega
  have he : (((S.δt + (Q.index.1 : Nat) - 1 : Nat) : Time)) =
      (S.δt : Time) + ((Q.index.1 : Nat) : Time) - 1 := by
    exact eq_sub_of_add_eq (by exact_mod_cast hsub)
  change Q.start + (16 * _ + 24 * ((S.δt + _ - 1 : Nat) : Time) + 52) * _ + _ ≤ _
  rw [he, healthyResetCoeff_val]
  push_cast
  have hd := Q.params.toParams.hΔ
  nlinarith

/-- Maturity reserves the whole reset envelope before the queried time,
including the signing wait of the selected four-frame construction. -/
theorem final_reset_before_query (Q : HealthyQueryAt S A V cfg M cap) :
    Q.start + (healthyResetCoeff S Q.index.1 : Time) * Q.params.Δ +
      4 * (A.signGap : Time) * Q.params.Δ ≤ Q.query := by
  have hm := Q.mature
  change max Q.gst 0 + ((19 + healMargin S A Q.index : Nat) : Time) *
    Q.run.1.ΔAC ≤ Q.query at hm
  change max Q.gst 0 + 19 * Q.run.1.ΔAC + 1 +
    (healthyResetCoeff S Q.index.1 : Time) * Q.run.1.ΔAC +
      4 * (A.signGap : Time) * Q.run.1.ΔAC ≤ Q.query
  rw [healMargin_val] at hm
  rw [healthyResetCoeff_val]
  push_cast at hm ⊢
  have hΔ : (1 : Time) ≤ Q.run.1.ΔAC := Q.run.1.ΔAC_pos
  have hk : (0 : Time) ≤ S.k := Nat.cast_nonneg _
  have hδ : (0 : Time) ≤ S.δt := Nat.cast_nonneg _
  have hx : (0 : Time) ≤ (Q.index.1 : Nat) := Nat.cast_nonneg _
  have hG : (0 : Time) ≤ A.signGap := Nat.cast_nonneg _
  nlinarith

/-- Every cut in the reset construction envelope precedes the deep-source quarantine
boundary. This does not bound the later query or reader deadline. -/
theorem final_reset_in_quarantine (Q : HealthyQueryAt S A V cfg M cap) {t : Time}
    (ht : t ≤ Q.start +
      (16 * (healthyDrainLen S Q.index.1 : Time) +
        24 * ((Q.params.toParams.δt + (Q.index.1 : Nat) - 1 : Nat) : Time) + 52) *
          Q.params.Δ + 4 * (A.signGap : Time) * Q.params.Δ) :
    Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst t := by
  intro D hD
  have hadmit := Q.index.2 D (show S.deepDepth = some D from hD)
  have hbudget := ht.trans (final_reset_budget Q)
  have hz := Healing.lt_cutZ Q.params Q.gst
  have hΔ : (1 : Time) ≤ Q.run.1.ΔAC := Q.run.1.ΔAC_pos
  have hk : (2 : Time) ≤ S.k := by exact_mod_cast S.two_le_k
  have hδ : (0 : Time) ≤ S.δt := Nat.cast_nonneg _
  have hx : (1 : Time) ≤ (Q.index.1 : Nat) := by exact_mod_cast Q.index.1.pos
  have hG : (0 : Time) ≤ A.signGap := Nat.cast_nonneg _
  have hcoeff : 20 + healthyResetCoeff S Q.index.1 + 4 * A.signGap ≤
      11 + healMargin S A Q.index.1 := by
    rw [healthyResetCoeff_val, healMargin_val]
    omega
  have hdepth : (20 : Time) + healthyResetCoeff S Q.index.1 + 4 * A.signGap ≤ 4 * D := by
    exact_mod_cast hcoeff.trans hadmit
  change t ≤ max Q.gst 0 + 19 * Q.run.1.ΔAC + 1 +
    (healthyResetCoeff S Q.index.1 : Time) * Q.run.1.ΔAC +
      4 * (A.signGap : Time) * Q.run.1.ΔAC at hbudget
  change max Q.gst 0 + 8 * Q.run.1.ΔAC < _ at hz
  change t ≤ Healing.cutZ Q.params.toParams Q.gst + 4 * D * Q.run.1.ΔAC
  nlinarith

end Consensus.Goldilocks.Dynasty.FinalProgress
end
