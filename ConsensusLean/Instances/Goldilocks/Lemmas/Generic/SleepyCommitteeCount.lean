module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Growing
public import ConsensusLean.Spec.Shape.Run
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Generic

open Shape

/-- The retained engine count transports through keys and ready members only.
No protocol handler or stock trace is needed for the counting argument. -/
theorem sleepy_committee_count {n : Nat} {O : OutputSchema} {I : Type}
    [DecidableEq I] [Countable I] {F : ChainShapeFamily O I}
    {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (rho : Model.Run (compiled F) E) (key : Fin n ≃ V)
    (H : Time → Set (Fin n)) (ready : Fin n → Time → Prop)
    (honest : ∀ y d, d ≤ rho.horizon → (y ∈ H d ↔ key y ∉ rho.faultyAt d))
    {Sel : Time → Finset V} {θ : ℚ} {η c W a b ahead : Time}
    (hθ : 1 / 2 ≤ θ) (hW : ahead ≤ W) (hb : b ≤ rho.horizon)
    (hsl : rho.point.CommitteeSleepyOn Sel θ η c W a b)
    {t : Time} (hat : a ≤ t) (htb : t ≤ b) (hahead : 0 ≤ ahead)
    (transport : ∀ v, rho.point.Ready c v t → ready (key.symm v) t)
    (hne : (Sel t).Nonempty) :
    (key ⁻¹' ↑(Sel t) ∩ (H (min (t + ahead) b))ᶜ).ncard <
      (key ⁻¹' ↑(Sel t) ∩ {y | y ∈ H (min (t + ahead) b) ∧ ready y t}).ncard := by
  classical
  set d := min (t + ahead) b
  set D := rho.point.lookAhead W t
  have hdD : d ≤ D := min_le_min (by linarith) hb
  have htd : t ≤ d := le_min (by linarith) htb
  have hdh : d ≤ rho.horizon := (min_le_right _ _).trans hb
  set R := (rho.point.retain D).readyAt c t ∩ Sel t
  set F := (rho.point.retain D).faultyAt t ∩ Sel t
  have hRF : Disjoint R F := Finset.disjoint_left.2 fun v hvR hvF =>
    (Finset.mem_filter.mp (Finset.mem_inter.mp hvR).1).2.1 (Finset.mem_inter.mp hvF).1
  have hmain : θ * ((R.card : ℚ) + F.card) < R.card := by
    have hh := hsl t hat htb hne
    dsimp only at hh
    by_cases hη : η ≤ 0
    · simp only [hη, ↓reduceIte] at hh
      push_cast at hh
      exact hh
    · simp only [hη, ↓reduceIte] at hh
      have hsub : R ∪ F ⊆ ((rho.point.retain D).readyAt c t ∪
          (rho.point.retain D).awakeIn (max 0 (t - η)) t ∪ (rho.point.retain D).faultyAt t) ∩
          Sel t := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv | hv <;>
          obtain ⟨hv, hvS⟩ := Finset.mem_inter.mp hv <;>
          simp [hv, hvS]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hRF] at hcard
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by linarith)).trans_lt hh
  have hlt : F.card < R.card := by
    have h2 : (1 / 2 : ℚ) * ((R.card : ℚ) + F.card) ≤ θ * ((R.card : ℚ) + F.card) :=
      mul_le_mul_of_nonneg_right hθ (by positivity)
    have : (F.card : ℚ) < R.card := by linarith
    exact_mod_cast this
  have hf : (key ⁻¹' ↑(Sel t) ∩ (H d)ᶜ).ncard ≤ F.card := by
    have heq : key ⁻¹' ↑(Sel t) ∩ (H d)ᶜ = key ⁻¹' ↑(rho.faultyAt d ∩ Sel t) := by
      ext k
      simp [honest k d hdh, and_comm]
    rw [heq, Set.ncard_preimage_of_injective_subset_range key.injective
      (by simp [key.surjective.range_eq]), Set.ncard_coe_finset]
    exact Finset.card_le_card (Finset.inter_subset_inter (rho.faultyAt_mono hdD) le_rfl)
  have hcount : R.card ≤ (key ⁻¹' ↑(Sel t) ∩ {y | y ∈ H d ∧ ready y t}).ncard := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn key.symm
    · intro v hv
      obtain ⟨hvr, hvS⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hv)
      have hr : (rho.point.retain D).Ready c v t := (Finset.mem_filter.mp hvr).2
      have hvD : v ∉ rho.faultyAt D := hr.1
      have hrt : rho.point.Ready c v t :=
        ⟨fun h => hvD (rho.faultyAt_mono (htd.trans hdD) h), hr.2⟩
      refine ⟨by simpa using hvS, (honest _ d hdh).mpr ?_, transport v hrt⟩
      simpa only [Equiv.apply_symm_apply] using
        (fun h => hvD (rho.faultyAt_mono hdD h) : v ∉ rho.faultyAt d)
    · exact key.symm.injective.injOn
  exact hf.trans_lt (hlt.trans_le hcount)

end Consensus.Goldilocks.Generic
end
