module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.State
public import ConsensusLean.Dynamic.Spec.Binding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
meta import Mathlib.Tactic.Linarith

public section

namespace Consensus.Goldilocks

/-- A quorum predicate with its fault-budget laws. Compatibility of different
models is deliberately not asserted by the shared-signer law. -/
structure QuorumModel (n : Nat) where
  Q : Finset (Fin n) → Prop
  mono : ∀ {S T}, S ⊆ T → Q S → Q T
  Ok : Finset (Fin n) → Prop
  Ok_mono : ∀ {F' F}, F' ⊆ F → Ok F → Ok F'
  honest : ∀ F, Ok F → Q (Finset.univ \ F)
  share : ∀ F S T, Ok F → Q S → Q T → ∃ v ∈ S ∩ T, v ∉ F

/-- The stock two-thirds count test, with the original integer fault budget. -/
def QuorumModel.stock (gp : FG.FGParams) : QuorumModel gp.n where
  Q S := gp.q ≤ S.card
  mono h hq := le_trans hq (Finset.card_le_card h)
  Ok F := 3 * F.card ≤ gp.n - 1
  Ok_mono h hf := le_trans (Nat.mul_le_mul_left 3 (Finset.card_le_card h)) hf
  honest F hf := by
    have hn := gp.hn
    have hcard : (Finset.univ \ F).card = gp.n - F.card := by
      rw [Finset.card_sdiff]
      simp
    change (2 * gp.n + 2) / 3 ≤ (Finset.univ \ F).card
    rw [hcard]
    omega
  share F S T hf hs ht := by
    by_contra h
    have hsub : S ∩ T ⊆ F := by
      intro v hv
      by_contra hvf
      exact h ⟨v, hv, hvf⟩
    have hi := Finset.card_le_card hsub
    have hu : (S ∪ T).card ≤ gp.n := by
      simpa using (Finset.card_le_univ (s := S ∪ T))
    have he := Finset.card_union_add_card_inter S T
    have hn := gp.hn
    change (2 * gp.n + 2) / 3 ≤ S.card at hs
    change (2 * gp.n + 2) / 3 ≤ T.card at ht
    omega

theorem QuorumModel.stock_quorum (gp : FG.FGParams) (S : Finset (Fin gp.n)) :
    (stock gp).Q S ↔ gp.q ≤ S.card := by rfl

theorem QuorumModel.stock_budget (gp : FG.FGParams) (F : Finset (Fin gp.n)) :
    (stock gp).Ok F ↔ 3 * F.card ≤ gp.n - 1 := by rfl

/-- Indexed tests may share an honest signer only when their configurations are
compatible. No equality of the two models is required. -/
structure QuorumFamily (ι : Type) (n : Nat) where
  model : ι → QuorumModel n
  Compat : ι → ι → Prop
  shareAcross : ∀ i j F S T, Compat i j → (model i).Ok F → (model j).Ok F →
    (model i).Q S → (model j).Q T → ∃ v ∈ S ∩ T, v ∉ F

/-- Stock counting is the constant indexed family; every pair is compatible. -/
def QuorumFamily.stock (ι : Type) (gp : FG.FGParams) : QuorumFamily ι gp.n where
  model _ := QuorumModel.stock gp
  Compat _ _ := True
  shareAcross _ _ F S T _ hf _ hs ht := (QuorumModel.stock gp).share F S T hf hs ht

theorem QuorumFamily.stock_model (ι : Type) (gp : FG.FGParams) (i : ι) :
    (stock ι gp).model i = QuorumModel.stock gp := by rfl

theorem QuorumFamily.stock_compatible (ι : Type) (gp : FG.FGParams) (i j : ι) :
    (stock ι gp).Compat i j ↔ True := by rfl

private theorem mass_mono {n : Nat} (w : Weight (Fin n)) {S T : Finset (Fin n)}
    (h : S ⊆ T) : mass w S ≤ mass w T := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

private theorem below_mono {n : Nat} {w : Weight (Fin n)} {F' F : Finset (Fin n)}
    (h : F' ⊆ F) (hf : Valset.Below w F (1 / 3)) : Valset.Below w F' (1 / 3) := by
  refine ⟨hf.1, lt_of_le_of_lt ?_ hf.2⟩
  exact_mod_cast mass_mono w h

private theorem weighted_honest {n : Nat} (p : Snapshot (Fin n)) (F : Finset (Fin n))
    (hf : Valset.Below p.weights F (1 / 3)) : Dynasty.quorum p (Finset.univ \ F) := by
  have he : mass p.weights (Finset.univ \ F) + mass p.weights F = total p.weights := by
    exact Finset.sum_sdiff (Finset.subset_univ F)
  refine ⟨hf.1, ?_⟩
  have hb : 3 * mass p.weights F < total p.weights := by
    have hq : (3 : ℚ) * mass p.weights F < total p.weights := by linarith [hf.2]
    exact_mod_cast hq
  omega

private theorem weighted_share {n : Nat} (p : Snapshot (Fin n)) (F S T : Finset (Fin n))
    (hf : Valset.Below p.weights F (1 / 3)) (hs : Dynasty.quorum p S)
    (ht : Dynasty.quorum p T) : ∃ v ∈ S ∩ T, v ∉ F := by
  by_contra h
  have hsub : S ∩ T ⊆ F := by
    intro v hv
    by_contra hvf
    exact h ⟨v, hv, hvf⟩
  have hi := mass_mono p.weights hsub
  have hu : mass p.weights (S ∪ T) ≤ total p.weights :=
    mass_mono p.weights (Finset.subset_univ _)
  have he : mass p.weights (S ∪ T) + mass p.weights (S ∩ T) =
      mass p.weights S + mass p.weights T := Finset.sum_union_inter
  have hb : 3 * mass p.weights F < total p.weights := by
    have hq : (3 : ℚ) * mass p.weights F < total p.weights := by linarith [hf.2]
    exact_mod_cast hq
  have := hs.2
  have := ht.2
  omega

/-- Dual-quorum configurations are compatible exactly when they share one frozen
snapshot. -/
noncomputable def QuorumFamily.dynasty (n : Nat) (App : Type) :
    QuorumFamily (Dynasty.Cfg n App) n where
  model c := {
    Q := Dynasty.dualQuorum c
    mono := by
      intro S T h hs
      exact ⟨⟨hs.1.1, le_trans hs.1.2 (Nat.mul_le_mul_left 3 (mass_mono _ h))⟩,
        ⟨hs.2.1, le_trans hs.2.2 (Nat.mul_le_mul_left 3 (mass_mono _ h))⟩⟩
    Ok := fun F => Valset.Below c.previous.weights F (1 / 3) ∧
      Valset.Below c.current.weights F (1 / 3)
    Ok_mono := fun h hf => ⟨below_mono h hf.1, below_mono h hf.2⟩
    honest := fun F hf => ⟨weighted_honest _ F hf.1, weighted_honest _ F hf.2⟩
    share := fun F S T hf hs ht => weighted_share _ F S T hf.1 hs.1 ht.1 }
  Compat c d := ∃ p, Dynasty.Uses c p ∧ Dynasty.Uses d p
  shareAcross := by
    rintro c d F S T ⟨p, hc, hd⟩ hf hg hs ht
    have budget : Valset.Below p.weights F (1 / 3) := by
      rcases hc with rfl | rfl
      exacts [hf.1, hf.2]
    have left : Dynasty.quorum p S := by
      rcases hc with rfl | rfl
      exacts [hs.1, hs.2]
    have right : Dynasty.quorum p T := by
      rcases hd with rfl | rfl
      exacts [ht.1, ht.2]
    exact weighted_share p F S T budget left right

theorem QuorumFamily.dynasty_quorum (n : Nat) (App : Type) (c : Dynasty.Cfg n App)
    (S : Finset (Fin n)) :
    ((dynasty n App).model c).Q S ↔ Dynasty.dualQuorum c S := by rfl

theorem QuorumFamily.dynasty_budget (n : Nat) (App : Type) (c : Dynasty.Cfg n App)
    (F : Finset (Fin n)) :
    ((dynasty n App).model c).Ok F ↔
      Valset.Below c.previous.weights F (1 / 3) ∧
      Valset.Below c.current.weights F (1 / 3) := by rfl

theorem QuorumFamily.dynasty_compatible (n : Nat) (App : Type) (c d : Dynasty.Cfg n App) :
    (dynasty n App).Compat c d ↔ ∃ p, Dynasty.Uses c p ∧ Dynasty.Uses d p := by rfl

end Consensus.Goldilocks

end
