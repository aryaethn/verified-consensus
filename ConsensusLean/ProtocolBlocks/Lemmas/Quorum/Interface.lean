module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State
public import ConsensusLean.Spec.Problem.Valset.Binding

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

/-- Dual-quorum configurations are compatible exactly when they share one frozen
snapshot. The weighted monotonicity and intersection laws are open suppliers. -/
noncomputable def QuorumFamily.dynasty (n : Nat) (App : Type) :
    QuorumFamily (Dynasty.Cfg n App) n where
  model c := {
    Q := Dynasty.dualQuorum c
    mono := by sorry
    Ok := fun F => Valset.Below c.previous.weights F (1 / 3) ∧
      Valset.Below c.current.weights F (1 / 3)
    Ok_mono := by sorry
    honest := by sorry
    share := by sorry }
  Compat c d := ∃ p, Dynasty.Uses c p ∧ Dynasty.Uses d p
  shareAcross := by sorry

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
