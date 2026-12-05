module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.State

public section

namespace Consensus.Goldilocks

/-- A quorum predicate with its fault-budget laws. Compatibility of different
models is deliberately not asserted by the shared-signer law. -/
structure QuorumModel (n : Nat) where
  Q : Finset (Fin n) → Prop
  mono : ∀ {S T}, S ⊆ T → Q S → Q T
  Ok : Finset (Fin n) → Prop
  honest : ∀ F, Ok F → Q (Finset.univ \ F)
  share : ∀ F S T, Ok F → Q S → Q T → ∃ v ∈ S ∩ T, v ∉ F

/-- The stock two-thirds count test, with the original integer fault budget. -/
def QuorumModel.stock (gp : FG.FGParams) : QuorumModel gp.n where
  Q S := gp.q ≤ S.card
  mono h hq := le_trans hq (Finset.card_le_card h)
  Ok F := 3 * F.card ≤ gp.n - 1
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

end Consensus.Goldilocks

end
