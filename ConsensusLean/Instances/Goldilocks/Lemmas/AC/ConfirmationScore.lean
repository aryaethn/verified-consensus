module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Confirmation

public section

/-! # Counting properties of the confirmation score -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {A : ACState sp.n} {Φ : Frm sp.n FGP}
  {s : Nat} {B C : Blk sp.n FGP}

/-- Every supporter counted in the score has a fast-counted vote. -/
theorem confirmationScore_le_fastCounted : confirmationScore sp A Φ s B ≤
    {w | ∃ v ∈ fastCounted sp A Φ s B, v.val = w}.ncard := by
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro w ⟨hne, v, ⟨hv, ht⟩, hw, -, hB⟩
  exact ⟨v, ⟨hv, hw ▸ hne, ht, hB⟩, hw⟩

/-- A passing fast test supplies half a committee of witnessed fast-counted validators. -/
theorem FastTest.half_fastCounted (h : FastTest sp A Φ s B) :
    sp.committeeSize ≤ 2 * {w | ∃ v ∈ fastCounted sp A Φ s B, v.val = w}.ncard :=
  h.trans (Nat.mul_le_mul_left 2 confirmationScore_le_fastCounted)

/-- Confirmation scores decrease along ancestry. -/
theorem confirmationScore_antitone (hBC : Φ.Anc B C) :
    confirmationScore sp A Φ s C ≤ confirmationScore sp A Φ s B :=
  Set.ncard_le_ncard (supporters_antitone sp FGP Φ _ s B C hBC) (Set.toFinite _)

/-- Non-equivocating validators with early slot votes extending a block lower-bound its score. -/
theorem le_confirmationScore {S : Set (Fin sp.n)}
    (hS : ∀ w ∈ S, w ∉ equivocators {v | v ∈ A.pool s} ∧
      ∃ v ∈ A.pool s, v.val = w ∧ v.slot = s ∧
        resolutionTime A Φ v < ETime.of (sp.ts s + 2 * sp.Δ) ∧ AncR Φ B v.head) :
    S.ncard ≤ confirmationScore sp A Φ s B := by
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  intro w hw
  obtain ⟨hne, v, hv, hvw, hvs, ht, hB⟩ := hS w hw
  exact ⟨hne, v, ⟨hv, ht⟩, hvw, by rw [hvs], hB⟩

end Consensus.Goldilocks.AC

end
