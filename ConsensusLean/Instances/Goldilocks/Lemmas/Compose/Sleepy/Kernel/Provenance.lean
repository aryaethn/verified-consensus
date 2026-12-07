module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Goldilocks

public section

/-! # The causal cache, source and signature induction

Execution adapters supply nonrecursive handler geometry. The only recursion
is from a cache to an earlier signature and from a signature to its source.
-/

namespace Consensus.Goldilocks.Compose.SourceProvenance

open AC (ACParams Payload)

theorem causal_provenance {sp : ACParams} {tr : GoldilocksTrace sp}
    {U : Set (goldilocksNode sp).Blk} (coherent : Coherent U)
    (Before : Nat → (goldilocksNode sp).Blk → Prop)
    (before_mono : ∀ {i j B}, i ≤ j → Before i B → Before j B)
    (genesis : ∀ i B, B.root = sp.genesisRoot → Before i B)
    (Reader : Nat → Type) (node : ∀ i, Reader i → Fin sp.n)
    (Signer : Nat → Fin sp.n → Prop)
    (Source : ∀ i, Reader i → (goldilocksNode sp).Blk → Prop)
    (cache_mem : ∀ i (r : Reader i) X,
      X ∈ ({(tr.state (node i r) i).fg.J, (tr.state (node i r) i).fg.F} : Set _) → X ∈ U)
    (cache_signed : ∀ i (r : Reader i) X,
      X ∈ ({(tr.state (node i r) i).fg.J, (tr.state (node i r) i).fg.F} : Set _) →
      X.root = sp.genesisRoot ∨
        ∃ a, a.T = X.root ∧ ∃ j < i, Signer j a.val ∧ tr.SignAt a.val j a)
    (source : ∀ i (r : Reader i), Before i (tr.state (node i r) i).fg.F →
      ∀ C, Source i r C → Before i C)
    (signed_source : ∀ i x, Signer i x → ∀ a, tr.SignAt x i a →
      ∃ j < i, ∃ r : Reader j, ∃ C E, Source j r C ∧ E ∈ U ∧ E.root = a.T ∧
        (Before j C → Before i E)) :
    ∀ i,
      (∀ r : Reader i, Before i (tr.state (node i r) i).fg.F ∧
        Before i (tr.state (node i r) i).fg.J) ∧
      (∀ (r : Reader i) C, Source i r C → Before i C) ∧
      (∀ x, Signer i x → ∀ a, tr.SignAt x i a → ∃ E ∈ U, E.root = a.T ∧ Before i E) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have caches (r : Reader i) : Before i (tr.state (node i r) i).fg.F ∧
        Before i (tr.state (node i r) i).fg.J := by
      have one X (hX : X ∈ ({(tr.state (node i r) i).fg.J,
          (tr.state (node i r) i).fg.F} : Set _)) : Before i X := by
        rcases cache_signed i r X hX with hg | ⟨a, haT, j, hji, hj, hs⟩
        · exact genesis i X hg
        obtain ⟨E, hE, hEr, hEB⟩ := (ih j hji).2.2 a.val hj a hs
        obtain rfl : X = E := coherent.1 (cache_mem i r X hX) hE (haT.symm.trans hEr.symm)
        exact before_mono hji.le hEB
      exact ⟨one _ (Or.inr rfl), one _ (Or.inl rfl)⟩
    refine ⟨caches, fun r => source i r (caches r).1, ?_⟩
    intro x hx a ha
    obtain ⟨j, hji, r, C, E, hc, hE, hr, hCE⟩ := signed_source i x hx a ha
    exact ⟨E, hE, hr, hCE ((ih j hji).2.1 r C hc)⟩

end Consensus.Goldilocks.Compose.SourceProvenance
end
