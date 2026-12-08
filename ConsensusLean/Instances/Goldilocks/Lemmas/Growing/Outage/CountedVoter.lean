module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry

public section

/-! # A counted voter among a result's participants -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Payload Vote)

variable {sp : ACParams} {tr : GoldilocksTrace sp}

/-- **A result's counted validators meet a participant set.** At an honest update with result
`C`, if `T` are voters of the update's pool and `|Q| < |T|`, some counted vote is of a validator in
`T` or outside `Q`. -/
theorem exists_counted_of_participants {X : Fin sp.n} {i₀ s : Nat}
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hR : AC.ResultAt tr.projAC X i₀ s C CV) {T Q : Set (Fin sp.n)}
    (hT : T ⊆ AC.voters {v | v ∈ (tr.projAC.state X i₀).pool s}) (hQT : Q.ncard < T.ncard) :
    ∃ v ∈ CV, v.val ∈ T ∨ v.val ∉ Q := by
  by_contra hno
  push Not at hno
  have hmaj := AC.result_majority hR
  obtain ⟨ℓ, -, -, hCV⟩ := hR
  have hSV : {w | ∃ v ∈ CV, v.val = w} ⊆ AC.voters {v | v ∈ (tr.projAC.state X i₀).pool s} := by
    rintro w ⟨v, hv, rfl⟩
    rw [hCV] at hv
    exact ⟨v, hv.1, rfl⟩
  have hdisj : Disjoint T {w | ∃ v ∈ CV, v.val = w} :=
    Set.disjoint_left.2 fun w hwT ⟨v, hv, hvw⟩ => (hno v hv).1 (hvw ▸ hwT)
  have h1 := Set.ncard_union_eq hdisj
  have h2 := Set.ncard_le_ncard (Set.union_subset hT hSV)
  have h3 : {w | ∃ v ∈ CV, v.val = w}.ncard ≤ Q.ncard :=
    Set.ncard_le_ncard fun w ⟨v, hv, hvw⟩ => hvw ▸ (hno v hv).2
  omega

end Consensus.Goldilocks.Compose
end
