module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Healed

public section

/-! # Transporting a finite frontier seed

Members and votes below the seed label were written before the seed horizon.
Their explicit bounds transport the seed to any other horizon without an
execution model or a reset record.
-/

namespace Consensus.Goldilocks.Compose.Growing

/-- A seed frontier holds at any horizon when its members and votes already
belong to the seed horizon. -/
theorem frontier_seed_upTo
    {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
    {g T b : Time} {rL rO s₀ : Nat}
    (members : ∀ C j, HealedOrigin tr H g rL rO C j b → j < s₀ →
      HealedOrigin tr H g rL rO C j T)
    (votes : ∀ y i e, HVoteAt tr H y i e → tr.time i ≤ b →
      e.msg.slot ≤ s₀ → tr.time i ≤ T)
    (seed : HealedOriginsBelow tr H g rL rO s₀ T ∧
      HealedVotesBelow tr H g rL rO s₀ T) :
    HealedOriginsBelow tr H g rL rO s₀ b ∧ HealedVotesBelow tr H g rL rO s₀ b := by
  refine ⟨healedOriginsBelow_iff.2 fun C j C' j' hj hj' hC hC' =>
    healedOriginsBelow_iff.1 seed.1 C j C' j' hj hj' (members C j hC hj)
      (members C' j' hC' hj'), healedVotesBelow_iff.2 fun C j hC y i e hv hib hj hm => ?_⟩
  exact healedVotesBelow_iff.1 seed.2 C j (members C j hC (hj.trans_le hm)) y i e hv
    (votes y i e hv hib hm) hj hm

end Consensus.Goldilocks.Compose.Growing
