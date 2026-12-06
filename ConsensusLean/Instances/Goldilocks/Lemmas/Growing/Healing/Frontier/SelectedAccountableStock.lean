module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Accountable
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.SelectedAccountable
import ConsensusLean.Lemmas.Problem.Valset.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.HeldChains

public section

/-! # Stock supplier for selected shared-snapshot accountability

This adapter is separate from the stock Solution-path ancestry proof so its
selected interface and weighted arithmetic do not enter that proof's import closure.
-/

namespace Consensus.Goldilocks.Growing.GoldilocksRun

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- Unit weights instantiate shared-snapshot accountability from the stock crossing
evidence and the existing conviction contract. The original ancestry proof stays independent. -/
theorem chainAccountabilityFacts_stock (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {b : Time}
    (hcv : Compose.Growing.ChainConvictedBelowUpTo tr H b) :
    Healing.Growing.ChainAccountabilityFacts tr H b (fun _ : Unit => unit)
      (fun _ _ _ _ _ _ _ => True) where
  evidence := by
    intro y z k m t u ht htb hk hy hu hub hm hz X hX F hF hFr W hW hlt hn
    have hU := Compose.Growing.honest_blocks_coherent hrun hnc
    have hsub₁ : (tr.state y k).fg.tree ⊆ tr.HonestBlocksAt H :=
      fun _ h => ⟨y, k, t, ht, hk, hy, h⟩
    have hsub₂ : (tr.state z m).fg.tree ⊆ tr.HonestBlocksAt H :=
      fun _ h => ⟨z, m, u, hu, hm, hz, h⟩
    obtain ⟨S, hS, hw⟩ := Store.finalized_crossing (Healing.Growing.fg_reachable_at hrun ht hk hy)
      (Healing.Growing.fg_reachable_at hrun hu hm hz) hX hFr hW hlt fun Y hY hYW hYF => by
        obtain rfl : Y = F := hU.1 (hsub₂ hY) (hsub₁ hF) hYF
        exact hn (Anc.mono hsub₂ hYW)
    refine ⟨(), S, trivial, ?_, ?_⟩
    · rw [total_unit, mass_unit, Fintype.card_fin]
      have hq : sp.toParams.fg.q = (2 * sp.n + 2) / 3 := rfl
      have hn' : sp.toParams.n = sp.n := rfl
      omega
    · intro v hv
      obtain ⟨a, ha, a', ha', hav, hslash⟩ := hw v hv
      exact ⟨a, Or.inl ha, a', Or.inr ha', hav, hslash⟩
  budget := by
    intro y z k m t u ht htb hk hy hu hub hm hz X hX W hW cfg hshared S hevidence
    rw [mass_unit, total_unit, Fintype.card_fin]
    exact Compose.Growing.chainConvictedBelowUpTo_iff.mp hcv
      y z k m t u ht htb hk hy hu hub hm hz X hX W hW S hevidence

end Consensus.Goldilocks.Growing.GoldilocksRun
end
