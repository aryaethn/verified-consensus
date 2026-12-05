module
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldSafety
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Growing/Healing/Clean/LowFinalized.lean` (`low_finalized_below_origin_at`, its store step)
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP}

/-- **A low finalized tip is below every higher held block** (G1.2 at the stores). The finalized
tip of `st₁` is genesis or finalized at a height at most `st₁`'s justified height; it is a store
ancestor of every block of `st₂` whose state height exceeds that justified height. -/
theorem F_anc_of_hj_lt_h_of_safe {st₁ st₂ : Store P ACP} (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {U : Set (NodeBlock P ACP)} (hU : Coherent U)
    (hsub₁ : st₁.tree ⊆ U) (hsub₂ : st₂.tree ⊆ U) {V : Set (Fin P.n)}
    (hV : Vᶜ.ncard < 2 * P.fg.q - P.n)
    (hsafe : ∀ a b, (∃ Y ∈ st₁.tree, a ∈ Y.fgPayload) → (∃ Y ∈ st₂.tree, b ∈ Y.fgPayload) →
      a.val ∈ V → ¬ FG.slashable a b)
    {W : NodeBlock P ACP} (hW : W ∈ st₂.tree) (hlt : st₁.hj < (st₂.σ W.root).h) :
    st₂.Anc st₁.F W := by
  have hcoh₁ := (accepted_tree P ACP acp₀ _ hR₁).2.1
  obtain ⟨hFm, -, hFJ, -, -, -, ⟨Bf, hBf, hBfF⟩⟩ := cache_invariants _ _ _ _ hR₁
  have hg₂ : st₂.Anc (P.genesisBlock acp₀) W := (accepted_tree P ACP acp₀ _ hR₂).2.2.2 W hW
  have hg₁ := (accepted_tree P ACP acp₀ _ hR₁).2.2.1
  -- a genesis `Σ.F` is below `W`
  have hgen : st₁.F.root = P.genesisRoot → st₂.Anc st₁.F W := fun he => by
    rw [hcoh₁.1 hFm hg₁ he]
    exact hg₂
  rcases fin_pair_self_entry hR₁ hBf with ⟨he, -⟩ | ⟨F', hF', hF'r, hF'h, -⟩
  · exact hgen (hBfF.symm.trans he)
  obtain rfl : F' = st₁.F := hcoh₁.1 hF' hFm (hF'r.trans hBfF)
  rcases J_self_entry hR₁ with ⟨hEg, -⟩ | ⟨hEh, -⟩
  · rw [hEg] at hFJ
    exact hgen (congrArg Block.root (Anc.antisymm hcoh₁ hFJ
      ((accepted_tree P ACP acp₀ _ hR₁).2.2.2 _ hFm)))
  have h₁ := Healing.h_le_of_store_anc hR₁ hFJ
  exact finalized_anc_of_safe hR₁ hR₂ hU hsub₁ hsub₂ hV hsafe hBf hFm hBfF.symm hW (by omega)

end Consensus.ProtocolBlocks

end
