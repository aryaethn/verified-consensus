module
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Healing/M1/StoreCache.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

/-- **Equal cached `h_j` give equal `Σ.J`.** -/
theorem J_eq_of_cache_hj_eq_of_safe {st₁ st₂ : Store P ACP} (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {U : Set (NodeBlock P ACP)} (hU : Coherent U)
    (hsub₁ : st₁.tree ⊆ U) (hsub₂ : st₂.tree ⊆ U) {V : Set (Fin P.n)}
    (hV : Vᶜ.ncard < 2 * P.fg.q - P.n)
    -- Safety: attestations on held blocks of `st₁` and `st₂` with a signer in `V` are not
    -- slashable.
    (hsafe : ∀ a b, (∃ Y ∈ st₁.tree, a ∈ Y.fgPayload) → (∃ Y ∈ st₂.tree, b ∈ Y.fgPayload) →
      a.val ∈ V → ¬ FG.slashable a b)
    (he : st₁.hj = st₂.hj) : st₁.J = st₂.J := by
  obtain ⟨-, hJ₁, -, ⟨B₁, hB₁, hB₁J, hB₁hj⟩, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hR₁
  obtain ⟨-, hJ₂, -, ⟨B₂, hB₂, hB₂J, hB₂hj⟩, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hR₂
  have h := J_eq_of_hj_eq_of_safe hR₁ hR₂ hV hsafe hB₁ hB₂ (by omega)
  exact hU.1 (hsub₁ hJ₁) (hsub₂ hJ₂) (hB₁J.symm.trans (h.trans hB₂J))

/-- **`Σ.F` below every block of state height `> h_j`** (store-level G1.2). -/
theorem F_anc_of_hj_lt_of_safe {st₁ st₂ : Store P ACP} (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {U : Set (NodeBlock P ACP)} (hU : Coherent U)
    (hsub₁ : st₁.tree ⊆ U) (hsub₂ : st₂.tree ⊆ U) {V : Set (Fin P.n)}
    (hV : Vᶜ.ncard < 2 * P.fg.q - P.n)
    -- Safety: attestations on held blocks of `st₁` and `st₂` with a signer in `V` are not
    -- slashable.
    (hsafe : ∀ a b, (∃ Y ∈ st₁.tree, a ∈ Y.fgPayload) → (∃ Y ∈ st₂.tree, b ∈ Y.fgPayload) →
      a.val ∈ V → ¬ FG.slashable a b)
    {B : NodeBlock P ACP} (hB : B ∈ st₂.tree) (hlt : st₁.hj < (st₂.σ B.root).h) :
    st₂.Anc st₁.F B := by
  have hcoh : Coherent st₁.tree := hU.mono hsub₁
  have hg := genesis_mem hR₁
  obtain ⟨hFm, -, hFJ, -, -, -, ⟨Bf, hBf, hBfF⟩⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ _ hR₁
  have hgF : st₁.Anc (P.genesisBlock acp₀) st₁.F :=
    (Goldilocks.Store.accepted_tree _ _ _ _ hR₁).2.2.2 _ hFm
  have hgen : st₁.F.root = P.genesisRoot → st₂.Anc st₁.F B := fun he => by
    rw [hcoh.1 hFm hg he]
    exact (Goldilocks.Store.accepted_tree _ _ _ _ hR₂).2.2.2 B hB
  rcases fin_pair_self_entry hR₁ hBf with ⟨he, -⟩ | ⟨W, hW, hWr, hWh, -⟩
  · exact hgen (hBfF.symm.trans he)
  obtain rfl : W = st₁.F := hcoh.1 hW hFm (hWr.trans hBfF)
  rcases J_self_entry hR₁ with ⟨hEg, -⟩ | ⟨hEh, -⟩
  · rw [hEg] at hFJ
    exact hgen (congrArg Block.root (Anc.antisymm hcoh hFJ hgF))
  have h₁ := Goldilocks.Healing.h_le_of_store_anc hR₁ hFJ
  exact finalized_anc_of_safe hR₁ hR₂ hU hsub₁ hsub₂ hV hsafe hBf hFm
    hBfF.symm hB (by omega)

end


end Consensus.ProtocolBlocks

end
