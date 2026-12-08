module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.HeldSafety
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Cache
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Finality
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache

public section

/-! # The cache of a reachable store under the held-attestation safety premise

Facts about the cached `h_j`, `Σ.J` and `Σ.F` of reachable FG stores, from the premise of
`Healing/HeldSafety` (attestations on held blocks with a signer in a set `V` with
`|Vᶜ| < 2q − n` are not slashable), so that readers honest at different cuts, under constant or
growing faults, share them.

* `Store.hj_lt_hmax_of_reachable`: `h_j < h_max`.
* `Store.J_eq_of_cache_hj_eq_of_safe`: two stores with equal cached `h_j` have equal `Σ.J`
  (G1.1 on the blocks that cache them; roots are injective on a coherent `U`).
* `Store.F_anc_of_hj_lt_of_safe` (store-level G1.2): `Σ.F` of one store is a store ancestor of
  every block of the other of state height above its `h_j`; `Σ.F` is genesis, below a genesis
  `Σ.J`, or the finalized entry of height `h_F ≤ h(Σ.J) ≤ h_j`. -/

namespace Consensus.Goldilocks.Healing

namespace Store

variable {P : Params} {ACP : Type} {acp₀ : ACP}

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
  exact Consensus.ProtocolBlocks.J_eq_of_cache_hj_eq_of_safe hR₁ hR₂ hU hsub₁ hsub₂ hV hsafe he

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
  exact Consensus.ProtocolBlocks.F_anc_of_hj_lt_of_safe hR₁ hR₂ hU hsub₁ hsub₂ hV hsafe hB hlt

end Store

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Set (Fin sp.n)} {tr : GoldilocksTrace sp}

end Consensus.Goldilocks.Healing

end
