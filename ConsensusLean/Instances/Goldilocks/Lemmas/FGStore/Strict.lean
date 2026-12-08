module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StrictReplay

public section

/-! # Goldilocks FG store: the finalized block is strictly below its finalizer

In a reachable store, `Σ.F` other than genesis is finalized by the state of a strict descendant
in the tree (`F_lt_finalizer`): the finality votes for the pair `(h_F, F)` are counted only in
blocks of a greater height, which strictly extend `F`. (`Σ.F = Σ.J` itself is
possible away from genesis: a chain state can finalize its latest justified pair, and
`update_finality` then moves `Σ.F` onto `Σ.J`.) Used by `Growing/Sleepy/Service/Held`.

The proof: a state's finalization is its parent's or one of its parent's pending pairs, all
roots of the chain below the block; that chain's blocks are at lower slots, so a block other
than genesis is never the finalization of its own state. -/

namespace Consensus.Goldilocks.Store

/-- **The finalizer of `Σ.F` strictly extends it**. -/
theorem F_lt_finalizer {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) (hF : st.F ≠ P.genesisBlock acp₀) :
    ∃ B ∈ st.tree, (st.σ B.root).F = st.F.root ∧ st.Anc st.F B ∧ st.F ≠ B := by
  obtain ⟨hFt, _, _, _, _, _, carrier⟩ := cache_invariants P ACP acp₀ st hr
  obtain ⟨_, ⟨hinj, _⟩, hg, _⟩ := accepted_tree P ACP acp₀ st hr
  exact (ProtocolBlocks.FGStoreExecution.stock hr).F_lt_finalizer hinj hg hFt carrier
    (fun W hw => (entry_state_of_source P ACP acp₀ st hr W hw).2.1) hF

end Consensus.Goldilocks.Store

end
