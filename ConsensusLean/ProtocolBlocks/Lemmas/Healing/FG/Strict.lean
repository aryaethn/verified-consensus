module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StrictReplay

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `FGStore/Strict.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Consensus.Goldilocks.Store

/-- **The finalizer of `Σ.F` strictly extends it**. -/
theorem F_lt_finalizer {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) (hF : st.F ≠ P.genesisBlock acp₀) :
    ∃ B ∈ st.tree, (st.σ B.root).F = st.F.root ∧ st.Anc st.F B ∧ st.F ≠ B := by
  obtain ⟨hFt, _, _, _, _, _, carrier⟩ := cache_invariants P ACP acp₀ st hr
  obtain ⟨_, ⟨hinj, _⟩, hg, _⟩ := accepted_tree P ACP acp₀ st hr
  exact (FGStoreExecution.stock hr).F_lt_finalizer hinj hg hFt carrier
    (fun W hw => (entry_state_of_source P ACP acp₀ st hr W hw).2.1) hF

end

end Consensus.ProtocolBlocks

end
