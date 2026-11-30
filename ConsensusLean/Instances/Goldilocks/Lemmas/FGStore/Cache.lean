module
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.FGChain.Invariants

public section

/-! # Finality-cache laws of a reachable FG store -/

namespace Consensus.Goldilocks.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- The cached justification is genesis at height zero, or its own entry at the cached height. -/
theorem J_self_entry (hr : st.Reachable acp₀) :
    (st.J = P.genesisBlock acp₀ ∧ st.hj = 0) ∨
      ((st.σ st.J.root).h = st.hj ∧ (st.σ st.J.root).Th = st.J.root) := by
  obtain ⟨-, hJ, -, ⟨W, hW, hWJ, hWj⟩, -⟩ := cache_invariants _ _ _ _ hr
  obtain ⟨E, hE, hEr, -, hcase⟩ := J_entry_hj _ _ hr hW
  obtain rfl : E = st.J := (accepted_tree _ _ _ _ hr).2.1.1 hE hJ (hEr.trans hWJ)
  rw [hWj] at hcase
  exact hcase

end Consensus.Goldilocks.Store

namespace Consensus.Goldilocks.Healing.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP}

/-- `h_j < h_max` in a reachable store. -/
theorem hj_lt_hmax_of_reachable {st : Store P ACP} (hR : st.Reachable acp₀) :
    st.hj < st.hmax := by
  obtain ⟨-, -, -, ⟨Bj, hBj, -, hBjhj⟩, hge, -, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hR
  obtain ⟨c, -, -, -, hc⟩ := Goldilocks.Store.chain_state_of_chain P ACP acp₀ _ hR Bj hBj
  exact hBjhj ▸ ((FG.chain_invariants P.fg _ _ hc).2.2.1).trans_le (hge Bj hBj)

end Consensus.Goldilocks.Healing.Store

end
