module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Prefix
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.ViableEntry

public section

/-! # Goldilocks Healing: viable entries and bounded finality -/

namespace Consensus.Goldilocks.Healing

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- **Finality is genesis or below a source.** A high `J` is a left entry above `F`;
at a low justified height the seed bounds `F` directly. -/
theorem finalized_genesis_or_below_source (hr : st.Reachable acp₀)
    {U : Set (NodeBlock P ACP)} (hU : Coherent U) (hsub : st.tree ⊆ U) {hz : Nat}
    (Src : NodeBlock P ACP → Prop)
    -- Crossings: a high left entry (an entry below a higher block) is below a source.
    (hcross : ∀ E ∈ st.tree, ∀ C, (st.σ E.root).Th = E.root → hz + 1 ≤ (st.σ E.root).h →
      st.Anc E C → (st.σ E.root).h < (st.σ C.root).h → ∃ O, Src O ∧ Anc U E O)
    (hseed : st.hj ≤ hz → ∃ O, Src O ∧ Anc U st.F O) :
    st.F = P.genesisBlock acp₀ ∨ ∃ O, Src O ∧ Anc U st.F O := by
  obtain ⟨hFm, hJm, hFJ, ⟨B, hBm, hBJ, hBhj⟩, -⟩ := Store.cache_invariants _ _ _ _ hr
  obtain ⟨E, hEm, hEr, hEB, hcase⟩ := Store.J_entry_of_reachable hr hBm
  obtain rfl : E = st.J := hU.1 (hsub hEm) (hsub hJm) (hEr.trans hBJ)
  rcases hcase with hg | ⟨hJh, hJT⟩
  · left
    have hJF := (Store.accepted_tree _ _ _ _ hr).2.2.2 _ hFm
    rw [← hg] at hJF
    exact (Anc.antisymm hU (hFJ.mono hsub) (hJF.mono hsub)).trans hg
  right
  by_cases hh : hz + 1 ≤ st.hj
  · obtain ⟨O, hO, hJO⟩ := hcross _ hJm _ hJT (by clear * - hBhj hJh hh; omega) hEB
      (by have := Store.hj_lt_h hr hBm; clear * - hJh this; omega)
    exact ⟨O, hO, (hFJ.mono hsub).trans hJO⟩
  exact hseed (by clear * - hh; omega)

end Consensus.Goldilocks.Healing

end
