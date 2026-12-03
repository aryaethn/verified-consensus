module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants

public section

/-! # FG store: a high block above every high left entry is viable

Protocol-generic: one reachable FG store, no run. Used by the Goldilocks reset outcome and by the
ePBS proposal-line viability. -/

namespace Consensus.Goldilocks.Healing

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- **A high block above every high left entry is viable.** A held block `B` above the snapshot
height that is a store descendant of every high left entry is viable:
it reaches `h_max − 1` (the entry at `h_max − 1` of a maximal block is such a left entry); at
`h_max − 1` in a top frame, `Σ.J` is genesis or a high left entry (`h_j = h_max − 1 ≥ hz + 1`),
so `Σ.J ⪯ B`. -/
theorem isViable_of_entries_below (hr : st.Reachable acp₀) {hz : Nat}
    {B : NodeBlock P ACP} (hB : B ∈ st.tree)
    -- Highness: `B` is above the snapshot height.
    (hBh : hz + 1 ≤ (st.σ B.root).h)
    -- Crossings: a high left entry (an entry below a higher block) is a store ancestor of `B`.
    (hcross : ∀ E ∈ st.tree, ∀ C, (st.σ E.root).Th = E.root → hz + 1 ≤ (st.σ E.root).h →
      st.Anc E C → (st.σ E.root).h < (st.σ C.root).h → st.Anc E B) :
    st.IsViable B := by
  obtain ⟨-, hJm, -, ⟨W, hW, hWJ, hWj⟩, hmax, ⟨C, hC, hCh⟩, -⟩ :=
    Store.cache_invariants _ _ _ _ hr
  have hpred : st.hmax - 1 ≤ (st.σ B.root).h := by
    by_contra hn
    obtain ⟨E, hE, hEC, hEh, hET⟩ := Store.entry_at_height P ACP hr hC (h := st.hmax - 1)
      (by clear * - hn hBh; omega) (by clear * - hCh; omega)
    have := h_le_of_store_anc hr (hcross E hE C hET (by clear * - hBh hn hEh; omega) hEC
      (by clear * - hn hCh hEh; omega))
    clear * - hn hEh this; omega
  by_cases hm : st.hmax ≤ (st.σ B.root).h
  · exact Or.inl hm
  refine Or.inr ⟨by clear * - hpred hm; omega, ?_⟩
  by_cases hgap : st.hj + 1 < st.hmax
  · exact Or.inl hgap
  right
  have hjW : (st.σ W.root).hj < (st.σ W.root).h := by
    obtain ⟨c, -, -, -, hc⟩ := Store.chain_state_of_chain P ACP acp₀ _ hr W hW
    exact (FG.chain_invariants P.fg _ _ hc).2.2.1
  obtain ⟨E, hE, hEr, hEW, hcase⟩ := Store.J_entry_hj P ACP hr hW
  have hEJ : E = st.J := (Store.accepted_tree _ _ _ _ hr).2.1.1 hE hJm (hEr.trans hWJ)
  subst hEJ
  rcases hcase with ⟨hg, -⟩ | ⟨hJh, hJT⟩
  · rw [hg]
    exact (Store.accepted_tree _ _ _ _ hr).2.2.2 B hB
  · have hjm := hmax W hW
    exact hcross _ hE W hJT (by clear * - hJh hWj hjW hBh hpred hm hgap hjm; omega) hEW
      (by clear * - hJh hWj hjW; omega)

end Consensus.Goldilocks.Healing

end
