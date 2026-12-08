module
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Prefix
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum

public section

/-! # FG viability without a post-reset justification

An opening above the snapshot height needs to dominate crossed high entries, not
to justify the reset height. A crossing may be either a justification or a timeout.
-/

namespace Consensus.EpbsGoldilocks

open Goldilocks
open Goldilocks.Store

variable {P : Params} {ACP : Type} {genesis : ACP} {st : Store P ACP}

/-- A held block above the snapshot is viable if every crossed high entry lies below it. -/
theorem reset_viable_of_crossed_entries (hr : st.Reachable genesis) {H : Nat}
    {B : NodeBlock P ACP} (hB : B ∈ st.tree) (hhigh : H < (st.σ B.root).h)
    (hcross : ∀ E ∈ st.tree, ∀ C, (st.σ E.root).Th = E.root → H < (st.σ E.root).h →
      st.Anc E C → (st.σ E.root).h < (st.σ C.root).h → st.Anc E B) : st.IsViable B := by
  obtain ⟨_, hJ, _, ⟨W, hW, hWJ, hWj⟩, _, ⟨C, hC, hCh⟩, _⟩ :=
    cache_invariants _ _ _ _ hr
  by_cases hm : st.hmax ≤ (st.σ B.root).h
  · exact Or.inl hm
  have hpred : st.hmax - 1 ≤ (st.σ B.root).h := by
    by_contra! hlt
    obtain ⟨E, hE, hEC, hEh, hET⟩ := ProtocolBlocks.entry_at_height hr hC
      (h := st.hmax - 1) (by omega) (by omega)
    have := Goldilocks.Healing.h_le_of_store_anc hr (hcross E hE C hET (by omega) hEC (by omega))
    omega
  refine Or.inr ⟨by omega, ?_⟩
  by_cases hgap : st.hj + 1 < st.hmax
  · exact Or.inl hgap
  right
  obtain ⟨E, hE, hEr, hEW, hcase⟩ := J_entry_hj _ _ hr hW
  obtain rfl : E = st.J := (accepted_tree _ _ _ _ hr).2.1.1 hE hJ (hEr.trans hWJ)
  rcases hcase with ⟨he, _⟩ | ⟨hJh, hJT⟩
  · rw [he]
    exact (accepted_tree _ _ _ _ hr).2.2.2 B hB
  · have := ProtocolBlocks.hj_lt_h hr hW
    exact hcross _ hJ W hJT (by omega) hEW (by omega)

/-- The same crossed-entry bound controls the finalized root when the store is high.
When justification is low, the separate strict FG safety bound through the seed supplies `hlow`. -/
theorem reset_finalized_anc_of_crossed_entries (hr : st.Reachable genesis) {H : Nat}
    {B : NodeBlock P ACP} (hlow : st.hj ≤ H → st.Anc st.F B)
    (hcross : ∀ E ∈ st.tree, ∀ C, (st.σ E.root).Th = E.root → H < (st.σ E.root).h →
      st.Anc E C → (st.σ E.root).h < (st.σ C.root).h → st.Anc E B) : st.Anc st.F B := by
  by_cases h : st.hj ≤ H
  · exact hlow h
  obtain ⟨_, hJ, hFJ, ⟨W, hW, hWJ, hWj⟩, _, _, _⟩ := cache_invariants _ _ _ _ hr
  obtain ⟨E, hE, hEr, hEW, hcase⟩ := J_entry_hj _ _ hr hW
  obtain rfl : E = st.J := (accepted_tree _ _ _ _ hr).2.1.1 hE hJ (hEr.trans hWJ)
  rcases hcase with ⟨_, h0⟩ | ⟨hJh, hJT⟩
  · omega
  · have := ProtocolBlocks.hj_lt_h hr hW
    exact hFJ.trans (hcross _ hJ W hJT (by omega) hEW (by omega))

end Consensus.EpbsGoldilocks

end
