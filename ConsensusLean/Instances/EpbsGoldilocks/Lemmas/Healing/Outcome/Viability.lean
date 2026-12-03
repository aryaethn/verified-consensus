module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree

/-! # FG viability of a healed line

A held descendant supplies viability to the line below it, provided the line is
above the store's finalized root. Height alone does not suffice in a top frame:
at the one-height deficit the witness must extend the cached justified block. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks (Store NodeBlock)

variable {P : Goldilocks.Params} {st : Store P (Header P.n)}

/-- Put the line in the viable tree using a height-qualified accepted descendant. -/
theorem mem_viableTree_of_line_height {B W : NodeBlock P (Header P.n)}
    (hB : B ∈ st.tree) (hFB : st.Anc st.F B) (hBW : st.Anc B W) (hW : W ∈ st.tree)
    (hheight : st.hmax - 1 ≤ (st.σ W.root).h)
    (htop : st.hmax = st.hj + 1 → st.Anc st.J W)
    (hmax : st.hj < st.hmax) : B ∈ st.toFrame.viableTree st.toFrame.tree := by
  have hv : st.IsViable W := by
    by_cases h : st.hmax ≤ (st.σ W.root).h
    · exact Or.inl h
    refine Or.inr ⟨by omega, ?_⟩
    by_cases hg : st.hj + 1 < st.hmax
    · exact Or.inl hg
    · exact Or.inr (htop (by omega))
  have hFW := hFB.trans hBW
  exact ⟨⟨hB, hFB⟩, Goldilocks.Anc.restrict .refl hFB,
    W, ⟨hW, hFW⟩, ⟨hW, hFW, hv⟩, Goldilocks.Anc.restrict hFB hBW⟩

end Consensus.EpbsGoldilocks

end
