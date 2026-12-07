module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View
public import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability

public section

/-! # Viability of held descendants of proposal-walk heads -/

namespace Consensus.Goldilocks.Compose.ServiceKernel

/-- Store ancestry and nondecreasing heights preserve head viability. -/
theorem viable_descendant {P : Params} {ACP : Type} {st : Store P ACP}
    {X B : NodeBlock P ACP} (hXB : st.Anc X B)
    (hh : (st.σ X.root).h ≤ (st.σ B.root).h) (hX : st.IsViable X) : st.IsViable B := by
  rcases hX with hmax | ⟨hpred, hgap | hJX⟩
  · exact Or.inl (hmax.trans hh)
  · by_cases hm : st.hmax ≤ (st.σ B.root).h
    · exact Or.inl hm
    · exact Or.inr ⟨by omega, Or.inl hgap⟩
  · by_cases hm : st.hmax ≤ (st.σ B.root).h
    · exact Or.inl hm
    · exact Or.inr ⟨by omega, Or.inr (hJX.trans hXB)⟩

end Consensus.Goldilocks.Compose.ServiceKernel

end
