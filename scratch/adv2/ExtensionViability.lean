module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View

@[expose] public section

/-! # adv2: why the Extension candidate cannot get a non-viable parent (scratch)

The candidate in `README-Extension.md` needs an honest slot-s voter to cross a FULL edge out of
a block `Y` that is not an FG-viable head, at or above the read. These store lemmas are the FG
half of the exclusion; the run half (every quorum has an honest row naming an entry at or below
the top event's beacon `T`) is argued in `README-Extension.md` and kernel-checked at chain-state
level by `PersistsFGViability.lean` (`d_faulty_only`, `d_one_honest`, `d_two_honest`).

* `hmax_le_of_floor`: if the floor entry of an `hmax` carrier is at or below `T`, then
  `hmax ≤ h(T) + 1`.
* `viable_above_top`: with that bound and `J ⪯ T`, every block at or above `T` is viable.
* `viable_descendant`: viability passes to descendants. -/

namespace Consensus.EpbsGoldilocks.Test.Adv2.ExtensionViability

open Goldilocks

variable {P : Params} {ACP : Type} (st : Store P ACP)

theorem hmax_le_of_floor (T E : NodeBlock P ACP)
    (hmono : ∀ X Y, st.Anc X Y → (st.σ X.root).h ≤ (st.σ Y.root).h)
    (hE : (st.σ E.root).h + 1 = st.hmax) (hET : st.Anc E T) :
    st.hmax ≤ (st.σ T.root).h + 1 := by
  have := hmono E T hET
  omega

theorem viable_above_top (T Z : NodeBlock P ACP)
    (hmono : ∀ X Y, st.Anc X Y → (st.σ X.root).h ≤ (st.σ Y.root).h)
    (hcap : st.hmax ≤ (st.σ T.root).h + 1) (hJ : st.Anc st.J T) (hTZ : st.Anc T Z) :
    st.IsViable Z := by
  have hz := hmono T Z hTZ
  by_cases h : st.hmax ≤ (st.σ Z.root).h
  · exact Or.inl h
  · exact Or.inr ⟨by omega, Or.inr (hJ.trans hTZ)⟩

theorem viable_descendant (Y Z : NodeBlock P ACP)
    (hmono : ∀ X W, st.Anc X W → (st.σ X.root).h ≤ (st.σ W.root).h)
    (hY : st.IsViable Y) (hYZ : st.Anc Y Z) : st.IsViable Z := by
  have hz := hmono Y Z hYZ
  rcases hY with h | ⟨h1, h2 | h2⟩
  · exact Or.inl (h.trans hz)
  · by_cases h : st.hmax ≤ (st.σ Z.root).h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, Or.inl h2⟩
  · by_cases h : st.hmax ≤ (st.σ Z.root).h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, Or.inr (h2.trans hYZ)⟩

end Consensus.EpbsGoldilocks.Test.Adv2.ExtensionViability

end
