module
public import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Optimistic

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `AC/Steps/Count.lean`
-/

public section

namespace Consensus.ProtocolBlocks.AC

/-- The cover count of `isBest_of_cover` from the cruder count that charges every equivocator
against `SX`. -/
theorem cover_sdiff_lt {α : Type} [Finite α] {SX E W : Set α}
    (h3 : E.ncard + (W \ SX).ncard < SX.ncard) : (W \ (SX ∪ E)).ncard < (SX \ E).ncard := by
  have := Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right (Set.subset_union_left (t := E)) :
    W \ (SX ∪ E) ⊆ W \ SX)
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard SX E (Set.toFinite _)
  have := Set.ncard_le_ncard (Set.inter_subset_right : SX ∩ E ⊆ E)
  omega


end Consensus.ProtocolBlocks.AC

end
