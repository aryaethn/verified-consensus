module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.WindowAnchors
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Healed
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.OperationalReports
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalCrosses
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ConsumeCrossing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Defs
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchorRoute

public section

/-! # Goldilocks Obligations: the store side of the anchor route to window coverage (fixed `δt`)

`δt` is a fixed constant, independent of the honest-proposer gap `g`. Honest proposers are used
only at the four anchors `P₀ ⪯ … ⪯ P₃`; the slots between anchors may be faulty.

* `Store.slot_lt_ThSlot_of_anc`: a held `Z ⪰ A` strictly above the height of `A` has its entry
  slot strictly above `A.slot`.
* `Store.anchor_window_hs`: with `X` the first crossing after `A` and `W.slot ≤ A.slot + δt`,
  every crossing `D ⪯ W` constrained by `finalized_covers_of_window''` is early. The bound is
  exact for this argument: the entry of height `σ[A].h + 1` can be at slot `A.slot + 1`.
* `Store.coverage_of_anchor_window`: coverage for `P₃` at a store holding three anchor steps. -/

namespace Consensus.Goldilocks

namespace Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- Slots grow along a store ancestry. -/
theorem slot_le_of_anc (hr : st.Reachable acp₀) {A Z : NodeBlock P ACP} (h : st.Anc A Z) :
    A.slot ≤ Z.slot := by
  exact Consensus.ProtocolBlocks.slot_le_of_anc hr h

/-- **Window coverage from an anchor window (store form).** In a reachable store, for held
`A ⪯ B₃` with `σ[A].h + 3 ≤ σ[B₃].h` and `B₃.slot ≤ A.slot + δt`, the block `F` of root
`σ[B₃].F` is held and `A ⪯ F` (`finalized_covers_of_window''` with `X` the first crossing after
`A` and `W := B₃`). -/
theorem coverage_of_anchor_window (hr : st.Reachable acp₀) {A B₃ : NodeBlock P ACP}
    (hB₃ : B₃ ∈ st.tree) (hAB : st.Anc A B₃) (hadv : (st.σ A.root).h + 3 ≤ (st.σ B₃.root).h)
    (hsl : B₃.slot ≤ A.slot + P.fg.δt) :
    ∃ F, st.blocks (st.σ B₃.root).F = some F ∧ st.Anc A F := by
  exact Consensus.ProtocolBlocks.coverage_of_anchor_window hr hB₃ hAB hadv hsl

end Store

namespace Obligations
open AsChainShape Simulation

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

end Obligations

end Consensus.Goldilocks

end
