module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Viability
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

/-! # FG viability of a healed line

A held descendant above the reset snapshot supplies viability to the line below
it. The crossed-entry and low-finality bounds belong to the same pre-call store
as the held witness. No increase of the justified height is needed. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks (Store)

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run} {g : Time} {y : V} {i p : Nat}

/-- A line already below a held, viable descendant is either finalized or in
the pre-call viable tree. Ancestry and viability here are store-local. -/
theorem finalized_or_viable_of_held_line {P : Goldilocks.Params} {ACP : Type} {genesis : ACP}
    {fg : Store P ACP} {B W : Goldilocks.NodeBlock P ACP}
    (hr : fg.Reachable genesis) (hB : B ∈ fg.tree)
    (hW : W ∈ fg.tree) (hBW : fg.Anc B W) (hFW : fg.Anc fg.F W) (hv : fg.IsViable W) :
    fg.Anc B fg.F ∨ B ∈ fg.toFrame.viableTree fg.toFrame.tree := by
  rcases hBW.total (Store.accepted_tree _ _ _ _ hr).2.1 hFW with hBF | hFB
  · exact Or.inl hBF
  · exact Or.inr ⟨⟨hB, hFB⟩, Goldilocks.Anc.restrict .refl hFB,
      W, ⟨hW, hFW⟩, ⟨hW, hFW, hv⟩, Goldilocks.Anc.restrict hFB hBW⟩

/-- Supply the finalized-or-viable line at the actual consuming cut. The held
descendant on this line can be `B` itself; a bound on `fg.hmax` alone is not enough. -/
theorem finalized_or_viable_of_crossed_entries {genesis : Header (Fintype.card V)}
    {B W : Beacon (Fintype.card V)} :
    let fg := fgBeforeCall r y i p
    let resetH := resetHeight r g
    fg.Reachable genesis → B ∈ fg.tree →
    (heldDescendantAboveReset : W ∈ fg.tree ∧ fg.Anc B W ∧ resetH < (fg.σ W.root).h) →
    (fg.hj ≤ resetH → fg.Anc fg.F W) →
    (∀ E ∈ fg.tree, ∀ C, (fg.σ E.root).Th = E.root → resetH < (fg.σ E.root).h →
      fg.Anc E C → (fg.σ E.root).h < (fg.σ C.root).h → fg.Anc E W) →
    fg.Anc B fg.F ∨ B ∈ fg.toFrame.viableTree fg.toFrame.tree := by
  intro fg resetH hr hB heldDescendantAboveReset hlow hcross
  obtain ⟨hW, hBW, hhigh⟩ := heldDescendantAboveReset
  exact finalized_or_viable_of_held_line hr hB hW hBW
    (reset_finalized_anc_of_crossed_entries hr hlow hcross)
    (reset_viable_of_crossed_entries hr hW hhigh hcross)

end Consensus.EpbsGoldilocks

end
