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

local notation "Σ" => fgBeforeCall r y i p
local notation "H₀" => resetHeight r g

/-- A line already below a held, viable descendant is either finalized or in
the pre-call viable tree. Ancestry and viability here are store-local. -/
theorem finalized_or_viable_of_held_line {genesis : Header (Fintype.card V)}
    {B W : Beacon (Fintype.card V)} (hr : Σ.Reachable genesis) (hB : B ∈ Σ.tree)
    (hW : W ∈ Σ.tree) (hBW : Σ.Anc B W) (hFW : Σ.Anc Σ.F W) (hv : Σ.IsViable W) :
    Σ.Anc B Σ.F ∨ B ∈ Σ.toFrame.viableTree Σ.toFrame.tree := by
  rcases hBW.total (Store.accepted_tree _ _ _ _ hr).2.1 hFW with hBF | hFB
  · exact Or.inl hBF
  · exact Or.inr ⟨⟨hB, hFB⟩, Goldilocks.Anc.restrict .refl hFB,
      W, ⟨hW, hFW⟩, ⟨hW, hFW, hv⟩, Goldilocks.Anc.restrict hFB hBW⟩

/-- Supply the finalized-or-viable line from the no-rise reset bounds at the
actual consuming cut. The held high block `W` can be the line block itself. -/
theorem finalized_or_viable_of_crossed_entries {genesis : Header (Fintype.card V)}
    {B W : Beacon (Fintype.card V)} (hr : Σ.Reachable genesis) (hB : B ∈ Σ.tree)
    (hW : W ∈ Σ.tree) (hBW : Σ.Anc B W) (hhigh : H₀ < (Σ.σ W.root).h)
    (hlow : Σ.hj ≤ H₀ → Σ.Anc Σ.F W)
    (hcross : ∀ E ∈ Σ.tree, ∀ C, (Σ.σ E.root).Th = E.root → H₀ < (Σ.σ E.root).h →
      Σ.Anc E C → (Σ.σ E.root).h < (Σ.σ C.root).h → Σ.Anc E W) :
    Σ.Anc B Σ.F ∨ B ∈ Σ.toFrame.viableTree Σ.toFrame.tree := by
  exact finalized_or_viable_of_held_line hr hB hW hBW
    (reset_finalized_anc_of_crossed_entries hr hlow hcross)
    (reset_viable_of_crossed_entries hr hW hhigh hcross)

end Consensus.EpbsGoldilocks

end
