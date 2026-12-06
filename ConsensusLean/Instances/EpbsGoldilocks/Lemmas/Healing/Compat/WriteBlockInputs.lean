module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteBlockViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! # The call-site inputs of `writeBlockViable_of_lineTargets`

For an optimistic selection `x` of the writer `v` at entry `p` of its event `a`, with the
current-slot honest block `C` above it: `C`'s height at the cut after the event is above the reset
height when `x`'s root is high (`writeBlock_height`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **`hHC`: the current-slot block above a high node is high at the cut after the event.** With
`x`'s root high, `x` below `⟨C, PENDING⟩` in the run and `C` in the store of the write's entry, `C`
is above the reset height in `v`'s store at cut `a + 1` (heights grow along ancestry and agree
across stores, `highAt_of_runExtends`). -/
theorem writeBlock_height (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g : Time} {v : V} {a p : Nat} {x : Node} {C : Beacon (Fintype.card V)}
    (ha : a < r.2.events.length) (hon : r.2.point.HonestAt v (evtTime r a))
    (hH : HighAt r (resetHeight r g) x.root) (hxC : RunExtends r x ⟨C.root, .pending⟩)
    (hCp : C ∈ (fgBeforeCall r v a p).tree) :
    resetHeight r g + 1 ≤ ((Reads.atCut r v (a + 1)).node.fg.σ C.root).h := by
  have hcoh := heldBlocks_coherent hv hnc
  have hreach (w : V) (m : Nat) := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w m)).1
  have hheld (w : V) (m : Nat) :
      (Reads.atCut r w m).node.fg.tree ⊆ FGProjection.RunCuts.HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨w, m, h⟩
  have hCK : C ∈ (Reads.atCut r v (a + 1)).node.fg.tree :=
    (fgBeforeCall_tree_bounds (r := r) v a p).2 hCp
  have hon' : r.2.point.HonestAt v (r.2.cutTime (a + 1)) := hon
  obtain ⟨w, i, -, -, Y, hY, hYr, hYh⟩ := highAt_iff.mp
    (highAt_of_runExtends hv hnc hH (s := x.status) (y := ⟨C.root, .pending⟩)
      (by cases x; exact hxC) (Nat.succ_le_of_lt ha) hon' ⟨C, hCK, rfl⟩)
  obtain rfl : Y = C := hcoh.1 (hheld w i hY) (hheld v (a + 1) hCK) hYr
  rw [ProtocolBlocks.σ_eq_of_mem (hreach w i) (hreach v (a + 1)) hcoh.1 (hheld w i)
    (hheld v (a + 1)) hY hCK] at hYh
  exact hYh

end Consensus.EpbsGoldilocks

end
