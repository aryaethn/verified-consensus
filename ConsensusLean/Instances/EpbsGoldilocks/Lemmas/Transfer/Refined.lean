module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Lemmas.Model.Laws

/-! # Transporting refined ancestry out of an honest frame -/

public section

namespace Consensus.EpbsGoldilocks

open Model

/-- Enlarging the frame tree keeps every binding and status step of a refined path. -/
theorem extends_of_tree_subset {n : Nat} {Φ Ψ : Frame n} (hTree : Φ.tree ⊆ Ψ.tree)
    {x y : Node} (h : Extends Φ x y) : Extends Ψ x y := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨B, hB, hRoot, hSplit | ⟨hPending, C, hC, hChild, hBind⟩⟩ := he
    · exact ih.tail ⟨B, hTree hB, hRoot, Or.inl hSplit⟩
    · exact ih.tail ⟨B, hTree hB, hRoot, Or.inr ⟨hPending, C, hTree hC, hChild, hBind⟩⟩

/-- A path in an honest cut's FG frame witnesses run ancestry with the same refined endpoints.
It remains a witness even if a later frame prunes the blocks on that path. -/
theorem runExtends_of_honestCut {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {i : Nat} (hi : HonestCut r v i) {x y : Node}
    (h : Extends (Goldilocks.Node.frame (Reads.atCut r v i).node) x y) : RunExtends r x y := by
  let L := Reads.atCut r v i
  have hmono := ((sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hSeen : ∀ B ∈ L.node.fg.tree, B ∈ HonestBlocks r := by
    intro B hB
    exact ⟨v, i, r.2.cutTime i, hi.1, hmono 0 i (Nat.zero_le _) hi.1,
      fun k hk => hmono (k + 1) i hk hi.1, hi.2, hB⟩
  have hFrame : (Goldilocks.Node.frame L.node).tree ⊆ HonestBlocks r :=
    fun _ hB => hSeen _ hB.1
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v i)).1
  have hF : L.node.fg.F ∈ L.node.fg.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  exact ⟨L.node.fg.F, hSeen _ hF, extends_of_tree_subset hFrame h⟩

end Consensus.EpbsGoldilocks

end
