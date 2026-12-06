module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output

/-! # The raw walk at a healed read

Reader-state facts at an honest read cut used by the raw-head coverage of the healed read point
(`HealedHeadCovers`), stated for a general node `x` with its suppliers as premises: the live
anchor is comparable with `x` once every stored lock target held in the frame is comparable with
`x` in the run (`anchor_comparable_of_locks`); a node below the anchor is covered by the raw head
(`healedHeadCovers_of_anchor`), in particular a protected prefix (`healedHeadCovers_of_protected`).
-/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The anchor at an honest cut is comparable with a frame node comparable with every live
lock.** If `x`'s block is in the cut's frame and every stored lock, unexpired at `t` and rooted
in the frame, has its target comparable with `x` in the run, then `x` is comparable with the
anchor in the frame (live targets are frame prefixes of such targets). -/
theorem anchor_comparable_of_locks (hclean : CleanRun r) {y : V} {k : Nat}
    (hcut : HonestCut r y k) {x : Node}
    (hxΦ : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root)
    (t : Time)
    (hlocks : ∀ l ∈ (Reads.atCut r y k).node.ac.locks,
      (Family.params (Reads.atCut r y k)).slot t ≤ l.expiry →
      (∃ B ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, B.root = l.target.root) →
      NodesComparable r x l.target) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x
        (AC.anchor (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
          (Goldilocks.Node.frame (Reads.atCut r y k).node) t) ∨
      Extends (Goldilocks.Node.frame (Reads.atCut r y k).node)
        (AC.anchor (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
          (Goldilocks.Node.frame (Reads.atCut r y k).node) t) x := by
  obtain ⟨-, hR, -, hanch⟩ := rawFrame_wellFormed r y k
  have erased {z : Node}
      (hz : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = z.root) :
      ∃ X ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)).tree,
        X.root = z.root := by
    obtain ⟨X, hX, hXr⟩ := hz
    exact ⟨eraseBlock X, ⟨X, hX, rfl⟩, hXr⟩
  have hl : ∀ l ∈ (Reads.atCut r y k).node.ac.locks,
      (Family.params (Reads.atCut r y k)).slot t ≤ l.expiry →
      (∃ B ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, B.root = l.target.root) →
      Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x l.target ∨
        Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) l.target x := by
    intro l hl hexp hlΦ
    rcases nodesComparable_iff.mp (hlocks l hl hexp hlΦ) with h | h
    · exact Or.inl (extends_raw_of_erase
        (extends_frame_of_run hclean hcut (erased hxΦ) (erased hlΦ) h))
    · exact Or.inr (extends_raw_of_erase
        (extends_frame_of_run hclean hcut (erased hlΦ) (erased hxΦ) h))
  exact AC.anchor_comparable (sp := Family.params (Reads.atCut r y k))
    (A := (Reads.atCut r y k).node.ac) (t := t) (hanch x hxΦ)
    (fun l hl' => AC.live_comparable hR hl hl')

/-- **A node below the read cut's anchor is covered by the raw head** (the raw output extends
its anchor, `outputHead_extends_anchor`). -/
theorem healedHeadCovers_of_anchor {y : V} {k : Nat} {x : Node}
    (h : Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x
      (AC.anchor (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
        (Goldilocks.Node.frame (Reads.atCut r y k).node) (Reads.atCut r y k).time)) :
    HealedHeadCovers r y k x := by
  obtain ⟨-, -, hF, -⟩ := rawFrame_wellFormed r y k
  exact healedHeadCovers_iff.mpr (Or.inr (h.trans (outputHead_extends_anchor hF)))

/-- **A protected prefix is covered by the raw head**: by the finalized floor, or below the
anchor (`healedHeadCovers_of_anchor`). -/
theorem healedHeadCovers_of_protected {y : V} {k : Nat} {x : Node}
    (h : ProtectedPrefixAt r y k x) : HealedHeadCovers r y k x := by
  rcases protectedPrefixAt_iff.mp h with hF | ⟨-, -, ha⟩
  · exact healedHeadCovers_iff.mpr (Or.inl hF)
  · exact healedHeadCovers_of_anchor ha

end Consensus.EpbsGoldilocks

end
