module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Lemmas.Model.Laws

/-! # The anchor at an honest cut is comparable with what lies below an event

Under the Sleepy invariant every stored lock target at an honest cut is genesis or below an
earlier confirmation event (`locksAnchored`, stock `SleepyInvariantUpTo.locks`,
`Goldilocks/Lemmas/Growing/Sleepy/Node/Defs.lean:157`). Events are pairwise comparable
(the `EventSafety` premise). So a node `b` of the honest frame below an event is comparable
with every stored lock target, hence with every live target (`AC.live_comparable`), hence with
the anchor (`AC.anchor_comparable`). This holds at any read time: no lock needs to exist, so no
committee bound is used. It generalises `regular_not_vetoed` (`SleepyRows/Adopt.lean`) from a
confirmation to anything below one. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The anchor at an honest cut is comparable, in the frame, with a frame node below an
event.** Any read time `t`; the event may be up to `n` with `k ≤ n ≤ length`. -/
theorem anchor_comparable_atCut (r : (epbsSystem ep V).Run) (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    {y : V} {k n : Nat} (hcut : HonestCut r y k) (hkn : k ≤ n) (hn : n ≤ r.2.events.length)
    {b c : Node}
    (hbΦ : ∃ X ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)).tree,
      X.root = b.root)
    (hcE : EventWithin r n c) (hbc : RunExtends r b c) (t : Time) :
    Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) b
        (AC.anchor (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
          (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) t) ∨
      Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node))
        (AC.anchor (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
          (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) t) b := by
  have hv := hrun.1.1
  obtain ⟨-, hR, hFmem, hanch, -⟩ := Family.frame_wellFormed_atCut r y k
  have hFb := hanch b hbΦ
  have hlocks : ∀ l ∈ (eraseState (Reads.atCut r y k).node.ac).locks,
      (Family.params (Reads.atCut r y k)).slot t ≤ l.expiry →
      (∃ B ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)).tree,
        B.root = l.target.root) →
      Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) b l.target ∨
        Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) l.target b := by
    intro l hl _ hlΦ
    have hla := locksAnchored r hrun hsvc hfr y k hcut l hl
    have hrun_cmp : CompatibleNodes r b l.target := by
      rcases hla with hg | ⟨x, hx, hlx⟩
      · -- the target is genesis, below every node of the frame
        right
        obtain ⟨QZ, hQZ, hZe⟩ := hFmem
        have hg' := genesis_le_store hv hcut hQZ.1
        rw [hg]
        refine RunExtends.trans hg' ⟨eraseBlock QZ, frame_honest hv hcut _ ⟨QZ, hQZ, rfl⟩, ?_⟩
        refine extends_mono (Ψ := ⟨HonestBlocks r, eraseBlock QZ, ∅⟩) (frame_honest hv hcut) ?_
        have hzr : (eraseBlock QZ).root =
            (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)).F.root :=
          congrArg Goldilocks.Block.root hZe
        rw [show (⟨QZ.root, .pending⟩ : Node) = ⟨(eraseFrame (Goldilocks.Node.frame
          (Reads.atCut r y k).node)).F.root, .pending⟩ from by
            rw [← hzr]; rfl]
        exact hFb
      · have hx' : EventWithin r n x := by
          obtain ⟨y', j, p', hj, hy', hc'⟩ := hx
          exact ⟨y', j, p', by omega, hy', hc'⟩
        rcases hsafe n x c hn hx' hcE with hxc | hcx
        · exact run_extends_total hrun.1 hbc (RunExtends.trans hlx hxc)
        · exact run_extends_total hrun.1 (RunExtends.trans hbc hcx) hlx
    rcases hrun_cmp with h1 | h1
    · exact Or.inl (extends_frame_of_run hrun.1 hcut hbΦ hlΦ h1)
    · exact Or.inr (extends_frame_of_run hrun.1 hcut hlΦ hbΦ h1)
  exact AC.anchor_comparable (sp := Family.params (Reads.atCut r y k))
    (A := eraseState (Reads.atCut r y k).node.ac) (t := t) hFb
    (fun l hl => AC.live_comparable hR hlocks hl)

/-- **The run form**: the anchor at an honest cut and a frame node below an event are
comparable in the run. -/
theorem anchor_nodesComparable_atCut (r : (epbsSystem ep V).Run) (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    {y : V} {k n : Nat} (hcut : HonestCut r y k) (hkn : k ≤ n) (hn : n ≤ r.2.events.length)
    {b c : Node}
    (hbΦ : ∃ X ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)).tree,
      X.root = b.root)
    (hcE : EventWithin r n c) (hbc : RunExtends r b c) (t : Time) :
    NodesComparable r b
      (AC.anchor (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
        (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) t) := by
  have hv := hrun.1.1
  obtain ⟨-, -, hFmem, -, -⟩ := Family.frame_wellFormed_atCut r y k
  have lift {a d : Node}
      (h : Extends (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)) a d) :
      RunExtends r a d :=
    ⟨_, frame_honest hv hcut _ hFmem,
      extends_mono (Ψ := ⟨HonestBlocks r, _, ∅⟩) (frame_honest hv hcut) h⟩
  rcases anchor_comparable_atCut r hrun hsvc hfr hsafe hcut hkn hn hbΦ hcE hbc t with h | h
  · exact nodesComparable_iff.mpr (Or.inl (lift h))
  · exact nodesComparable_iff.mpr (Or.inr (lift h))

end Consensus.EpbsGoldilocks

end
