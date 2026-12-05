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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadReach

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

/-- Every stored lock target at an honest cut is comparable in the run with a frame node below
an event: the target is genesis (below the frame) or below an earlier event, and events agree. -/
private theorem lock_compatible (r : (epbsSystem ep V).Run) (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    {y : V} {k n : Nat} (hcut : HonestCut r y k) (hkn : k ≤ n) (hn : n ≤ r.2.events.length)
    {b c : Node}
    (hbΦ : ∃ X ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)).tree,
      X.root = b.root)
    (hcE : EventWithin r n c) (hbc : RunExtends r b c)
    (l : Lock) (hl : l ∈ (Reads.atCut r y k).node.ac.locks) : CompatibleNodes r b l.target := by
  have hv := hrun.1.1
  obtain ⟨-, -, hFmem, hanch, -⟩ := Family.frame_wellFormed_atCut r y k
  have hFb := hanch b hbΦ
  have hla := locksAnchored r hrun hsvc hfr y k hcut l hl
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
    have hrun_cmp := lock_compatible r hrun hsvc hfr hsafe hcut hkn hn hbΦ hcE hbc l hl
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

/-! ### The raw frame of an honest cut

The read (`Family`'s confirmed output) walks the raw frame and state, not their erasures. -/

private theorem eraseBlock_root' {n : Nat} (B : Beacon n) : (eraseBlock B).root = B.root := by
  cases B; rfl

/-- Refined paths of the erased frame are paths of the raw frame: erasure keeps roots and child
bindings. -/
private theorem extends_raw_of_erase {n : Nat} {Φ : Frame n} {x y : Node}
    (hxy : Extends (eraseFrame Φ) x y) : Extends Φ x y := by
  induction hxy with
  | refl => exact .refl
  | tail _ he ih =>
    refine ih.tail ?_
    obtain ⟨_, ⟨B, hB, rfl⟩, hr, hc⟩ := he
    refine ⟨B, hB, (eraseBlock_root' B).symm.trans hr, ?_⟩
    rcases hc with hc | ⟨hp, _, ⟨C, hC, rfl⟩, hCr, hbind⟩
    · exact Or.inl (by rw [← eraseBlock_root' B]; exact hc)
    · exact Or.inr ⟨hp, C, hC, (eraseBlock_root' C).symm.trans hCr, hbind⟩

variable (r : (epbsSystem ep V).Run) (y : V) (k : Nat) in
/-- The raw frame of a cut: finite, roots injective, holding its root, and anchored at it. -/
private theorem rawFrame_wellFormed :
    let Φ := Goldilocks.Node.frame (Reads.atCut r y k).node
    Φ.tree.Finite ∧ Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) Φ.tree ∧
      Φ.F ∈ Φ.tree ∧
      ∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) → Extends Φ ⟨Φ.F.root, .pending⟩ x := by
  intro Φ
  obtain ⟨hr, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)
  have hacc := Goldilocks.Store.accepted_tree _ _ _ _ hr
  obtain ⟨-, -, -, hanch, -⟩ := Family.frame_wellFormed_atCut r y k
  refine ⟨hacc.1.subset (fun _ h => h.1), fun X hX Y hY he => hacc.2.1.1 hX.1 hY.1 he,
    ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hr).1, .refl⟩, fun x ⟨X, hX, hXr⟩ => ?_⟩
  have h := hanch x ⟨eraseBlock X, ⟨X, hX, rfl⟩, (eraseBlock_root' X).trans hXr⟩
  have hF : (eraseFrame Φ).F.root = Φ.F.root := eraseBlock_root' _
  rw [hF] at h
  exact extends_raw_of_erase h

/-- **The anchor of the raw frame and state at an honest cut is comparable with a frame node
below an event** (the raw form of `anchor_comparable_atCut`). -/
theorem anchor_comparable_atCut_raw (r : (epbsSystem ep V).Run) (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    {y : V} {k n : Nat} (hcut : HonestCut r y k) (hkn : k ≤ n) (hn : n ≤ r.2.events.length)
    {b c : Node}
    (hbΦ : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = b.root)
    (hcE : EventWithin r n c) (hbc : RunExtends r b c) (t : Time) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) b
        (AC.anchor (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
          (Goldilocks.Node.frame (Reads.atCut r y k).node) t) ∨
      Extends (Goldilocks.Node.frame (Reads.atCut r y k).node)
        (AC.anchor (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
          (Goldilocks.Node.frame (Reads.atCut r y k).node) t) b := by
  obtain ⟨-, hR, -, hanch⟩ := rawFrame_wellFormed r y k
  have erased {x : Node}
      (hx : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root) :
      ∃ X ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)).tree,
        X.root = x.root := by
    obtain ⟨X, hX, hXr⟩ := hx
    exact ⟨eraseBlock X, ⟨X, hX, rfl⟩, (eraseBlock_root' X).trans hXr⟩
  have hlocks : ∀ l ∈ (Reads.atCut r y k).node.ac.locks,
      (Family.params (Reads.atCut r y k)).slot t ≤ l.expiry →
      (∃ B ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, B.root = l.target.root) →
      Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) b l.target ∨
        Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) l.target b := by
    intro l hl _ hlΦ
    rcases lock_compatible r hrun hsvc hfr hsafe hcut hkn hn (erased hbΦ) hcE hbc l hl with
      h1 | h1
    · exact Or.inl (extends_raw_of_erase
        (extends_frame_of_run hrun.1 hcut (erased hbΦ) (erased hlΦ) h1))
    · exact Or.inr (extends_raw_of_erase
        (extends_frame_of_run hrun.1 hcut (erased hlΦ) (erased hbΦ) h1))
  exact AC.anchor_comparable (sp := Family.params (Reads.atCut r y k))
    (A := (Reads.atCut r y k).node.ac) (t := t) (hanch b hbΦ)
    (fun l hl => AC.live_comparable hR hlocks hl)

/-- **The read cut's head covers a PENDING node below an event** (the `HeadCover` shape at cut
`k`): the node is below the finalized root, or it lies in the frame between the finalized root
and the output head. The anchor is comparable with the node (`anchor_comparable_atCut_raw`);
below the anchor the node is below the output head, and above it the output walk's per-step
conditions (`hStatus`, `hWin`, as in `outputHead_extends_of_path`) carry the walk to it. -/
theorem headCover_of_walk (r : (epbsSystem ep V).Run) (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    {y : V} {k n : Nat} (hcut : HonestCut r y k) (hkn : k ≤ n) (hn : n ≤ r.2.events.length)
    {b c : Node} (hb : b.status = .pending) (hcE : EventWithin r n c) (hbc : RunExtends r b c)
    (hin : RunExtends r b ⟨(Goldilocks.Node.frame (Reads.atCut r y k).node).F.root, .pending⟩ ∨
      ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = b.root)
    (hStatus : let L := Reads.atCut r y k
      let sp := Family.params L
      let A := L.node.ac
      let Φ := Goldilocks.Node.frame L.node
      let t := L.time
      ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ b → Extends Φ (AC.anchor sp A Φ t) ⟨B.root, .pending⟩ →
      chooseStatus Φ (AC.anchor sp A Φ t) (sp.slot t) B (AC.views sp A Φ t false)
        (AC.splitCount sp A Φ (sp.slot t) false B) (AC.domain sp A Φ Φ.tree) A.holds id
        (if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
          else AC.views sp A Φ t true) = st)
    (hWin : let L := Reads.atCut r y k
      let sp := Family.params L
      let A := L.node.ac
      let Φ := Goldilocks.Node.frame L.node
      let t := L.time
      let W := if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
        else AC.views sp A Φ t true
      ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ b → Extends Φ (AC.anchor sp A Φ t) ⟨B.root, st⟩ →
      AC.domain sp A Φ Φ.tree ⟨C.root, .pending⟩ ∧ (B ∉ Φ.viableHeads ∨ C.slot = sp.slot t ∨
        W.participants.card < 2 * W.score (Extends Φ ⟨C.root, .pending⟩) true) ∧
      ∀ D ∈ Φ.tree, D ≠ C → AC.domain sp A Φ Φ.tree ⟨D.root, .pending⟩ → ChildBinds B D st →
        (B ∉ Φ.viableHeads ∨ D.slot = sp.slot t ∨
          W.participants.card < 2 * W.score (Extends Φ ⟨D.root, .pending⟩) true) →
        W.score (Extends Φ ⟨D.root, .pending⟩) true <
          W.score (Extends Φ ⟨C.root, .pending⟩) true) :
    let L := Reads.atCut r y k
    let Φ := Goldilocks.Node.frame L.node
    RunExtends r b ⟨Φ.F.root, .pending⟩ ∨ (Extends Φ ⟨Φ.F.root, .pending⟩ b ∧
      Extends Φ b (AC.outputHead (Family.params L) L.node.ac Φ L.time)) := by
  intro L Φ
  rcases hin with h | hbΦ
  · exact Or.inl h
  obtain ⟨hTree, hR, hF, hanch⟩ := rawFrame_wellFormed r y k
  exact Or.inr ⟨hanch b hbΦ, outputHead_extends_of_comparable hTree hR hF hb
    (anchor_comparable_atCut_raw r hrun hsvc hfr hsafe hcut hkn hn hbΦ hcE hbc L.time)
    hStatus hWin⟩

end Consensus.EpbsGoldilocks

end
