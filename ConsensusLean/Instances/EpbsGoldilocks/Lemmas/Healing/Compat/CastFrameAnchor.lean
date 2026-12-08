module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame

/-! # The frame of an emitting tally is anchored at its finalized root

L1a of the start-prefix pair: a tally that emitted a HEAD reads the erased frame of its logged AC
call (`Family.mem_talliesAt_frame`), which is the frame of the FG store replayed to that call
(`acCall_frame_eq_replay`). That store lies inside the next cut's store, whose blocks bind a
status to their parents (the node chain), so every node rooted in the frame extends the PENDING
node of the frame's finalized block (`AC.erase_anchored`). In particular the current proposal's
PENDING node, once its beacon is in the cast frame, is above the finalized root there. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An emitting tally's frame is anchored.** For a tally `q` recorded by `y` at event `i` with
an emitted HEAD, every node rooted in `q.frame` extends `⟨q.frame.F.root, PENDING⟩` there. -/
theorem castFrame_anchored (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) {x : Node}
    (hx : ∃ B ∈ q.frame.tree, B.root = x.root) :
    Extends q.frame ⟨q.frame.F.root, .pending⟩ x := by
  obtain ⟨e, he, ℓ, hc, -, hfr⟩ := Family.mem_talliesAt_frame hv hq hh
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  have hℓ := acCall_frame_eq_replay hp hc
  rw [hfr, hℓ] at hx ⊢
  have hb : BoundTree (fgBeforeCall r y i p).tree := by
    have hN := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (i + 1))).2.1
    have hsub := (fgBeforeCall_tree_bounds (r := r) y i p).2
    exact boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hN C (hsub hC) P (hsub hP)
  exact AC.erase_anchored hb x hx

/-- **L1a: the current proposal is above the cast frame's finalized root**, once its beacon is
in the frame of the emitting cast tally. -/
theorem proposal_above_castRoot (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) {Q : Beacon (Fintype.card V)}
    (hQ : ∃ B ∈ q.frame.tree, B.root = Q.root) :
    Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨Q.root, .pending⟩ :=
  castFrame_anchored hv hq hh hQ

/-- The finalized block of an emitting tally's frame is in the frame. -/
theorem castFrame_F_mem (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) : q.frame.F ∈ q.frame.tree := by
  obtain ⟨e, he, ℓ, hc, -, hfr⟩ := Family.mem_talliesAt_frame hv hq hh
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  rw [hfr, acCall_frame_eq_replay hp hc]
  exact AC.erase_F_mem (reachable_fgBeforeCall (r := r) y i p)

/-- **The finalized-root origin of the proposer's anchor.** The raw walk head of an emitting cast
is above the PENDING node of the cast frame's finalized block: the walk starts at its recorded
anchor, which is rooted in the frame (`AC.anchor_root`) and so above that node
(`castFrame_anchored`). When the proposer's anchor `ap` is the PENDING node of the same finalized
root, this is `ap ⪯` the raw walk head with no edge input. -/
theorem walk_above_castRoot (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h)
    {A : State (Fintype.card V)} (hA : WalkInput (Family.params (Reads.atCut r y i)) q false A)
    {aq : Node} {dq : Node → Prop} (hqd : q.walkDomain = some (aq, dq)) :
    Extends q.frame ⟨q.frame.F.root, .pending⟩
      (AC.walk (Family.params (Reads.atCut r y i)) A q.frame q.time false).2.1 := by
  obtain ⟨-, haq, hw⟩ := walk_head_eq hA hqd
  have hF := castFrame_F_mem hv hq hh
  have har : ∃ B ∈ q.frame.tree, B.root = aq.root := by
    rw [haq]; exact AC.anchor_root (sp := Family.params (Reads.atCut r y i)) (Φ := q.frame) hF
  obtain ⟨hB, hBr⟩ := AC.beacon_spec (sp := Family.params (Reads.atCut r y i)) har
  have hstart := headWalk_extends (Φ := q.frame) aq
    ((Family.params (Reads.atCut r y i)).slot q.time)
    q.heads q.heads (AC.splitCount (Family.params (Reads.atCut r y i)) A q.frame
      ((Family.params (Reads.atCut r y i)).slot q.time) false) dq A.holds
    q.frame.tree.ncard _ aq.status hB
  rw [hBr] at hstart
  rw [hw]
  exact (castFrame_anchored hv hq hh har).trans hstart

end Consensus.EpbsGoldilocks

end
