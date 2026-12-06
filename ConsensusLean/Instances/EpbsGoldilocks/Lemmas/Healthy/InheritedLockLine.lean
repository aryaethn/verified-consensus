module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.PriorWalkProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.WalkHeadWitness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun

/-! # An inherited lock lies on the line of a viable prior-walk block

Every lock left by `unlock` at a native walk is a live lock, possibly moved down its own line.
A live target is in the domain of the whole frame tree, so its block has a viable head above it:
the target is below that head's PENDING node, or (a refined target at a viable head itself) it is
the head's own refined node (`unlock_lock_below_viable`). For the retained prior native walk of a
HEAD cast this places every node below the inherited lock on the line of a viable block of the
prior call store, in the run (`inherited_lock_below_viable`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- **A whole-frame domain node is below a viable head**: below the PENDING node of a viable
head `W`, or a refined node of a viable head itself. -/
theorem domain_below_viable {A : State sp.n} {Φ : Frame sp.n} (hBound : BoundTree Φ.tree)
    {x : Node} (hd : AC.domain sp A Φ Φ.tree x) :
    ∃ W ∈ Φ.tree, W ∈ Φ.viableHeads ∧ (Extends Φ x ⟨W.root, .pending⟩ ∨
      ∃ st, st ≠ .pending ∧ x = ⟨W.root, st⟩) := by
  obtain ⟨B, ⟨hB, -, W, hW, hWv, hBW⟩, hBr, hcase⟩ := hd
  have hT : x = ⟨B.root, x.status⟩ := by
    obtain ⟨tr, ts⟩ := x; change B.root = tr at hBr; subst hBr; rfl
  rcases hcase with hp | ⟨-, hv | ⟨C, ⟨hC, -, W', hW', hW'v, hCW'⟩, hbind⟩⟩
  · refine ⟨W, hW, hWv, Or.inl ?_⟩
    rw [hT, hp]
    exact extends_pending_of_anc_bound hBound hBW
  · by_cases hp : x.status = .pending
    · exact ⟨B, hB, hv, Or.inl (by rw [hT, hp])⟩
    · exact ⟨B, hB, hv, Or.inr ⟨x.status, hp, hT⟩⟩
  · refine ⟨W', hW', hW'v, Or.inl ?_⟩
    have e : RefinedEdge Φ ⟨B.root, x.status⟩ ⟨C.root, .pending⟩ :=
      ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩
    rw [hT]
    exact (Relation.ReflTransGen.single e).trans (extends_pending_of_anc_bound hBound hCW')

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A node below a lock left by a prior native call's `unlock` is on the line of a viable block
of that call's store**, in the run. Let `k` be a lock of `unlock` at the honest call `(y, i, p)`
(frame `Φ'`, the erased call store) and `aq` below `k.target` in the run. Either `k` fell to the
call's floor, or `k.target` is below a node `x` of the whole-frame domain (`k`'s live clip,
`unlocked_lock_domain_clip`), and some viable block `W` of the call store above its finalized tip
has `aq` below `⟨W, PENDING⟩`, or `x` is a refined node of `W` itself with `aq` below `x`. -/
theorem inherited_lock_below_viable (hv : (epbsSystem ep V).Valid r) {y : V} {i p : Nat}
    (hil : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    {A : State (Fintype.card V)} {t : Time} {Vd : Declaration (Fintype.card V) Node} {batch : Nat}
    {k : Lock} (hk : k ∈ (AC.unlock (Family.params (Reads.atCut r y i)) A
      (eraseFrame (fgBeforeCall r y i p).toFrame) t Vd batch).locks)
    {aq : Node} (hak : RunExtends r aq k.target) :
    let st := fgBeforeCall r y i p
    let Φ := eraseFrame st.toFrame
    k.target = ⟨st.F.root, .pending⟩ ∨
      ∃ x, AC.domain (Family.params (Reads.atCut r y i)) A Φ Φ.tree x ∧ Extends Φ k.target x ∧
        ∃ W ∈ st.tree, st.Anc st.F W ∧ st.IsViable W ∧
          (RunExtends r aq ⟨W.root, .pending⟩ ∨
            ∃ s', s' ≠ .pending ∧ x = ⟨W.root, s'⟩ ∧ RunExtends r aq x) := by
  intro st Φ
  have hsub : st.tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hil hy
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hF := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have lift {x z : Node} (h : Extends Φ x z) : RunExtends r x z :=
    ⟨st.F, hsub hF, extends_of_erase (Ψ := st.toFrame) (fun _ h => hsub h.1) h⟩
  have hb : BoundTree st.tree := by
    have hN := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (i + 1))).2.1
    have hs := (fgBeforeCall_tree_bounds (r := r) y i p).2
    exact boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hN C (hs hC) P (hs hP)
  have hbΦ : BoundTree Φ.tree := boundTree_erase (boundTree_iff.mpr fun C hC P hP hp =>
    boundTree_iff.mp hb C hC.1 P hP.1 hp)
  rcases unlocked_lock_domain_clip hk with h | ⟨x, hx, hkx⟩
  · exact Or.inl h
  refine Or.inr ⟨x, hx, hkx, ?_⟩
  obtain ⟨W', -, ⟨W, ⟨hW, hFW, hWv⟩, rfl⟩, hcase⟩ := domain_below_viable hbΦ hx
  refine ⟨W, hW, hFW, hWv, ?_⟩
  have hax : RunExtends r aq x := runExtends_trans hak (lift hkx)
  rcases hcase with h | ⟨s', hs', hxW⟩
  · exact Or.inl (runExtends_trans hax (lift h))
  · exact Or.inr ⟨s', hs', hxW, hax⟩

end Consensus.EpbsGoldilocks

end
