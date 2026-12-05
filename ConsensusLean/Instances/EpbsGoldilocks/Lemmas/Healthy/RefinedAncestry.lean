module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.ForkChoice
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Lemmas.Model.Laws

public section

namespace Consensus.EpbsGoldilocks

/-- Recover the pending-to-pending path of a raw descent. Each raw edge must
have a valid slot and payload binding, and it determines its own status. -/
theorem extends_pending_of_anc {n : Nat} {Φ : Frame n} {B C : Beacon n}
    (childGeometry : ∀ {P Q : Beacon n}, Goldilocks.ParentIn Φ.tree P Q →
      P.slot < Q.slot ∧ (Q.acPayload.parentPayload = none ∨
        Q.acPayload.parentPayload = some P.acPayload.bid.digest))
    (h : Φ.Anc B C) : Extends Φ ⟨B.root, .pending⟩ ⟨C.root, .pending⟩ := by
  induction h with
  | refl => exact .refl
  | @tail P Q _ hp ih =>
    obtain ⟨hlt, hbind | hbind⟩ := childGeometry hp
    · have hsplit : RefinedEdge Φ ⟨P.root, .pending⟩ ⟨P.root, .empty⟩ :=
        ⟨P, hp.1, rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩
      exact (ih.tail hsplit).tail
        ⟨P, hp.1, rfl, Or.inr ⟨rfl, Q, hp.2.1, rfl, hp.2.2, hlt, hbind⟩⟩
    · have hsplit : RefinedEdge Φ ⟨P.root, .pending⟩ ⟨P.root, .full⟩ :=
        ⟨P, hp.1, rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩
      exact (ih.tail hsplit).tail
        ⟨P, hp.1, rfl, Or.inr ⟨rfl, Q, hp.2.1, rfl, hp.2.2, hlt, hbind⟩⟩

/-- Recover the pending-to-pending path of a raw descent in a bound subtree.
Each raw edge determines its own status. -/
theorem extends_pending_of_anc_sub {n : Nat} {Φ : Frame n} {T : Set (Beacon n)} {B C : Beacon n}
    (sub : T ⊆ Φ.tree) (bound : BoundTree T)
    (h : Goldilocks.Anc T B C) : Extends Φ ⟨B.root, .pending⟩ ⟨C.root, .pending⟩ := by
  induction h with
  | refl => exact .refl
  | @tail P Q _ hp ih =>
    obtain ⟨s, hs⟩ := boundTree_iff.mp bound Q hp.2.1 P hp.1 hp.2.2
    have hne : s ≠ .pending := by intro h; subst s; exact hs.2.2
    have hsplit : RefinedEdge Φ ⟨P.root, .pending⟩ ⟨P.root, s⟩ :=
      ⟨P, sub hp.1, rfl, Or.inl ⟨rfl, rfl, hne⟩⟩
    exact (ih.tail hsplit).tail ⟨P, sub hp.1, rfl, Or.inr ⟨rfl, Q, sub hp.2.1, rfl, hs⟩⟩

/-- Lift finalized motion in the post-event store to the pending endpoints of the
honest refined run. The native node-chain invariant supplies the child binding
on each edge of the replayed path. -/
theorem runExtends_of_floor_advance {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {i : Nat} (honest : HonestCut r y (i + 1))
    (bound : BoundTree (Reads.atCut r y (i + 1)).node.fg.tree)
    (hf : (Reads.atCut r y (i + 1)).node.fg.F ∈ (Reads.atCut r y (i + 1)).node.fg.tree)
    (advance : Goldilocks.Anc (Reads.atCut r y (i + 1)).node.fg.tree
      (Reads.atCut r y i).node.fg.F (Reads.atCut r y (i + 1)).node.fg.F) :
    RunExtends r ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩
      ⟨(Reads.atCut r y (i + 1)).node.fg.F.root, .pending⟩ := by
  let U := (Reads.atCut r y (i + 1)).node.fg
  have mono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have sub : U.tree ⊆ HonestBlocks r := by
    intro B hB
    exact ⟨y, i + 1, r.2.cutTime (i + 1), honest.1, mono 0 _ (Nat.zero_le _) honest.1,
      fun k hk => mono (k + 1) _ hk honest.1, honest.2, hB⟩
  exact ⟨U.F, sub hf, extends_pending_of_anc_sub sub bound advance⟩

end Consensus.EpbsGoldilocks

end
