module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.ForkChoice
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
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

/-- Lift finalized motion in the post-event store to the pending endpoints of the
honest refined run. The replay supplies the local path; child geometry supplies
the intervening payload status, which need not be the same on consecutive edges. -/
theorem runExtends_of_floor_advance {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {i : Nat} (honest : HonestCut r y (i + 1))
    (geometry : ∀ {P Q : Beacon (Fintype.card V)}, P ∈ HonestBlocks r → Q ∈ HonestBlocks r →
      Q.parent = some P.root → P.slot < Q.slot ∧ (Q.acPayload.parentPayload = none ∨
        Q.acPayload.parentPayload = some P.acPayload.bid.digest))
    (present : (Reads.atCut r y i).node.fg.F ∈ (Reads.atCut r y (i + 1)).node.fg.tree)
    (advance : Goldilocks.Anc (Reads.atCut r y (i + 1)).node.fg.tree
      (Reads.atCut r y i).node.fg.F (Reads.atCut r y (i + 1)).node.fg.F) :
    RunExtends r ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩
      ⟨(Reads.atCut r y (i + 1)).node.fg.F.root, .pending⟩ := by
  let F := (Reads.atCut r y i).node.fg.F
  let Ψ : Frame (Fintype.card V) := ⟨HonestBlocks r, F, ∅⟩
  have mono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have sub : (Reads.atCut r y (i + 1)).node.fg.tree ⊆ HonestBlocks r := by
    intro B hB
    exact ⟨y, i + 1, r.2.cutTime (i + 1), honest.1, mono 0 _ (Nat.zero_le _) honest.1,
      fun k hk => mono (k + 1) _ hk honest.1, honest.2, hB⟩
  have lift (B : Beacon (Fintype.card V))
      (h : Goldilocks.Anc (Reads.atCut r y (i + 1)).node.fg.tree F B) : Ψ.Anc F B := by
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact ih.tail ⟨sub he.1, sub he.2.1, he.2.2⟩
  exact ⟨F, sub present, extends_pending_of_anc
    (fun h => geometry h.1 h.2.1 h.2.2) (lift _ advance)⟩

end Consensus.EpbsGoldilocks

end
