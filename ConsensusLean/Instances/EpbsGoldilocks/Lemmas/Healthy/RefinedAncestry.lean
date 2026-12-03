module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.ForkChoice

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

end Consensus.EpbsGoldilocks

end
