module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC

/-! # Settlement replay and payment erasure -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

theorem eraseBlock_idem (B : Beacon n) : eraseBlock (eraseBlock B) = eraseBlock B := by
  rfl

private theorem eraseBlock_image_idem (s : Set (Beacon n)) :
    eraseBlock '' (eraseBlock '' s) = eraseBlock '' s := by
  rw [Set.image_image]
  simp only [eraseBlock_idem]

theorem eraseFrame_idem (Φ : Frame n) : eraseFrame (eraseFrame Φ) = eraseFrame Φ := by
  cases Φ
  simp only [eraseFrame, eraseBlock_image_idem, eraseBlock_idem]

theorem eraseState_idem (A : State n) : eraseState (eraseState A) = eraseState A := by
  have h : Prod.map (eraseBlock (n := n)) (id (α := Time)) ∘ Prod.map eraseBlock id =
      Prod.map eraseBlock id := by
    funext x
    cases x
    rfl
  cases A
  simp only [eraseState, List.map_map, h]

section Replay

variable (opening : Fin n → Int) (signed : Envelope n → Prop) (digest : Nat → Nat)
  (committee : Nat → Finset (Fin n)) (verified : HeadVote n → Prop)
  (evidence : Nat → List (PaymentEvidence n))

end Replay

end Consensus.EpbsGoldilocks

end
