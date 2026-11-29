module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Confirmation

public section

/-! # Confirmation write footprints -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-! ## Stock confirmation footprints

These footprints belong to the stock confirmation rule. They delimit writes but do not
abstract over a different confirmed-head policy; the values selected by that policy remain
in Spec. Untouched-field guarantees below do not prescribe any written value. -/

open Classical in
/-- The record update changes only `latestConfirmed`. -/
theorem updateLatestConfirmed_state (A : ACState sp.n) (Φ : Frm sp.n FGP) (C : Blk sp.n FGP) :
    updateLatestConfirmed sp A Φ C =
      { A with latestConfirmed := (updateLatestConfirmed sp A Φ C).latestConfirmed } := by
  unfold updateLatestConfirmed
  split_ifs <;> rfl

/-- A confirmation update can write the saved result, the record and the locks. -/
theorem updateConfirmation_state (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) (s : Nat) :
    let B := updateConfirmation sp A Φ t s
    B = { A with saved := B.saved, latestConfirmed := B.latestConfirmed, locks := B.locks } := by
  unfold updateConfirmation
  dsimp only
  split
  · rfl
  · split_ifs <;> first | rfl | rw [updateLatestConfirmed_state]

/-! ## Untouched fields -/

theorem updateLatestConfirmed_keeps {FGP : Type} {sp : ACParams}
    (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (C : Blk sp.n FGP) : (updateLatestConfirmed sp A Φ C).votedSlot = A.votedSlot ∧
      (updateLatestConfirmed sp A Φ C).restartTime = A.restartTime := by
  rw [updateLatestConfirmed_state]
  exact ⟨rfl, rfl⟩

theorem updateLatestConfirmed_keeps_locks {FGP : Type} {sp : ACParams}
    (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (C : Blk sp.n FGP) : (updateLatestConfirmed sp A Φ C).locks = A.locks := by
  rw [updateLatestConfirmed_state]

theorem updateConfirmation_keeps {FGP : Type} {sp : ACParams}
    (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)
    (s : Nat) : (updateConfirmation sp A Φ t s).votedSlot = A.votedSlot ∧
      (updateConfirmation sp A Φ t s).restartTime = A.restartTime := by
  rw [updateConfirmation_state]
  exact ⟨rfl, rfl⟩

end Consensus.Goldilocks.AC

end
