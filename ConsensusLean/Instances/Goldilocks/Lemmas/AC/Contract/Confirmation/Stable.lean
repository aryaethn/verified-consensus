module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Confirmation

public section

/-! # The write footprints of confirmation -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

open Classical in
/-- The record update changes only `latestConfirmed`. -/
theorem updateLatestConfirmed_state (A : ACState sp.n) (Φ : Frm sp.n FGP) (C : Blk sp.n FGP) :
    updateLatestConfirmed sp A Φ C =
      { A with latestConfirmed := if AncR Φ C A.latestConfirmed then A.latestConfirmed
          else C.root } := by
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
  · split_ifs <;> simp only [updateLatestConfirmed_state]

end Consensus.Goldilocks.AC

end
