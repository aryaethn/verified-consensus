module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation.Stable
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Vote.Stable

public section

/-! # Stable laws of the AC tick handler -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-- A tick writes only the fields of the voting and confirmation phases. -/
theorem acOnTick_state (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    let B := (acOnTick sp self A Φ t).1
    B = { A with
      votedSlot := B.votedSlot, locks := B.locks, latestConfirmed := B.latestConfirmed,
      pool := B.pool, voteStamp := B.voteStamp, saved := B.saved } := by
  unfold acOnTick
  dsimp only
  split_ifs <;> (try rw [updateConfirmation_state]) <;> (try rw [tryVote_state]) <;> rfl

/-- A tick preserves the installed permission. -/
theorem acOnTick_mayVote_eq (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : (acOnTick sp self A Φ t).1.mayVote = A.mayVote := by
  have h := congrArg ACState.mayVote (acOnTick_state self A Φ t)
  exact h

/-- Any vote emitted at a tick passes the input permission gate. -/
theorem acOnTick_emission_permitted (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (t : Time) : ∀ e ∈ (acOnTick sp self A Φ t).2, A.mayVote e.msg.slot = true :=
  emits_mayVote self A Φ t .tick

end Consensus.Goldilocks.AC

end
