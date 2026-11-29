module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation.Stable

public section

/-! # The write footprints of admission and voting -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-- Admission can write only the vote pool and receipt stamps. -/
theorem admitVote_state (A : ACState sp.n) (t : Time) (v : Vote sp.n) :
    admitVote sp A t v = { A with
      pool := (admitVote sp A t v).pool, voteStamp := (admitVote sp A t v).voteStamp } := by
  unfold admitVote
  split_ifs <;> rfl

/-- Voting can update the slot of the attempt, locks, record, pool and vote stamps. -/
theorem tryVote_state (self : Fin sp.n) (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    let B := (tryVote sp self A Φ t).1
    B = { A with
      votedSlot := B.votedSlot, locks := B.locks,
      latestConfirmed := B.latestConfirmed, pool := B.pool, voteStamp := B.voteStamp } := by
  unfold tryVote
  dsimp only
  split_ifs <;> try rfl
  all_goals
    dsimp only
    unfold optimisticConfirmation
    split <;> (try rw [updateLatestConfirmed_state]) <;> rw [admitVote_state]

end Consensus.Goldilocks.AC

end
