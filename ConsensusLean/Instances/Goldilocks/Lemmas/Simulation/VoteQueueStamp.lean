module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape

public section

/-! # Vote-forward queue stamps

The publication envelope stamps fresh admissions with its current clock.
This kernel concerns only the shared envelope, not FG reachability or replay.
-/

namespace Consensus.Goldilocks.Simulation

open AsChainShape

variable {sp : AC.ACParams} {binding : VoteBinding}

/-- Every pending vote-forward entry belongs to the current sending clock. -/
def VoteQueueStamped (t : Time) (st : State sp binding) : Prop :=
  st.now = t ∧ ∀ q ∈ st.voteForwards, q.1 = t

theorem voteQueueStamped_iff (t : Time) (st : State sp binding) :
    VoteQueueStamped t st ↔ st.now = t ∧ ∀ q ∈ st.voteForwards, q.1 = t := by rfl

/-- A clock-preserving step retains stamping when each output entry is old
or stamped at that step's input clock. -/
theorem voteStamped_of_origin (t : Time) (st next : State sp binding)
    (h : VoteQueueStamped t st) (hclock : next.now = st.now)
    (horigin : ∀ q ∈ next.voteForwards, q ∈ st.voteForwards ∨ q.1 = st.now) :
    VoteQueueStamped t next := by
  rw [voteQueueStamped_iff] at h ⊢
  refine ⟨hclock.trans h.1, fun q hq => ?_⟩
  rcases horigin q hq with hold | hnew
  · exact h.2 q hold
  · exact hnew.trans h.1

/-- The shared handler envelope stamps every newly queued admission at its
input clock, independently of the FG implementation supplying its result. -/
theorem voteStamped_apply (t : Time) (st : State sp binding) origin r
    (h : VoteQueueStamped t st) : VoteQueueStamped t (apply st origin r) := by
  apply voteStamped_of_origin t st _ h (apply_now st origin r)
  intro q hq
  by_cases hold : q ∈ st.voteForwards
  · exact Or.inl hold
  · exact Or.inr (apply_voteForward_fresh st origin r q.1 q.2.1 q.2.2 hq hold).1

end Consensus.Goldilocks.Simulation
