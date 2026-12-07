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

/-- Shared envelope application retains queue backing when its handler retains
the pool. Newly queued entries already belong to the result pool. -/
theorem votePool_apply (st : State sp binding) origin r
    (h : ∀ q ∈ st.voteForwards, q.2.1 ∈ st.node.ac.pool q.2.1.slot)
    (hg : ∀ s, st.node.ac.pool s ⊆ r.1.ac.pool s) :
    ∀ q ∈ (apply st origin r).voteForwards,
      q.2.1 ∈ (apply st origin r).node.ac.pool q.2.1.slot := by
  intro q hq
  by_cases hold : q ∈ st.voteForwards
  · exact hg _ (h q hold)
  · exact (apply_voteForward_fresh st origin r q.1 q.2.1 q.2.2 hq hold).2.2

/-- Every queued vote carrier contains the exact evidence accepted by its verifier. -/
def QueuedChecked (S : Setup) {sp : AC.ACParams} (st : State sp S.vote) : Prop :=
  ∀ q ∈ st.voteForwards, ∃ z, q.2.2 = voteObj q.2.1 z ∧
    st.voteIO.check q.2.1.val (S.vote.voteRole q.2.1.slot) (encodeVote q.2.1) z = true

theorem queuedChecked_iff (S : Setup) {sp : AC.ACParams} (st : State sp S.vote) :
    QueuedChecked S st ↔
    ∀ q ∈ st.voteForwards, ∃ z, q.2.2 = voteObj q.2.1 z ∧
      st.voteIO.check q.2.1.val (S.vote.voteRole q.2.1.slot) (encodeVote q.2.1) z = true :=
  Iff.rfl

/-- The node's verifier accepts the token its own issuer gives for a vote of its own key. -/
def OwnChecks (S : Setup) {sp : AC.ACParams} (st : State sp S.vote) : Prop :=
  ∀ (m : AC.Vote sp.n) z, m.val = st.self → ownToken st.voteIO m = some z →
    st.voteIO.check m.val (S.vote.voteRole m.slot) (encodeVote m) z = true

theorem ownChecks_iff (S : Setup) (st : State sp S.vote) : OwnChecks S st ↔
    ∀ (m : AC.Vote sp.n) z, m.val = st.self → ownToken st.voteIO m = some z →
      st.voteIO.check m.val (S.vote.voteRole m.slot) (encodeVote m) z = true := by rfl

/-- Shared envelope application preserves the exact checked evidence of each
carrier, whether it comes from an own emission or a received message. -/
theorem queuedChecked_apply (S : Setup) (st : State sp S.vote) origin
    (r : NodeState (goldilocksNode sp) × List (Cut (goldilocksNode sp)))
    (h : QueuedChecked S st) (hown : OwnChecks S st)
    (hcuts : ∀ l, Cut.ac l ∈ r.2 → ∀ e ∈ l.emits, e.msg.val = st.self)
    (horig : ∀ (w : Wire sp.n S.vote) (v : AC.Vote sp.n), origin = some w →
      (∃ l, Cut.ac l ∈ r.2 ∧ l.call = .message v) →
      ∃ z, w = voteObj v z ∧
        st.voteIO.check v.val (S.vote.voteRole v.slot) (encodeVote v) z = true) :
    QueuedChecked S (apply st origin r) := by
  classical
  rintro ⟨t, v, w⟩ hq
  simp only [apply, List.mem_append] at hq
  obtain hq | hq := hq
  · exact h _ hq
  obtain ⟨u, hu, he⟩ := List.mem_filterMap.mp hq
  obtain ⟨w', hw', heq⟩ := Option.map_eq_some_iff.mp he
  cases heq
  have hcand := List.mem_dedup.mp (List.mem_filter.mp hu).1
  split_ifs at hw' with hown'
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hw'
    obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hown'
    cases c with
    | fg _ => cases hvc
    | ac l =>
      obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hvc
      exact ⟨z, rfl, hown _ z (hcuts l hc e hem) hz⟩
  · apply horig w v hw'
    obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hcand
    cases c with
    | fg _ => cases hvc
    | ac l =>
      rcases List.mem_append.mp hvc with hm | hm
      · refine ⟨l, hc, ?_⟩
        revert hm
        cases hcall : l.call <;> simp
        intro he
        exact he ▸ rfl
      · exact (hown' (List.mem_flatMap.mpr ⟨.ac l, hc, hm⟩)).elim

end Consensus.Goldilocks.Simulation
