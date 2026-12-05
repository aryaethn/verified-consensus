module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLog
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # A seen AC message was processed by an earlier message call

Each event's call log records every authentic AC message that the event adds to the protocol's
`seen` list (`eventLog_seenLogged`). Since `seen` starts empty, an authentic AC message in `seen`
at a cut was processed by a `message` call at an earlier event (`msgCallAt_of_seen`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

theorem eventLog_seenLogged (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    SeenLogged (Reads.atCut r y k) (Reads.atCut r y (k+1)) (eventLog r y k) := by
  unfold Reads.atCut eventLog
  cases he : r.2.events[k]? with
  | none =>
    have hw : r.2.stateBefore (k + 1) = r.2.stateBefore k := by
      simp [Model.Run.stateBefore, List.take_add_one, he]
    rw [hw]
    exact SeenLogged.refl _ _
  | some e =>
    rw [r.2.stateBefore_succ he]
    cases e with
    | tick v t =>
      by_cases hy : y = v
      · subst hy
        simp only [Model.Run.step, Function.update_self, ite_true]
        rw [← tickLog_state]
        exact tickLog_seenLogged r.2 _ y t
      · simp only [Model.Run.step, Function.update_of_ne hy, hy, ite_false]
        exact SeenLogged.refl _ _
    | deliver v o t =>
      by_cases hy : y = v
      · subst hy
        simp only [Model.Run.step, Function.update_self, ite_true]
        rw [← deliverLog_state]
        exact deliverLog_seenLogged r.2 _ y o t
      · simp only [Model.Run.step, Function.update_of_ne hy, hy, ite_false]
        exact SeenLogged.refl _ _
    | restart v t =>
      by_cases hy : y = v
      · subst hy
        simp only [Model.Run.step, Function.update_self, ite_true]
        exact restartLog_seenLogged r.2 _ y t
      · simp only [Model.Run.step, Function.update_of_ne hy, hy, ite_false]
        exact SeenLogged.refl _ _

theorem lt_length_of_mem_eventLog {r : (epbsSystem ep V).Run} {y : V} {k : Nat} {e}
    (he : e ∈ eventLog r y k) : k < r.2.events.length := by
  by_contra h
  have : r.2.events[k]? = none := List.getElem?_eq_none (Nat.le_of_not_lt h)
  simp [eventLog, this] at he

/-- An authentic AC message in `seen` at cut `k` was processed by a message call before `k`. -/
theorem msgCallAt_of_seen (r : (epbsSystem ep V).Run) (y : V) {k : Nat}
    {o : Object (Fintype.card V)} (ho : o ∈ (Reads.atCut r y k).seen)
    {m : Message (Fintype.card V)} (hm : o.msg = .data (.ac m)) (ha : authentic o m) :
    ∃ k' < k, MsgCallAt r y k' m := by
  induction k with
  | zero =>
    exact absurd ho List.not_mem_nil
  | succ k ih =>
    by_cases hk : o ∈ (Reads.atCut r y k).seen
    · obtain ⟨k', hk', h⟩ := ih hk
      exact ⟨k', Nat.lt_succ_of_lt hk', h⟩
    · obtain ⟨e, he, ℓ, hc, hl⟩ :=
        (seenLogged_iff _ _ _).mp (eventLog_seenLogged r y k) o ho hk m hm ha
      exact ⟨k, Nat.lt_succ_self k, ℓ, ⟨lt_length_of_mem_eventLog he, e, he, hc⟩, Or.inl hl⟩

end Consensus.EpbsGoldilocks

end
