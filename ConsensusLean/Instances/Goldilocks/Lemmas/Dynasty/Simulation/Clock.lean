module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Envelope
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Reads
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Last clock write in the actual event sequence, including restarts and asleep ticks. -/
def lastClock (v : V) : Nat → Time
  | 0 => 0
  | i + 1 => match rho.events[i]? with
    | some (.tick u t) | some (.restart u t) => if u = v then t else lastClock v i
    | _ => lastClock v i

theorem lastClock_zero (v : V) : lastClock S epochOf rho v 0 = 0 := by rfl

theorem lastClock_succ (v : V) (i : Nat) : lastClock S epochOf rho v (i + 1) =
    match rho.events[i]? with
    | some (.tick u t) | some (.restart u t) => if u = v then t else lastClock S epochOf rho v i
    | _ => lastClock S epochOf rho v i := by rfl

private abbrev Identity (k : Fin (Fintype.card V)) (t : Time)
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) :=
  ((st.1 hn).envelope.self, (st.1 hn).envelope.now) = (k, t)

omit [DecidableEq V] in
private theorem record_identity (k t)
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) o hs
    (h : Identity S epochOf hn k t st) :
    Identity S epochOf hn k t
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
            st o
        hs) :=
  (recordOwn_identity (st.1 hn) o hs).trans h

omit [DecidableEq V] in
private theorem act_identity (k t)
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : Identity S epochOf hn k t st) :
    Identity S epochOf hn k t
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
            d).1 := by
  cases d with
  | act s r => exact h
  | propose s hs =>
    dsimp only [Identity, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact (propose_identity _ _ _ s).trans h
  | pollPropose u =>
    dsimp only [Identity, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact (nodeTick_identity _ _ _).trans h
  | poll u =>
    dsimp only [Identity, protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact (pollBatch_identity _ _ (u : Time)).trans h

/-- Every node keeps its engine key and the last time the engine wrote its clock.
No validity, honesty, horizon or collision premise is needed. -/
theorem engine_identity (v : V) (i : Nat) :
    ((stateAt S epochOf rho hn v i).envelope.self, (stateAt S epochOf rho hn v i).envelope.now) =
      (rho.ownKey v, lastClock S epochOf rho v i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases he : rho.events[i]? with
    | none =>
      simpa only [stateAt, Model.Run.stateBefore, List.take_add_one, he,
        Option.toList_none, List.append_nil, lastClock] using ih
    | some ev =>
      rw [show stateAt S epochOf rho hn v (i + 1) = (rho.step (rho.stateBefore i) ev v).st.1 hn
        from congrArg (fun w => (w v).st.1 hn) (rho.stateBefore_succ he)]
      cases ev with
      | tick u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self, lastClock, he, ite_true]
          apply rho.tick_invariant (Identity S epochOf hn (rho.ownKey v) t) _ v t
          · intro st d _ hd
            exact act_identity S epochOf hn _ _ st d hd
          · intro st o hs _ hr
            exact record_identity S epochOf hn _ _ st o hs hr
          · exact congrArg (fun p => (p.1, t)) ih
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv),
            lastClock, he, ite_false, huv] using ih
      | deliver u o t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self, lastClock, he]
          apply rho.deliver_invariant
            (Identity S epochOf hn (rho.ownKey v) (lastClock S epochOf rho v i)) _ v o t
          · intro st d _ hd
            exact act_identity S epochOf hn _ _ st d hd
          · intro st o hs _ hr
            exact record_identity S epochOf hn _ _ st o hs hr
          · exact (process_identity _ o _).trans ih
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv), lastClock, he] using ih
      | restart u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self, lastClock, he, ite_true]
          exact restore_identity _ _ _ _ _
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv),
            lastClock, he, ite_false, huv] using ih

theorem self_eq_ownKey (v : V) (i : Nat) :
    (stateAt S epochOf rho hn v i).envelope.self = rho.ownKey v :=
  congrArg Prod.fst (engine_identity S epochOf rho hn v i)

theorem now_eq_lastClock (v : V) (i : Nat) :
    (stateAt S epochOf rho hn v i).envelope.now = lastClock S epochOf rho v i :=
  congrArg Prod.snd (engine_identity S epochOf rho hn v i)

/-- A node's retained clock is bounded by the current event time on a valid schedule.
Unlike clock equality, this transport needs time ordering and nonnegative event times. -/
theorem now_le_event (hv : rho.ExecutionValid) (v : V) {i : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) : (stateAt S epochOf rho hn v i).envelope.now ≤ e.time := by
  rw [now_eq_lastClock]
  have bound : ∀ j ≤ i, lastClock S epochOf rho v j ≤ e.time := by
    intro j
    induction j with
    | zero =>
      intro _
      exact (hv.in_horizon e (List.mem_of_getElem? he)).1
    | succ j ih =>
      intro hj
      rw [lastClock_succ]
      have prev := ih (by omega)
      cases hj' : rho.events[j]? with
      | none => exact prev
      | some ej =>
        have htime : ej.time ≤ e.time := by
          have hi := (List.getElem?_eq_some_iff.mp he).1
          have hlt : j < i := by omega
          have hsorted := List.pairwise_iff_getElem.mp hv.sorted j i (by omega) hi hlt
          rw [List.getElem?_eq_getElem hi] at he
          rw [List.getElem?_eq_getElem (by omega)] at hj'
          cases he
          cases hj'
          exact hsorted.elim le_of_lt (fun h => le_of_eq h.1)
        cases ej <;> simp only
        · split <;> assumption
        · exact prev
        · split <;> assumption
  exact bound i le_rfl

end Consensus.Goldilocks.Dynasty.Simulation

end
