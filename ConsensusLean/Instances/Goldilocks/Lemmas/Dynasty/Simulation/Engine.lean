module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Operations
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Reads
public import ConsensusLean.Lemmas.Model.Candidates

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private abbrev Reached
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) :=
  Store.Reachable AsChainShape.encodeAC (goldilocksNode (S.params (pubOf E) hn)).genesisPayload
    (st.1 hn).fg

omit [DecidableEq V] in
private theorem record_reached
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (hs : List (Blocks.Header Info × Nat)) (h : Reached S epochOf hn st) :
    Reached S epochOf hn
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
            st o
        hs) := by
  exact recordOwn_reachable _ _ o hs h

omit [DecidableEq V] in
private theorem act_reached
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : Reached S epochOf hn st) :
    Reached S epochOf hn
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
            d).1 := by
  cases d with
  | propose s hs =>
    dsimp only [Reached, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    simpa only [AsChainShape.nodeOps, propose_fg] using h
  | act s k => exact h
  | pollPropose t =>
    dsimp only [Reached, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    simpa only [AsChainShape.nodeOps, nodeTick_fg] using h
  | poll t =>
    dsimp only [Reached, protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact pollBatch_reachable _ _ _ (t : Time) h

omit [DecidableEq V] in
private theorem tick_reached
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (v : V) (t : Time) (h : Reached S epochOf hn nd.st) :
    Reached S epochOf hn (rho.tick nd v t).1.st := by
  apply rho.tick_invariant (Reached S epochOf hn) nd v t
  · intro st d _ hd
    exact act_reached S epochOf hn st d hd
  · intro st o hs _ hr
    exact record_reached S epochOf hn st o hs hr
  · exact h

omit [DecidableEq V] in
private theorem deliver_reached
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (v : V) (o :
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
        (t : Time)
    (h : Reached S epochOf hn nd.st) :
    Reached S epochOf hn (rho.deliver nd v o t).1.st := by
  apply rho.deliver_invariant (Reached S epochOf hn) nd v o t
  · intro st d _ hd
    exact act_reached S epochOf hn st d hd
  · intro st o hs _ hr
    exact record_reached S epochOf hn st o hs hr
  · exact process_reachable _ _ _ o h

/-- Every actual engine store is dynasty-reachable, without a fault or collision premise. -/
theorem engine_reachable (v : V) (i : Nat) :
    Store.Reachable AsChainShape.encodeAC
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload
      (stateAt S epochOf rho hn v i).fg := by
  have step : ∀ w, (∀ v, Reached S epochOf hn (w v).st) →
      ∀ e v, Reached S epochOf hn (rho.step w e v).st := by
    intro w hw e v
    cases e with
    | tick u t =>
      by_cases he : u = v
      · subst v
        simpa only [Model.Run.step, Function.update_self] using
          tick_reached S epochOf rho hn (w u) u t (hw u)
      · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using hw v
    | deliver u o t =>
      by_cases he : u = v
      · subst v
        simpa only [Model.Run.step, Function.update_self] using
          deliver_reached S epochOf rho hn (w u) u o t (hw u)
      · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using hw v
    | restart u t =>
      by_cases he : u = v
      · subst v
        simp only [Model.Run.step, Function.update_self]
        exact hw u
      · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using hw v
  have init : ∀ v, Reached S epochOf hn (rho.initWorld v).st := fun _ => .refl
  have fold : ∀ (es : List (Model.Event V
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object))
      (w : V → Model.Node
          (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)),
      (∀ v, Reached S epochOf hn (w v).st) →
      ∀ v, Reached S epochOf hn ((es.foldl rho.step w) v).st := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih => exact fun w h => ih _ (step w h e)
  exact fold (rho.events.take i) rho.initWorld init v

end Consensus.Goldilocks.Dynasty.Simulation

end
