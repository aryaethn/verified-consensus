module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Engine
import ConsensusLean.Lemmas.Model.Objects

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

section Handlers
variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
  (Q : Store sp.toParams (AC.Payload sp.n) R → Prop)
  (hb : ∀ st B st', Q st → Store.onBlock AsChainShape.encodeAC st B = some st' → Q st')
  (hat : ∀ st a, Q st → Q { st with toStore := st.toStore.onAttestation a })

include hb hat

omit hat in
private theorem block_keeps (self : Fin sp.n) (node : NodeState (goldilocksNode sp) R)
    (t : Time) (B : Blk sp) (h : Q node.fg) :
    Q (Node.onBlock AsChainShape.encodeAC self node t B).1.fg := by
  classical
  unfold Node.onBlock
  split
  · exact h
  · split
    · exact h
    · exact hb _ _ _ h ‹_›

private theorem one_keeps (io : VoteAuth sp.n binding) (st : AsChainShape.State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) (h : Q st.fg) :
    Q (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · exact block_keeps Q hb _ st.node _ _ h
  · exact h
  · exact hat _ _ h
  · exact h

omit hb hat
mutual
private theorem visit_keeps (Q : Store sp.toParams (AC.Payload sp.n) R → Prop)
    (hb : ∀ st B st', Q st → Store.onBlock AsChainShape.encodeAC st B = some st' → Q st')
    (hat : ∀ st a, Q st → Q { st with toStore := st.toStore.onAttestation a })
    (io : VoteAuth sp.n binding) (st : AsChainShape.State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) (h : Q st.fg) :
    Q (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact one_keeps Q hb hat io st hs _ h
    · exact visits_keep Q hb hat io _ hs cs (one_keeps Q hb hat io st hs _ h)

private theorem visits_keep (Q : Store sp.toParams (AC.Payload sp.n) R → Prop)
    (hb : ∀ st B st', Q st → Store.onBlock AsChainShape.encodeAC st B = some st' → Q st')
    (hat : ∀ st a, Q st → Q {st with toStore := st.toStore.onAttestation a})
    (io : VoteAuth sp.n binding) (st : AsChainShape.State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (os : List (Wire sp.n binding)) (h : Q st.fg) :
    Q (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).fg := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact visits_keep Q hb hat io _ hs os (visit_keeps Q hb hat io st hs o h)
end

include hb hat
/-- Any store invariant kept by the two dynasty handlers survives receipt traversal. -/
theorem process_keeps (st : AsChainShape.State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) (h : Q st.fg) :
    Q (AsChainShape.process st o hs).fg := visit_keeps Q hb hat _ st hs o h

omit hat in
/-- Own admission runs the same handler invariant. -/
theorem recordOwn_keeps (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat)) (h : Q st.fg) :
    Q (AsChainShape.recordOwn st o hs).fg := by
  unfold AsChainShape.recordOwn
  split
  · exact h
  · unfold NodeAsChainShape.recordBlock
    split
    · exact block_keeps Q hb _ st.node _ _ h
    · exact h
  · exact h

omit hb in
private theorem update_keeps (st : AsChainShape.State sp R binding)
    (sign release : Fin sp.n → Time → Bool) (h : Q st.fg) :
    Q (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).fg := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · exact h
  · split
    · exact h
    · dsimp only [AsChainShape.adapter]
      split
      · exact hat _ _ h
      · exact h

omit hb in
/-- Polling only flushes attestations and possibly signs one more. -/
theorem pollBatch_keeps (st : AsChainShape.State sp R binding)
    (release : Fin sp.n → Time → Bool) (t : Time) (h : Q st.fg) :
    Q (AsChainShape.pollBatch release st t).1.fg := by
  have fold : ∀ (as : List (FG.Att sp.n)) (node : NodeState (goldilocksNode sp) R),
      Q node.fg → Q (as.foldl (fun n a => (Node.onAttestation n a).1) node).fg := by
    intro as
    induction as with
    | nil => exact fun _ h => h
    | cons a as ih => exact fun node h => ih _ (hat _ _ h)
  have hf := fold st.envelope.held st.node h
  unfold AsChainShape.pollBatch
  dsimp only
  split
  · split
    · exact update_keeps Q hat _ _ _ hf
    · exact hf
  · split
    · exact update_keeps Q hat _ _ _ h
    · exact h

end Handlers

open Shape
open Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)
  (Q : Store (S.params (pubOf E) hn).toParams
    (AC.Payload (Fintype.card V)) (canonicalRegistry (Fintype.card V) epochOf) → Prop)
  (hb : ∀ (st st' : Store (S.params (pubOf E) hn).toParams
      (AC.Payload (Fintype.card V)) (canonicalRegistry (Fintype.card V) epochOf)) B,
    Q st → Store.onBlock (AsChainShape.encodeAC (sp := S.params (pubOf E) hn)) st B =
      some st' → Q st')
  (hat : ∀ st a, Q st → Q { st with toStore := st.toStore.onAttestation a })

private abbrev AtStore
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) :=
  Q (st.1 hn).fg

include hat in
omit [DecidableEq V] in
private theorem act_keeps
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : AtStore S epochOf hn Q st) :
    AtStore S epochOf hn Q
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
            d).1 := by
  cases d with
  | propose s hs =>
    dsimp only [AtStore, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    simpa only [AsChainShape.nodeOps, propose_fg] using h
  | act s k => exact h
  | pollPropose t =>
    dsimp only [AtStore, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    simpa only [AsChainShape.nodeOps, nodeTick_fg] using h
  | poll t =>
    dsimp only [AtStore, protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact pollBatch_keeps Q hat _ _ (t : Time) h

include hb hat in
/-- A single engine event preserves any local invariant kept by the two store handlers. -/
theorem step_keeps
    (w : V → Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
            E).Object) (v : V)
    (h : Q ((w v).st.1 hn).fg) : Q ((rho.step w e v).st.1 hn).fg := by
  have hrec : ∀ st o hs, AtStore S epochOf hn Q st →
      AtStore S epochOf hn Q
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
              st o
          hs) :=
    fun st o hs h => recordOwn_keeps Q (fun st B st' => hb st st' B) _ o hs h
  cases e with
  | tick u t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      exact rho.tick_invariant (AtStore S epochOf hn Q) _ _ _
        (fun st d _ h => act_keeps S epochOf hn Q hat st d h)
        (fun st o hs _ h => hrec st o hs h) h
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using h
  | deliver u o t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      exact rho.deliver_invariant (AtStore S epochOf hn Q) _ _ _ _
        (fun st d _ h => act_keeps S epochOf hn Q hat st d h)
        (fun st o hs _ h => hrec st o hs h)
        (process_keeps Q (fun st B st' => hb st st' B) hat _ _ o h)
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using h
  | restart u t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      exact h
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using h

include hb hat in
/-- A local handler invariant persists between any two ordered actual engine cuts. -/
theorem cuts_keep (v : V) {i j : Nat} (hij : i ≤ j)
    (h : Q (stateAt S epochOf rho hn v i).fg) : Q (stateAt S epochOf rho hn v j).fg := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j hij ih =>
    cases he : rho.events[j]? with
    | none =>
      have hs : rho.stateBefore (j + 1) = rho.stateBefore j := by
        simp only [Model.Run.stateBefore, List.take_add_one, he, Option.toList_none,
          List.append_nil]
      simpa only [stateAt, hs] using ih
    | some e =>
      have hs := rho.stateBefore_succ he
      simpa only [stateAt, hs] using
        step_keeps S epochOf rho hn Q hb hat (rho.stateBefore j) e v ih

end Consensus.Goldilocks.Dynasty.Simulation

end
