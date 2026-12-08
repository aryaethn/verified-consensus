module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.ReceiptFacts
import ConsensusLean.Lemmas.Model.Objects

public section
namespace Consensus.Goldilocks.Dynasty.AsChainShape
open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- A handler history retains the complete ordered batch at each admission.
Attestations change only the pool; envelope changes do not affect this history. -/
def BatchStep (a b : Store sp.toParams (AC.Payload sp.n) R × List (Receipt sp R)) : Prop :=
  (∃ (st : State sp R binding) (B : Blk sp),
    st.fg = a.1 ∧ st.consumed = a.2 ∧
    ¬ sp.toParams.slotOf st.envelope.now < B.slot ∧
    Store.onBlock encodeAC st.fg B = some b.1 ∧
    b.2 = a.2 ++ receipts st B) ∨
  ∃ att, b.1 = { a.1 with toStore := a.1.toStore.onAttestation att } ∧ b.2 = a.2

def BatchHistory (a b : State sp R binding) : Prop :=
  Relation.ReflTransGen (BatchStep (binding := binding)) (a.fg, a.consumed) (b.fg, b.consumed)

theorem batchStep_iff (a b : Store sp.toParams (AC.Payload sp.n) R × List (Receipt sp R)) :
    BatchStep (binding := binding) a b ↔
      (∃ (st : State sp R binding) (B : Blk sp),
        st.fg = a.1 ∧ st.consumed = a.2 ∧
        ¬ sp.toParams.slotOf st.envelope.now < B.slot ∧
        Store.onBlock encodeAC st.fg B = some b.1 ∧ b.2 = a.2 ++ receipts st B) ∨
      ∃ att, b.1 = { a.1 with toStore := a.1.toStore.onAttestation att } ∧ b.2 = a.2 := by rfl

theorem batchHistory_iff (a b : State sp R binding) :
    BatchHistory a b ↔ Relation.ReflTransGen (BatchStep (binding := binding))
      (a.fg, a.consumed) (b.fg, b.consumed) := by rfl

private theorem receipts_nil (st : State sp R binding) (B : Blk sp)
    (h : ¬ ∃ next, Store.onBlock encodeAC st.fg B = some next) : receipts st B = [] := by
  have tests : Node.blockTests encodeAC st.node st.envelope.now B = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro test ht
    exact h (test_admission st B ht)
  simp only [receipts, tests, List.zipIdx_nil, List.map_nil]

theorem onBlock_batchHistory (st : State sp R binding) (B : Blk sp) :
    BatchHistory st (apply ((adapter (R := R) (binding := binding)
      (fun _ _ => true) (fun _ _ => true)).noteBlock st B) none
      (Node.onBlock encodeAC st.envelope.self st.node st.envelope.now B)) := by
  classical
  rw [batchHistory_iff]
  unfold Node.onBlock
  split
  · rename_i ht
    have empty : receipts st B = [] := by
      simp only [receipts, Node.blockTests, ite_eq_left ht, List.zipIdx_nil, List.map_nil]
    simpa only [apply, adapter, State.node, empty, List.append_nil] using
      (Relation.ReflTransGen.refl : Relation.ReflTransGen (BatchStep (binding := binding))
        (st.fg, st.consumed) (st.fg, st.consumed))
  · rename_i timely
    split
    · rename_i refused
      have empty := receipts_nil st B (by
        rintro ⟨next, hn⟩
        change Store.onBlock encodeAC st.fg B = none at refused
        rw [refused] at hn
        cases hn)
      simpa only [apply, adapter, State.node, empty, List.append_nil] using
        (Relation.ReflTransGen.refl : Relation.ReflTransGen (BatchStep (binding := binding))
          (st.fg, st.consumed) (st.fg, st.consumed))
    · rename_i next admitted
      exact Relation.ReflTransGen.single (Or.inl ⟨st, B, rfl, rfl, timely, admitted, rfl⟩)

theorem processOne_batchHistory (io : VoteAuth sp.n binding) (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) :
    BatchHistory st (NodeAsChainShape.processOne (wireCodec sp binding io)
      (adapter (fun _ _ => true) (fun _ _ => true)) hs st o) := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · exact onBlock_batchHistory st _
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (Or.inr ⟨_, rfl, rfl⟩)
  · exact Relation.ReflTransGen.refl

mutual
theorem visit_batchHistory (io : VoteAuth sp.n binding) (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) :
    BatchHistory st (NodeAsChainShape.visit (wireCodec sp binding io)
      (adapter (fun _ _ => true) (fun _ _ => true)) hs st o) := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_batchHistory io st hs _
    · exact (processOne_batchHistory io st hs _).trans (visitList_batchHistory io _ hs cs)

theorem visitList_batchHistory (io : VoteAuth sp.n binding) (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (os : List (Wire sp.n binding)) :
    BatchHistory st (NodeAsChainShape.visitList (wireCodec sp binding io)
      (adapter (fun _ _ => true) (fun _ _ => true)) hs st os) := by
  cases os with
  | nil => exact Relation.ReflTransGen.refl
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact (visit_batchHistory io st hs o).trans (visitList_batchHistory io _ hs os)
end

theorem process_batchHistory (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) :
    BatchHistory st (process st o hs) := visit_batchHistory _ st hs o

theorem recordOwn_batchHistory (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) :
    BatchHistory st (recordOwn st o hs) := by
  unfold recordOwn
  split
  · exact Relation.ReflTransGen.refl
  · unfold NodeAsChainShape.recordBlock
    split
    · exact onBlock_batchHistory st _
    · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.refl

private theorem fgUpdate_batchHistory (st : State sp R binding)
    (sign release : Fin sp.n → Time → Bool) :
    BatchHistory st (NodeAsChainShape.fgUpdate (adapter sign release) st) := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · exact Relation.ReflTransGen.refl
  · split
    · exact Relation.ReflTransGen.refl
    · dsimp only [adapter]
      split
      · exact Relation.ReflTransGen.single (Or.inr ⟨_, rfl, rfl⟩)
      · exact Relation.ReflTransGen.refl

theorem pollBatch_batchHistory (st : State sp R binding)
    (release : Fin sp.n → Time → Bool) (t : Time) :
    BatchHistory st (pollBatch release st t).1 := by
  have fold : ∀ (as : List (FG.Att sp.n)) (node : NodeState (goldilocksNode sp) R),
      BatchHistory st (st.setNode node) →
      BatchHistory st (st.setNode (as.foldl (fun n a => (Node.onAttestation n a).1) node)) := by
    intro as
    induction as with
    | nil => exact fun _ h => h
    | cons a as ih =>
      intro node h
      exact ih _ (h.tail (Or.inr ⟨a, rfl, rfl⟩))
  have hf := fold st.envelope.held st.node Relation.ReflTransGen.refl
  unfold pollBatch
  dsimp only
  split
  · split
    · exact hf.trans (fgUpdate_batchHistory
        { (st.setNode (st.envelope.held.foldl (fun n a => (Node.onAttestation n a).1)
            st.node)) with envelope.held := [] } (fun _ _ => true) release)
    · exact hf
  · split
    · exact fgUpdate_batchHistory _ _ _
    · exact Relation.ReflTransGen.refl

end Consensus.Goldilocks.Dynasty.AsChainShape

namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private abbrev FromBatch
    (start : AsChainShape.State (S.params (pubOf E) hn) (canonicalRegistry _ epochOf) S.vote)
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) :=
  AsChainShape.BatchHistory start (st.1 hn)

omit [DecidableEq V] in
private theorem act_batchHistory
    (start : AsChainShape.State (S.params (pubOf E) hn) (canonicalRegistry _ epochOf) S.vote)
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : FromBatch S epochOf hn start st) :
    FromBatch S epochOf hn start
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
            d).1 := by
  cases d with
  | propose s hs =>
    dsimp only [FromBatch, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    dsimp only [AsChainShape.nodeOps, NodeAsChainShape.propose]
    split <;> exact h
  | act s k => exact h
  | pollPropose t =>
    dsimp only [FromBatch, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    dsimp only [AsChainShape.nodeOps, NodeAsChainShape.nodeTick]
    split <;> exact h
  | poll t =>
    dsimp only [FromBatch, protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact h.trans (AsChainShape.pollBatch_batchHistory _ _ (t : Time))

/-- Each actual engine event factors into whole ordered block batches and pool updates. -/
theorem step_batchHistory
    (w : V → Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
            E).Object) (v : V) :
    AsChainShape.BatchHistory ((w v).st.1 hn) ((rho.step w e v).st.1 hn) := by
  let start := (w v).st.1 hn
  have own : ∀ st o hs, FromBatch S epochOf hn start st →
      FromBatch S epochOf hn start
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
            st o
            hs) := by
    intro st o hs h
    exact h.trans (AsChainShape.recordOwn_batchHistory (st.1 hn) hs o)
  have initial : FromBatch S epochOf hn start (w v).st := Relation.ReflTransGen.refl
  cases e with
  | tick u t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      exact rho.tick_invariant (FromBatch S epochOf hn start) _ _ _
        (fun st d _ h => act_batchHistory S epochOf hn start st d h)
        (fun st o hs _ h => own st o hs h) initial
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using initial
  | deliver u o t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      exact rho.deliver_invariant (FromBatch S epochOf hn start) _ _ _ _
        (fun st d _ h => act_batchHistory S epochOf hn start st d h)
        (fun st o hs _ h => own st o hs h)
        (AsChainShape.process_batchHistory _ _ _)
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using initial
  | restart u t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      exact initial
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using initial

theorem cut_batchHistory (v : V) (i : Nat) :
    AsChainShape.BatchHistory (stateAt S epochOf rho hn v i) (stateAt S epochOf rho hn v
        (i + 1)) := by
  cases he : rho.events[i]? with
  | none =>
    have hs : rho.stateBefore (i + 1) = rho.stateBefore i := by
      simp only [Model.Run.stateBefore, List.take_add_one, he, Option.toList_none,
        List.append_nil]
    simpa only [stateAt, hs, AsChainShape.BatchHistory] using
      (Relation.ReflTransGen.refl : AsChainShape.BatchHistory
        (stateAt S epochOf rho hn v i) (stateAt S epochOf rho hn v i))
  | some e =>
    simpa only [stateAt, rho.stateBefore_succ he] using
      step_batchHistory S epochOf rho hn (rho.stateBefore i) e v

end Consensus.Goldilocks.Dynasty.Simulation
end
