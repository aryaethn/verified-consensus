module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.Receipts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Handlers

public section
namespace Consensus.Goldilocks.Dynasty.AsChainShape

open Goldilocks.AsChainShape

/-- Every archived test has a consumed receipt for precisely its stored ancestry. -/
def HeldReceipts {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (st : State sp R binding) : Prop :=
  ∀ root test, test ∈ st.fg.tests root → ∃ r ∈ st.consumed,
    r.candidate = (st.fg.chains root).map (Store.blockView encodeAC) ∧ r.test = test

theorem heldReceipts_iff {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (st : State sp R binding) :
    HeldReceipts st ↔ ∀ root test, test ∈ st.fg.tests root → ∃ r ∈ st.consumed,
      r.candidate = (st.fg.chains root).map (Store.blockView encodeAC) ∧ r.test = test := by
  rfl

private theorem admitted_receipts {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : State sp R binding) (B : Blk sp)
    {next : Store sp.toParams (AC.Payload sp.n) R}
    (h : HeldReceipts st) (timely : ¬ sp.toParams.slotOf st.envelope.now < B.slot)
    (accepted : Store.onBlock encodeAC st.fg B = some next) :
    ∀ root test, test ∈ next.tests root →
      ∃ r ∈ st.consumed ++ receipts st B,
        r.candidate = (next.chains root).map (Store.blockView encodeAC) ∧ r.test = test := by
  classical
  obtain ⟨pr, t, hp, _, _, _, _, he⟩ := Store.onBlock_eq_some accepted
  intro root test ht
  rw [he] at ht ⊢
  dsimp only [Params.fg] at ht ⊢
  by_cases hr : root = B.root
  · subst root
    rw [Function.update_self] at ht ⊢
    have hb : test ∈ Node.blockTests encodeAC st.node st.envelope.now B := by
      rw [blockTests_of_admitted st.node st.envelope.now B timely accepted, hp]
      exact ht
    obtain ⟨r, hm, hc, _, ht⟩ := test_mem_receipts st B test hb
    refine ⟨r, List.mem_append_right _ hm, ?_, ht⟩
    simpa only [hp, Option.getD_some, List.map_append, List.map_singleton] using hc
  · rw [Function.update_of_ne hr] at ht ⊢
    obtain ⟨r, hm, hc, ht⟩ := (heldReceipts_iff st).mp h root test ht
    exact ⟨r, List.mem_append_left _ hm, hc, ht⟩

/-- Recording before the handler covers newly admitted blocks and preserves old receipts. -/
theorem onBlock_heldReceipts {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : State sp R binding) (B : Blk sp)
    (h : HeldReceipts st) :
    HeldReceipts (apply ((adapter (R := R) (binding := binding)
      (fun _ _ => true) (fun _ _ => true)).noteBlock st B) none
      (Node.onBlock encodeAC st.envelope.self st.node st.envelope.now B)) := by
  classical
  rw [heldReceipts_iff]
  unfold Node.onBlock
  split
  · intro root test ht
    obtain ⟨r, hm, hc, ht⟩ := (heldReceipts_iff st).mp h root test ht
    exact ⟨r, List.mem_append_left _ hm, hc, ht⟩
  · rename_i timely
    split
    · intro root test ht
      obtain ⟨r, hm, hc, ht⟩ := (heldReceipts_iff st).mp h root test ht
      exact ⟨r, List.mem_append_left _ hm, hc, ht⟩
    · rename_i next accepted
      exact admitted_receipts st B h timely accepted

theorem processOne_heldReceipts {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (io : VoteAuth sp.n binding) (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding)
    (h : HeldReceipts st) :
    HeldReceipts (NodeAsChainShape.processOne (wireCodec sp binding io)
      (adapter (fun _ _ => true) (fun _ _ => true)) hs st o) := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · exact onBlock_heldReceipts st _ h
  · exact h
  · exact h
  · exact h

mutual
theorem visit_heldReceipts {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (io : VoteAuth sp.n binding) (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding)
    (h : HeldReceipts st) :
    HeldReceipts (NodeAsChainShape.visit (wireCodec sp binding io)
      (adapter (fun _ _ => true) (fun _ _ => true)) hs st o) := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_heldReceipts io st hs _ h
    · exact visitList_heldReceipts io _ hs cs (processOne_heldReceipts io st hs _ h)

theorem visitList_heldReceipts {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (io : VoteAuth sp.n binding) (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (os : List (Wire sp.n binding))
    (h : HeldReceipts st) :
    HeldReceipts (NodeAsChainShape.visitList (wireCodec sp binding io)
      (adapter (fun _ _ => true) (fun _ _ => true)) hs st os) := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact visitList_heldReceipts io _ hs os (visit_heldReceipts io st hs o h)
end

theorem process_heldReceipts {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding)
    (h : HeldReceipts st) : HeldReceipts (process st o hs) :=
  visit_heldReceipts _ st hs o h

theorem recordOwn_heldReceipts {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding)
    (h : HeldReceipts st) : HeldReceipts (recordOwn st o hs) := by
  unfold recordOwn
  split
  · exact h
  · unfold NodeAsChainShape.recordBlock
    split
    · exact onBlock_heldReceipts st _ h
    · exact h
  · exact h

private theorem fgUpdate_heldReceipts {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : State sp R binding)
    (sign release : Fin sp.n → Time → Bool) (h : HeldReceipts st) :
    HeldReceipts (NodeAsChainShape.fgUpdate (adapter sign release) st) := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · exact h
  · split
    · exact h
    · dsimp only [adapter]
      split <;> exact h

theorem pollBatch_heldReceipts {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : State sp R binding)
    (release : Fin sp.n → Time → Bool) (t : Time) (h : HeldReceipts st) :
    HeldReceipts (pollBatch release st t).1 := by
  have fold : ∀ (as : List (FG.Att sp.n)) (node : NodeState (goldilocksNode sp) R),
      node.fg.tests = st.fg.tests → node.fg.chains = st.fg.chains →
      (as.foldl (fun n a => (Node.onAttestation n a).1) node).fg.tests = st.fg.tests ∧
      (as.foldl (fun n a => (Node.onAttestation n a).1) node).fg.chains = st.fg.chains := by
    intro as
    induction as with
    | nil => exact fun _ ht hc => ⟨ht, hc⟩
    | cons a as ih => exact fun node ht hc => ih _ ht hc
  have hf := fold st.envelope.held st.node rfl rfl
  have flushed : HeldReceipts
      (st.setNode (st.envelope.held.foldl (fun n a => (Node.onAttestation n a).1) st.node)) := by
    rw [heldReceipts_iff]
    simpa only [State.setNode, hf.1, hf.2] using (heldReceipts_iff st).mp h
  unfold pollBatch
  dsimp only
  split
  · split
    · exact fgUpdate_heldReceipts _ _ _ flushed
    · exact flushed
  · split
    · exact fgUpdate_heldReceipts _ _ _ h
    · exact h

end Consensus.Goldilocks.Dynasty.AsChainShape

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private abbrev HasReceipts
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) :=
  AsChainShape.HeldReceipts (st.1 hn)

omit [DecidableEq V] in
private theorem act_hasReceipts
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : HasReceipts S epochOf hn st) :
    HasReceipts S epochOf hn
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
            d).1 := by
  cases d with
  | propose s hs =>
    dsimp only [HasReceipts, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    dsimp only [AsChainShape.nodeOps, NodeAsChainShape.propose]
    split <;> exact h
  | act s k => exact h
  | pollPropose t =>
    dsimp only [HasReceipts, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    dsimp only [AsChainShape.nodeOps, NodeAsChainShape.nodeTick]
    split <;> exact h
  | poll t =>
    dsimp only [HasReceipts, protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact AsChainShape.pollBatch_heldReceipts _ _ (t : Time) h

/-- Every test archived in an actual engine store has its original consumed receipt. -/
theorem engine_heldReceipts (v : V) (i : Nat) :
    AsChainShape.HeldReceipts ((rho.stateBefore i v).st.1 hn) := by
  have step : ∀ w, (∀ v, HasReceipts S epochOf hn (w v).st) →
      ∀ e v, HasReceipts S epochOf hn (rho.step w e v).st := by
    intro w hw e v
    have hr : ∀ st o hs, HasReceipts S epochOf hn st →
        HasReceipts S epochOf hn
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
              st o
              hs) := by
      intro st o hs h
      exact AsChainShape.recordOwn_heldReceipts (st.1 hn) hs o h
    cases e with
    | tick u t =>
      by_cases he : u = v
      · subst v
        simp only [Model.Run.step, Function.update_self]
        exact rho.tick_invariant (HasReceipts S epochOf hn) _ _ _
          (fun st d _ h => act_hasReceipts S epochOf hn st d h)
          (fun st o hs _ h => hr st o hs h) (hw u)
      · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using hw v
    | deliver u o t =>
      by_cases he : u = v
      · subst v
        simp only [Model.Run.step, Function.update_self]
        exact rho.deliver_invariant (HasReceipts S epochOf hn) _ _ _ _
          (fun st d _ h => act_hasReceipts S epochOf hn st d h)
          (fun st o hs _ h => hr st o hs h)
          (AsChainShape.process_heldReceipts _ _ _ (hw u))
      · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using hw v
    | restart u t =>
      by_cases he : u = v
      · subst v
        simp only [Model.Run.step, Function.update_self]
        exact hw u
      · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using hw v
  have init : ∀ v, HasReceipts S epochOf hn (rho.initWorld v).st := by
    intro v root test ht
    change test ∈ [] at ht
    cases ht
  have fold : ∀ (es : List (Model.Event V
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object))
      (w : V → Model.Node
          (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)),
      (∀ v, HasReceipts S epochOf hn (w v).st) →
      ∀ v, HasReceipts S epochOf hn ((es.foldl rho.step w) v).st := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih => exact fun w h => ih _ (step w h e)
  exact fold (rho.events.take i) rho.initWorld init v

end Consensus.Goldilocks.Dynasty.Simulation
end
