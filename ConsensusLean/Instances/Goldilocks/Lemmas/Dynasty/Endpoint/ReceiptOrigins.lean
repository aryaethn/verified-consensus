module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.Receipts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Engine

public section
namespace Consensus.Goldilocks.Dynasty.AsChainShape

open Goldilocks.AsChainShape

/-- A receipt has its original reachable handler state, regardless of pass/fail. -/
def ReceiptOrigin {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (r : Receipt sp R) : Prop :=
  ∃ (st : State sp R binding) (B : Blk sp),
    Store.Reachable encodeAC (goldilocksNode sp).genesisPayload st.fg ∧ r ∈ receipts st B

theorem receiptOrigin_iff {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (r : Receipt sp R) : ReceiptOrigin (binding := binding) r ↔
    ∃ (st : State sp R binding) (B : Blk sp),
      Store.Reachable encodeAC (goldilocksNode sp).genesisPayload st.fg ∧ r ∈ receipts st B := by
  rfl

private def Origins {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (st : State sp R binding) : Prop :=
  Store.Reachable encodeAC (goldilocksNode sp).genesisPayload st.fg ∧
    ∀ r ∈ st.consumed, ReceiptOrigin (binding := binding) r

private theorem block_origins {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : State sp R binding) (B : Blk sp) (h : Origins st) :
    Origins (apply ((adapter (R := R) (binding := binding)
      (fun _ _ => true) (fun _ _ => true)).noteBlock st B) none
      (Node.onBlock encodeAC st.envelope.self st.node st.envelope.now B)) := by
  dsimp only [Origins, apply, adapter, State.node] at h ⊢
  constructor
  · unfold Node.onBlock
    split
    · exact h.1
    · split
      · exact h.1
      · exact h.1.tail (Or.inl ⟨B, ‹_›⟩)
  · intro r hr
    change r ∈ st.consumed ++ receipts st B at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact h.2 r hr
    · exact ⟨st, B, h.1, hr⟩

private theorem one_origins {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (io : VoteAuth sp.n binding) (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) (h : Origins st) :
    Origins (NodeAsChainShape.processOne (wireCodec sp binding io)
      (adapter (fun _ _ => true) (fun _ _ => true)) hs st o) := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · exact block_origins st _ h
  · exact h
  · exact ⟨h.1.tail (Or.inr ⟨_, rfl⟩), h.2⟩
  · exact h

mutual
private theorem visit_origins {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (io : VoteAuth sp.n binding) (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) (h : Origins st) :
    Origins (NodeAsChainShape.visit (wireCodec sp binding io)
      (adapter (fun _ _ => true) (fun _ _ => true)) hs st o) := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact one_origins io st hs _ h
    · exact visits_origins io _ hs cs (one_origins io st hs _ h)

private theorem visits_origins {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (io : VoteAuth sp.n binding) (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (os : List (Wire sp.n binding)) (h : Origins st) :
    Origins (NodeAsChainShape.visitList (wireCodec sp binding io)
      (adapter (fun _ _ => true) (fun _ _ => true)) hs st os) := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact visits_origins io _ hs os (visit_origins io st hs o h)
end

private theorem process_origins {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) (h : Origins st) :
    Origins (process st o hs) := visit_origins _ st hs o h

private theorem own_origins {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) (h : Origins st) :
    Origins (recordOwn st o hs) := by
  unfold recordOwn
  split
  · exact h
  · unfold NodeAsChainShape.recordBlock
    split
    · exact block_origins st _ h
    · exact h
  · exact h

private theorem poll_origins {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : State sp R binding)
    (release : Fin sp.n → Time → Bool) (t : Time) (h : Origins st) :
    Origins (pollBatch release st t).1 := by
  refine ⟨Simulation.pollBatch_reachable _ _ _ t h.1, ?_⟩
  rw [pollBatch_consumed]
  exact h.2

end Consensus.Goldilocks.Dynasty.AsChainShape

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

private abbrev HasOrigins
    (st : (protoOf (compiled (AsChainShape.goldilocks S P)) E).State) :=
  AsChainShape.Origins (st.1 hn)

omit [DecidableEq V] in
private theorem act_origins
    (st : (protoOf (compiled (AsChainShape.goldilocks S P)) E).State)
    (d : (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty)
    (h : HasOrigins S P hn st) :
    HasOrigins S P hn ((protoOf (compiled (AsChainShape.goldilocks S P)) E).act st d).1 := by
  cases d with
  | propose s hs =>
    dsimp only [HasOrigins, protoOf, compiled, compile, withMempool,
      AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    dsimp only [AsChainShape.nodeOps, NodeAsChainShape.propose]
    split <;> exact h
  | act s k => exact h
  | pollPropose t =>
    dsimp only [HasOrigins, protoOf, compiled, compile, withMempool,
      AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    dsimp only [AsChainShape.nodeOps, NodeAsChainShape.nodeTick]
    split <;> exact h
  | poll t =>
    dsimp only [HasOrigins, protoOf, compiled, compile,
      AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact AsChainShape.poll_origins _ _ (t : Time) h

/-- All consumed tests originate at a reachable pre-handler state, including failed tests. -/
theorem consumed_origin (v : V) (i : Nat)
    (r : AsChainShape.Receipt (S.params (pubOf E) hn)
      (policyRegistry (P (Fintype.card V))))
    (hr : r ∈ (stateAt S P rho hn v i).consumed) :
    AsChainShape.ReceiptOrigin (binding := S.vote) r := by
  have step : ∀ w, (∀ v, HasOrigins S P hn (w v).st) →
      ∀ e v, HasOrigins S P hn (rho.step w e v).st := by
    intro w hw e v
    have own : ∀ st o hs, HasOrigins S P hn st →
        HasOrigins S P hn
          ((protoOf (compiled (AsChainShape.goldilocks S P)) E).recordOwn st o hs) := by
      intro st o hs h
      exact AsChainShape.own_origins (st.1 hn) hs o h
    cases e with
    | tick u t =>
      by_cases he : u = v
      · subst v
        simp only [Model.Run.step, Function.update_self]
        exact rho.tick_invariant (HasOrigins S P hn) _ _ _
          (fun st d _ h => act_origins S P hn st d h)
          (fun st o hs _ h => own st o hs h) (hw u)
      · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using hw v
    | deliver u o t =>
      by_cases he : u = v
      · subst v
        simp only [Model.Run.step, Function.update_self]
        exact rho.deliver_invariant (HasOrigins S P hn) _ _ _ _
          (fun st d _ h => act_origins S P hn st d h)
          (fun st o hs _ h => own st o hs h)
          (AsChainShape.process_origins _ _ _ (hw u))
      · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using hw v
    | restart u t =>
      by_cases he : u = v
      · subst v
        simp only [Model.Run.step, Function.update_self]
        exact hw u
      · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using hw v
  have init : ∀ v, HasOrigins S P hn (rho.initWorld v).st := by
    intro v
    refine ⟨.refl, ?_⟩
    intro r hr
    cases hr
  have fold : ∀ (es : List (Model.Event V
      (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object))
      (w : V → Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E)),
      (∀ v, HasOrigins S P hn (w v).st) →
      ∀ v, HasOrigins S P hn ((es.foldl rho.step w) v).st := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih => exact fun w h => ih _ (step w h e)
  exact (fold (rho.events.take i) rho.initWorld init v).2 r hr

end Consensus.Goldilocks.Dynasty.Simulation
end
