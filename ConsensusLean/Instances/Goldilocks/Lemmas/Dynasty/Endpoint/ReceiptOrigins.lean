module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.Receipts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Engine
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.History
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Chains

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

private theorem block_tree_grows {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : State sp R binding) (B : Blk sp) :
    st.fg.toStore.tree ⊆
      (Node.onBlock encodeAC st.envelope.self st.node st.envelope.now B).1.fg.toStore.tree := by
  classical
  unfold Node.onBlock
  split
  · exact Set.Subset.rfl
  · split
    · exact Set.Subset.rfl
    · rename_i next hn
      change st.fg.toStore.tree ⊆ next.toStore.tree
      rw [Store.onBlock_tree hn]
      exact Set.subset_insert _ _

private theorem recorded_candidate_held {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : State sp R binding) (B : Blk sp)
    (hs : Store.Reachable encodeAC (goldilocksNode sp).genesisPayload st.fg)
    {r : Receipt sp R} (hr : r ∈ receipts st B) :
    ∀ b ∈ r.candidate, ∃ X ∈
      (Node.onBlock encodeAC st.envelope.self st.node st.envelope.now B).1.fg.toStore.tree,
      Store.blockView encodeAC X = b := by
  classical
  obtain ⟨hcan, _, htest⟩ := mem_receipts st B hr
  obtain ⟨next, hn⟩ := test_admission st B htest
  have timely : ¬ sp.toParams.slotOf st.envelope.now < B.slot := by
    intro h
    unfold Node.blockTests at htest
    rw [ite_eq_left h] at htest
    cases htest
  have hreach := hs.tail (Or.inl ⟨B, hn⟩)
  obtain ⟨pr, t, hp, _, _, _, _, he⟩ := Store.onBlock_eq_some hn
  have hc : r.candidate = (next.chains B.root).map (Store.blockView encodeAC) := by
    rw [he]
    dsimp only [Params.fg]
    rw [Function.update_self]
    simpa only [hp, Option.getD_some, List.map_append, List.map_singleton] using hcan
  intro b hb
  rw [hc] at hb
  obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hb
  refine ⟨X, ?_, rfl⟩
  have hm := Store.chains_mem hreach B.root X hX
  unfold Node.onBlock
  rw [ite_eq_right timely]
  dsimp only [State.node]
  rw [hn]
  exact hm

private def Origins {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (st : State sp R binding) : Prop :=
  Store.Reachable encodeAC (goldilocksNode sp).genesisPayload st.fg ∧
    ∀ r ∈ st.consumed, ReceiptOrigin (binding := binding) r ∧
      ∀ b ∈ r.candidate, ∃ X ∈ st.fg.toStore.tree, Store.blockView encodeAC X = b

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
    · refine ⟨(h.2 r hr).1, ?_⟩
      intro b hb
      obtain ⟨X, hX, he⟩ := (h.2 r hr).2 b hb
      exact ⟨X, block_tree_grows st B hX, he⟩
    · exact ⟨⟨st, B, h.1, hr⟩, recorded_candidate_held st B h.1 hr⟩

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
  · refine ⟨h.1.tail (Or.inr ⟨_, rfl⟩), ?_⟩
    obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq st.fg.toStore ‹_›
    dsimp only [adapter, apply, relayIf, State.node, Node.onAttestation]
    rw [he]
    exact h.2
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
  intro r hr
  refine ⟨(h.2 r hr).1, ?_⟩
  intro b hb
  obtain ⟨X, hX, he⟩ := (h.2 r hr).2 b hb
  have kept := Simulation.pollBatch_keeps
    (fun fg : Store sp.toParams (AC.Payload sp.n) R => X ∈ fg.toStore.tree)
    (fun fg a h => by
      obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq fg.toStore a
      change X ∈ (fg.toStore.onAttestation a).tree
      rw [he]; exact h) st release t hX
  exact ⟨X, kept, he⟩

end Consensus.Goldilocks.Dynasty.AsChainShape

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private abbrev HasOrigins
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) :=
  AsChainShape.Origins (st.1 hn)

omit [DecidableEq V] in
private theorem act_origins
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : HasOrigins S epochOf hn st) :
    HasOrigins S epochOf hn
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
            d).1 := by
  cases d with
  | propose s hs =>
    dsimp only [HasOrigins, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    dsimp only [AsChainShape.nodeOps, NodeAsChainShape.propose]
    split <;> exact h
  | act s k => exact h
  | pollPropose t =>
    dsimp only [HasOrigins, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    dsimp only [AsChainShape.nodeOps, NodeAsChainShape.nodeTick]
    split <;> exact h
  | poll t =>
    dsimp only [HasOrigins, protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact AsChainShape.poll_origins _ _ (t : Time) h

private theorem engine_origins (v : V) (i : Nat) :
    AsChainShape.Origins (stateAt S epochOf rho hn v i) := by
  have step : ∀ w, (∀ v, HasOrigins S epochOf hn (w v).st) →
      ∀ e v, HasOrigins S epochOf hn (rho.step w e v).st := by
    intro w hw e v
    have own : ∀ st o hs, HasOrigins S epochOf hn st →
        HasOrigins S epochOf hn
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
              st o
              hs) := by
      intro st o hs h
      exact AsChainShape.own_origins (st.1 hn) hs o h
    cases e with
    | tick u t =>
      by_cases he : u = v
      · subst v
        simp only [Model.Run.step, Function.update_self]
        exact rho.tick_invariant (HasOrigins S epochOf hn) _ _ _
          (fun st d _ h => act_origins S epochOf hn st d h)
          (fun st o hs _ h => own st o hs h) (hw u)
      · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using hw v
    | deliver u o t =>
      by_cases he : u = v
      · subst v
        simp only [Model.Run.step, Function.update_self]
        exact rho.deliver_invariant (HasOrigins S epochOf hn) _ _ _ _
          (fun st d _ h => act_origins S epochOf hn st d h)
          (fun st o hs _ h => own st o hs h)
          (AsChainShape.process_origins _ _ _ (hw u))
      · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using hw v
    | restart u t =>
      by_cases he : u = v
      · subst v
        simp only [Model.Run.step, Function.update_self]
        exact hw u
      · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using hw v
  have init : ∀ v, HasOrigins S epochOf hn (rho.initWorld v).st := by
    intro v
    refine ⟨.refl, ?_⟩
    intro r hr
    cases hr
  have fold : ∀ (es : List (Model.Event V
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object))
      (w : V → Model.Node
          (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)),
      (∀ v, HasOrigins S epochOf hn (w v).st) →
      ∀ v, HasOrigins S epochOf hn ((es.foldl rho.step w) v).st := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih => exact fun w h => ih _ (step w h e)
  exact fold (rho.events.take i) rho.initWorld init v

/-- All consumed tests originate at a reachable pre-handler state, including failed tests. -/
theorem consumed_origin (v : V) (i : Nat)
    (r : AsChainShape.Receipt (S.params (pubOf E) hn)
      (canonicalRegistry (Fintype.card V) epochOf))
    (hr : r ∈ (stateAt S epochOf rho hn v i).consumed) :
    AsChainShape.ReceiptOrigin (binding := S.vote) r := by
  exact ((engine_origins S epochOf rho hn v i).2 r hr).1

/-- Every consumed candidate, including a failed test, consists of actual held
blocks in this reader's store at the given engine cut. -/
theorem consumed_candidate_held (v : V) (i : Nat)
    (r : AsChainShape.Receipt (S.params (pubOf E) hn)
      (canonicalRegistry (Fintype.card V) epochOf))
    (hr : r ∈ (stateAt S epochOf rho hn v i).consumed) :
    ∀ b ∈ r.candidate, ∃ X ∈ (stateAt S epochOf rho hn v i).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC X = b := by
  exact ((engine_origins S epochOf rho hn v i).2 r hr).2

/-- A newly consumed receipt's whole candidate is held in the post-event reader
store. This also covers failed tests and needs no honesty premise. -/
theorem new_consumed_candidate_held (v : V) (i : Nat)
    (r : AsChainShape.Receipt (S.params (pubOf E) hn)
      (canonicalRegistry (Fintype.card V) epochOf))
    (hr : r ∈ (stateAt S epochOf rho hn v (i + 1)).consumed.drop
      (stateAt S epochOf rho hn v i).consumed.length) :
    ∀ b ∈ r.candidate, ∃ X ∈ (stateAt S epochOf rho hn v (i + 1)).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC X = b := by
  exact consumed_candidate_held S epochOf rho hn v (i + 1) r (List.mem_of_mem_drop hr)

end Consensus.Goldilocks.Dynasty.Simulation
end
