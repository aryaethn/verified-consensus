module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Targets
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape
public import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

public section
namespace Consensus.Goldilocks.Dynasty

/-- Every counted certificate is an actual passing test of its original transition. -/
theorem countedAt_test {gp : FGParams} {chain candidate : List (FGBlock gp.n)}
    {j : Nat} {cfg : Cfg gp.n gp.registry.App} {votes : Finset (Fin gp.n)}
    (hc : CountedAt gp chain j cfg votes candidate) :
    ∃ pre B suf s t test,
      chain = pre ++ B :: suf ∧ candidate = pre ++ [B] ∧
      replay gp pre = some s ∧ stateTransition gp s B = some t ∧ cfg = s.cfg ∧
      test ∈ transitionTests gp s B ∧ test.height = j ∧
      test.previous = cfg.previous ∧ test.current = cfg.current ∧
      test.signers = votes ∧ test.passed = true := by
  obtain ⟨pre, B, suf, s, t, he, hcan, hr, ht, rfl, hq, arm⟩ := hc
  have admission := ((stateTransition_eq_some gp).mp ht).1
  refine ⟨pre, B, suf, s, t,
    ⟨j, s.cfg.previous, s.cfg.current, votes, true⟩,
    he, hcan, hr, ht, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  unfold transitionTests
  rw [ite_eq_left admission]
  dsimp only
  rcases arm with ⟨p, hp, hj, hv⟩ | ⟨rfl, _, arm⟩
  · apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨p, (bestFinal_mem s.cfg (countingState s B) hp).1, ?_⟩
    simp only [hj, ← hv, decide_eq_true hq]
  · rcases arm with ⟨guard, hv⟩ | ⟨guard, _, hv⟩
    · rw [ite_eq_left guard]
      apply List.mem_append_left
      apply List.mem_append_right
      simp only [List.mem_singleton]
      have hh := (finalizedCountingState_fields s.cfg (countingState s B)).1
      have hh' := (countingState_fields s B).1
      simp only [hh, hh', ← hv, decide_eq_true hq]
    · rw [ite_eq_right guard]
      apply List.mem_append_right
      simp only [List.mem_singleton]
      have hh := (finalizedCountingState_fields s.cfg (countingState s B)).1
      have hh' := (countingState_fields s B).1
      simp only [hh, hh', ← hv, decide_eq_true hq]

namespace AsChainShape

open Goldilocks.AsChainShape

/-- Every recorded test, independently of its verdict, retains the exact candidate
and pre-state from the handler that consumed it. -/
theorem mem_receipts {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (st : State sp R binding) (B : Blk sp) {r : Receipt sp R}
    (hr : r ∈ receipts st B) :
    r.candidate = (st.fg.chains (B.parent.getD sp.genesisRoot)).map
      (Store.blockView encodeAC) ++ [Store.blockView encodeAC B] ∧
    r.preState = st.fg.chainState (B.parent.getD sp.genesisRoot) ∧
    r.test ∈ Node.blockTests encodeAC st.node st.envelope.now B := by
  obtain ⟨⟨test, i⟩, hm, rfl⟩ := List.mem_map.mp hr
  exact ⟨rfl, rfl, List.fst_mem_of_mem_zipIdx hm⟩

/-- A nonempty authenticated test list entails actual store admission even when
the quorum test itself failed. -/
theorem test_admission {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (st : State sp R binding) (B : Blk sp) {test : QuorumTest sp.n}
    (hm : test ∈ Node.blockTests encodeAC st.node st.envelope.now B) :
    ∃ next, Store.onBlock encodeAC st.fg B = some next := by
  classical
  dsimp only [Params.fg, State.node] at hm ⊢
  unfold Node.blockTests at hm
  split_ifs at hm with timely
  · cases hm
  unfold Store.blockTests at hm
  cases hp : B.parent with
  | none => simp only [hp] at hm; cases hm
  | some pr =>
    simp only [hp] at hm
    dsimp only [Params.fg] at hm
    split at hm
    · cases hm
    rename_i bad
    unfold transitionTests at hm
    split at hm
    · rename_i valid
      unfold Store.onBlock
      dsimp only [Params.fg]
      simp only [hp, ite_eq_right bad]
      unfold stateTransition
      rw [ite_eq_left valid]
      exact ⟨_, rfl⟩
    · cases hm

/-- Recording a block retains every authenticated test with its exact counting
candidate and pre-state, independently of whether that test accepts a checkpoint. -/
theorem test_mem_receipts {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (st : State sp R binding) (B : Blk sp) (test : QuorumTest sp.n)
    (ht : test ∈ Node.blockTests encodeAC st.node st.envelope.now B) :
    ∃ r ∈ receipts st B,
      r.candidate = (st.fg.chains (B.parent.getD sp.genesisRoot)).map
        (Store.blockView encodeAC) ++ [Store.blockView encodeAC B] ∧
      r.preState = st.fg.chainState (B.parent.getD sp.genesisRoot) ∧ r.test = test := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ht
  unfold receipts
  refine ⟨_, List.mem_map.mpr ⟨(test, i), ?_, rfl⟩, rfl, rfl, rfl⟩
  exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hi, he⟩)

/-- Successful, timely admission consumes exactly the native transition tests. -/
theorem blockTests_of_admitted {sp : AC.ACParams} {R : Registry sp.n}
    (node : NodeState (goldilocksNode sp) R) (now : Time) (B : Blk sp)
    {next : Store sp.toParams (AC.Payload sp.n) R}
    (timely : ¬ sp.toParams.slotOf now < B.slot)
    (accepted : Store.onBlock encodeAC node.fg B = some next) :
    Node.blockTests encodeAC node now B =
      transitionTests { sp.toParams.fg with registry := R }
        (node.fg.chainState (B.parent.getD sp.genesisRoot)) (Store.blockView encodeAC B) := by
  classical
  unfold Node.blockTests
  rw [ite_eq_right timely]
  unfold Store.onBlock at accepted
  cases hp : B.parent with
  | none => simp only [hp] at accepted; cases accepted
  | some pr =>
    simp only [hp] at accepted
    have good : ¬ ((node.fg.blocks B.root).isSome ∨ (node.fg.blocks pr).isNone ∨
        ¬ Goldilocks.Anc (insert B node.fg.toStore.tree) node.fg.F B) := by
      intro bad
      simp only [ite_eq_left bad] at accepted
      cases accepted
    simp only [Store.blockTests, hp, Option.getD_some]
    exact ite_eq_right good

/-- The receipt write happens before admission, so every retained test is present
even when the subsequent handler changes the node state. -/
theorem test_mem_noted {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
    (st : State sp R binding) (B : Blk sp) (test : QuorumTest sp.n)
    (ht : test ∈ Node.blockTests encodeAC st.node st.envelope.now B) :
    ∃ r ∈ ((adapter (R := R) (binding := binding)
      (fun _ _ => true) (fun _ _ => true)).noteBlock st B).consumed,
      r.candidate = (st.fg.chains (B.parent.getD sp.genesisRoot)).map
        (Store.blockView encodeAC) ++ [Store.blockView encodeAC B] ∧
      r.preState = st.fg.chainState (B.parent.getD sp.genesisRoot) ∧ r.test = test := by
  obtain ⟨r, hr, hc, hp, ht⟩ := test_mem_receipts st B test ht
  exact ⟨r, List.mem_append_right _ hr, hc, hp, ht⟩

/-- Receipt processing is append-only, including refused deliveries. -/
theorem processOne_consumed_prefix {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (io : VoteAuth sp.n binding) (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) :
    st.consumed.IsPrefix
      (NodeAsChainShape.processOne (wireCodec sp binding io)
        (adapter (fun _ _ => true) (fun _ _ => true)) hs st o).consumed := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · exact List.prefix_append _ _
  · exact List.prefix_refl _
  · exact List.prefix_refl _
  · exact List.prefix_refl _

/-- A canonical block delivery appends its tests to the actual handler state. -/
theorem processOne_test_receipt {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (io : VoteAuth sp.n binding) (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) (B : Blk sp)
    (hc : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o =
      some (.block B)) (test : QuorumTest sp.n)
    (ht : test ∈ Node.blockTests encodeAC st.node st.envelope.now B) :
    ∃ r ∈ (NodeAsChainShape.processOne (wireCodec sp binding io)
      (adapter (fun _ _ => true) (fun _ _ => true)) hs st o).consumed,
      r.candidate = (st.fg.chains (B.parent.getD sp.genesisRoot)).map
        (Store.blockView encodeAC) ++ [Store.blockView encodeAC B] ∧
      r.preState = st.fg.chainState (B.parent.getD sp.genesisRoot) ∧ r.test = test := by
  classical
  unfold NodeAsChainShape.processOne
  rw [hc]
  exact test_mem_noted st B test ht

mutual
theorem visit_consumed_prefix {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (io : VoteAuth sp.n binding) (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) :
    st.consumed.IsPrefix
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (adapter (fun _ _ => true) (fun _ _ => true)) hs st o).consumed := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_consumed_prefix io st hs _
    · exact (processOne_consumed_prefix io st hs _).trans
        (visitList_consumed_prefix io _ hs cs)

theorem visitList_consumed_prefix {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (io : VoteAuth sp.n binding) (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (os : List (Wire sp.n binding)) :
    st.consumed.IsPrefix
      (NodeAsChainShape.visitList (wireCodec sp binding io)
        (adapter (fun _ _ => true) (fun _ _ => true)) hs st os).consumed := by
  cases os with
  | nil => exact List.prefix_refl _
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact (visit_consumed_prefix io st hs o).trans (visitList_consumed_prefix io _ hs os)
end

theorem process_consumed_prefix {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) :
    st.consumed.IsPrefix (process st o hs).consumed :=
  visit_consumed_prefix _ st hs o

theorem recordOwn_consumed_prefix {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding) :
    st.consumed.IsPrefix (recordOwn st o hs).consumed := by
  unfold recordOwn
  split
  · exact List.prefix_refl _
  · unfold NodeAsChainShape.recordBlock
    split
    · exact List.prefix_append _ _
    · exact List.prefix_refl _
  · exact List.prefix_refl _

theorem fgUpdate_consumed {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : State sp R binding)
    (sign release : Fin sp.n → Time → Bool) :
    (NodeAsChainShape.fgUpdate (adapter sign release) st).consumed = st.consumed := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · rfl
  · split
    · rfl
    · dsimp only [adapter]
      split <;> rfl

theorem pollBatch_consumed {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : State sp R binding)
    (release : Fin sp.n → Time → Bool) (t : Time) :
    (pollBatch release st t).1.consumed = st.consumed := by
  unfold pollBatch
  dsimp only
  split
  · split
    · exact fgUpdate_consumed _ _ _
    · rfl
  · split
    · exact fgUpdate_consumed _ _ _
    · rfl

end AsChainShape

namespace Simulation

open Shape Goldilocks.AsChainShape
open Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private abbrev Keeps (rs : List (AsChainShape.Receipt (S.params (pubOf E) hn)
    (canonicalRegistry (Fintype.card V) epochOf)))
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) :=
  rs.IsPrefix (st.1 hn).consumed

omit [DecidableEq V] in
private theorem act_keeps_receipts
    (rs : List (AsChainShape.Receipt (S.params (pubOf E) hn)
      (canonicalRegistry (Fintype.card V) epochOf)))
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : Keeps S epochOf hn rs st) :
    Keeps S epochOf hn rs
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
            d).1 := by
  cases d with
  | propose s hs =>
    dsimp only [Keeps, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    dsimp only [AsChainShape.nodeOps, NodeAsChainShape.propose]
    split <;> exact h
  | act s k => exact h
  | pollPropose t =>
    dsimp only [Keeps, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    dsimp only [AsChainShape.nodeOps, NodeAsChainShape.nodeTick]
    split <;> exact h
  | poll t =>
    dsimp only [Keeps, protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    simpa only [AsChainShape.nodeOps, AsChainShape.pollBatch_consumed] using h

/-- A reader never loses a consumed receipt when the actual engine advances. -/
theorem step_keeps_receipts
    (w : V → Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
            E).Object) (v : V) :
    ((w v).st.1 hn).consumed.IsPrefix ((rho.step w e v).st.1 hn).consumed := by
  let rs := ((w v).st.1 hn).consumed
  have hr : ∀ st o hs, Keeps S epochOf hn rs st →
      Keeps S epochOf hn rs
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
            st o
            hs) := by
    intro st o hs h
    exact h.trans (AsChainShape.recordOwn_consumed_prefix (st.1 hn) hs o)
  have ha := act_keeps_receipts S epochOf hn rs
  have initial : Keeps S epochOf hn rs (w v).st := List.prefix_refl _
  cases e with
  | tick u t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      exact rho.tick_invariant (Keeps S epochOf hn rs) _ _ _
        (fun st d _ h => ha st d h) (fun st o hs _ h => hr st o hs h) initial
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using initial
  | deliver u o t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      exact rho.deliver_invariant (Keeps S epochOf hn rs) _ _ _ _
        (fun st d _ h => ha st d h) (fun st o hs _ h => hr st o hs h)
        (AsChainShape.process_consumed_prefix _ _ _)
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using initial
  | restart u t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      exact initial
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using initial

theorem consumed_prefix (v : V) {i j : Nat} (hij : i ≤ j) :
    (((rho.stateBefore i v).st.1 hn).consumed).IsPrefix
      ((rho.stateBefore j v).st.1 hn).consumed := by
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j hij ih =>
    cases he : rho.events[j]? with
    | none =>
      have hs : rho.stateBefore (j + 1) = rho.stateBefore j := by
        simp only [Model.Run.stateBefore, List.take_add_one, he, Option.toList_none,
          List.append_nil]
      simpa only [hs] using ih
    | some e =>
      rw [rho.stateBefore_succ he]
      exact ih.trans (step_keeps_receipts S epochOf rho hn (rho.stateBefore j) e v)

/-- Every receipt held at a cut was appended at an earlier actual transition.
This is the completeness direction for the adapter's drop-based event extraction. -/
theorem consumed_at_transition (v : V) (i : Nat)
    (r : AsChainShape.Receipt (S.params (pubOf E) hn)
      (canonicalRegistry (Fintype.card V) epochOf))
    (hr : r ∈ ((rho.stateBefore i v).st.1 hn).consumed) :
    ∃ k, k < i ∧ r ∈ ((rho.stateBefore (k + 1) v).st.1 hn).consumed.drop
      ((rho.stateBefore k v).st.1 hn).consumed.length := by
  induction i with
  | zero =>
    change r ∈ [] at hr
    cases hr
  | succ i ih =>
    by_cases old : r ∈ ((rho.stateBefore i v).st.1 hn).consumed
    · obtain ⟨k, hk, hkr⟩ := ih old
      exact ⟨k, by omega, hkr⟩
    · refine ⟨i, Nat.lt_succ_self _, ?_⟩
      have pref := consumed_prefix S epochOf rho hn v (Nat.le_succ i)
      obtain ⟨tail, he⟩ := pref
      rw [← he, List.drop_left]
      exact (List.mem_append.mp (he ▸ hr)).resolve_left old

/-- Nonempty consumption identifies a real event addressed to this reader. -/
theorem consumed_transition_event (v : V) (k : Nat)
    (r : AsChainShape.Receipt (S.params (pubOf E) hn)
      (canonicalRegistry (Fintype.card V) epochOf))
    (hr : r ∈ ((rho.stateBefore (k + 1) v).st.1 hn).consumed.drop
      ((rho.stateBefore k v).st.1 hn).consumed.length) :
    ∃ e, rho.events[k]? = some e ∧ e.node = v := by
  cases he : rho.events[k]? with
  | none =>
    have hs : rho.stateBefore (k + 1) = rho.stateBefore k := by
      simp only [Model.Run.stateBefore, List.take_add_one, he, Option.toList_none,
        List.append_nil]
    rw [hs, List.drop_length] at hr
    cases hr
  | some e =>
    refine ⟨e, rfl, ?_⟩
    by_contra hn
    have hs : rho.stateBefore (k + 1) v = rho.stateBefore k v := by
      rw [rho.stateBefore_succ he]
      cases e <;> simp only [Model.Event.node] at hn <;>
        simp only [Model.Run.step, Function.update_of_ne (Ne.symm hn)]
    rw [hs, List.drop_length] at hr
    cases hr

end Simulation

end Consensus.Goldilocks.Dynasty
end
