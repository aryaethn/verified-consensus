module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Events
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Targets

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape

/-- The stock one-element pending window survives registry rotation. Consequently
an accepting finality test is the first test of its block. -/
theorem replay_pending_length {gp : FGParams} {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hr : replay gp c = some s) :
    s.pending.length ≤ 1 := by
  apply replay_induction gp (P := fun _ s => s.pending.length ≤ 1) ?_ ?_ hr
  · exact Nat.zero_le _
  · intro pre s B t _ ih ht
    obtain ⟨_, rfl⟩ := (stateTransition_eq_some gp).mp ht
    change (heightEvents gp.toFGParams s.cfg (countingState s B)).pending.length ≤ 1
    have mid : (countingState s B).pending.length ≤ 1 := by
      rw [(countingState_fields s B).2.2.2.2]
      exact ih
    have post : (finalizedCountingState s.cfg (countingState s B)).pending.length ≤ 1 := by
      unfold finalizedCountingState
      split <;> exact le_trans (List.length_filter_le _ _) mid
    unfold heightEvents
    dsimp only
    split_ifs
    · dsimp only [FG.ChainState.advance]
      simp only [List.length_drop, FG.FGParams.KW]
      omega
    · simpa only [FG.ChainState.advance] using post
    · exact post

/-- A selected finality pair occupies the only pending position. In particular,
no earlier finality receipt can shadow its event with another checkpoint. -/
theorem selected_pending_singleton {gp : FGParams} {c : List (FGBlock gp.n)}
    {s : ChainState gp.n gp.registry.App} (hr : replay gp c = some s)
    (B : FGBlock gp.n) {p : Nat × Nat}
    (hp : bestFinal s.cfg (countingState s B) = some p) :
    (countingState s B).pending = [p] := by
  have hl := replay_pending_length hr
  have hm := (bestFinal_mem s.cfg (countingState s B) hp).1
  rw [(countingState_fields s B).2.2.2.2] at hm ⊢
  cases he : s.pending with
  | nil => simp only [he, List.not_mem_nil] at hm
  | cons q qs =>
    have hlen : qs.length = 0 := by simp only [he, List.length_cons] at hl; omega
    have hqs := List.length_eq_zero_iff.mp hlen
    rw [he, hqs] at hm
    rw [hqs]
    rw [List.mem_singleton] at hm
    exact congrArg List.singleton hm.symm

set_option backward.isDefEq.respectTransparency false in
/-- The selected finality certificate is the first concrete receipt of its block,
before any indistinguishable target or progress event. -/
theorem selected_receipt_first {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (st : AsChainShape.State sp R binding) (B : Blk sp)
    (hs : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st.fg)
    {next : Store sp.toParams (AC.Payload sp.n) R}
    (htime : ¬ sp.toParams.slotOf st.envelope.now < B.slot)
    (hadmit : Store.onBlock AsChainShape.encodeAC st.fg B = some next)
    {p : Nat × Nat}
    (hselect : bestFinal (st.fg.chainState (B.parent.getD sp.genesisRoot)).cfg
      (countingState (st.fg.chainState (B.parent.getD sp.genesisRoot))
        (Store.blockView AsChainShape.encodeAC B)) = some p) :
    ∃ r rs, AsChainShape.receipts st B = r :: rs ∧
      r.preState = st.fg.chainState (B.parent.getD sp.genesisRoot) ∧
      r.candidate = (st.fg.chains (B.parent.getD sp.genesisRoot)).map
        (Store.blockView AsChainShape.encodeAC) ++ [Store.blockView AsChainShape.encodeAC B] ∧
      r.test.height = p.1 ∧ r.test.signers = (countingState r.preState
        (Store.blockView AsChainShape.encodeAC B)).fin p.1 ∧
      r.test.previous = r.preState.cfg.previous ∧ r.test.current = r.preState.cfg.current ∧
      r.test.passed = true ∧ r.checkpoint = some p.2 := by
  have hr := Store.chains_replay hs (B.parent.getD sp.genesisRoot)
  have hp := selected_pending_singleton hr (Store.blockView AsChainShape.encodeAC B) hselect
  have hq := (bestFinal_mem _ _ hselect).2
  have tests := AsChainShape.blockTests_of_admitted st.node st.envelope.now B htime hadmit
  obtain ⟨pr, t, hpar, _, _, _, ht, _⟩ := Store.onBlock_eq_some hadmit
  have admission := ((stateTransition_eq_some _).mp ht).1
  have admiss : (st.fg.chainState (B.parent.getD sp.genesisRoot)).s <
      (Store.blockView AsChainShape.encodeAC B).slot ∧
      ∀ a ∈ (Store.blockView AsChainShape.encodeAC B).atts, a.WellFormed ∧
        (st.fg.chainState (B.parent.getD sp.genesisRoot)).toChainState.validAtt a := by
    rw [hpar, Option.getD_some]
    exact admission
  unfold AsChainShape.receipts
  dsimp only
  dsimp only [AsChainShape.State.node, Params.fg] at tests ⊢
  rw [tests]
  unfold transitionTests
  dsimp only
  rw [ite_eq_left admiss]
  simp only [hp, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.zipIdx_cons]
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact decide_eq_true hq
  · simp only [List.length_singleton, Nat.zero_lt_succ, hselect,
      Option.bind_some, List.getElem?_cons_zero, ↓reduceIte]

/-- Acceptance cannot be shadowed by a later receipt with the same event. Only
the segment before this receipt needs to be excluded. -/
theorem accepted_of_first_match {sp : AC.ACParams} {binding : VoteBinding}
    {V : Type} [DecidableEq V] (epochOf : Nat → Nat) (key : Fin sp.n ≃ V)
    (pre st : AsChainShape.State sp (canonicalRegistry _ epochOf) binding)
    (r : AsChainShape.Receipt sp (canonicalRegistry _ epochOf)) (before after : List _)
    (hseg : st.consumed.drop pre.consumed.length = before ++ r :: after)
    (hpass : r.test.passed = true) {root : Nat} (hroot : r.checkpoint = some root)
    (hfirst : ∀ q ∈ before,
      AsChainShape.reindexEvent key (AsChainShape.testEvent sp epochOf r) ≠
        AsChainShape.reindexEvent key (AsChainShape.testEvent sp epochOf q)) :
    AsChainShape.accepted epochOf key pre st
      (AsChainShape.reindexEvent key (AsChainShape.testEvent sp epochOf r)) =
      some ((AsChainShape.prefixThrough sp.genesisRoot root r.candidate).map (·.root)) := by
  classical
  unfold AsChainShape.accepted
  rw [hseg]
  apply List.findSome?_eq_some_iff.mpr
  refine ⟨before, r, after, rfl, ?_, ?_⟩
  · simp only [hpass, and_self, ↓reduceIte, hroot, Option.map_some]
  · intro q hq
    rw [ite_eq_right (fun h => hfirst q hq h.1)]

set_option backward.isDefEq.respectTransparency false in
/-- The first selected-finality receipt is accepted exactly, with no assumption
that later tests have different events. This is the block-local acceptance bridge. -/
theorem selected_block_acceptance {sp : AC.ACParams} {binding : VoteBinding}
    {V : Type} [DecidableEq V] (epochOf : Nat → Nat) (key : Fin sp.n ≃ V)
    (st : AsChainShape.State sp (canonicalRegistry _ epochOf) binding) (B : Blk sp)
    (hs : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st.fg)
    {next : Store sp.toParams (AC.Payload sp.n) (canonicalRegistry _ epochOf)}
    (htime : ¬ sp.toParams.slotOf st.envelope.now < B.slot)
    (hadmit : Store.onBlock AsChainShape.encodeAC st.fg B = some next)
    {p : Nat × Nat}
    (hselect : bestFinal (st.fg.chainState (B.parent.getD sp.genesisRoot)).cfg
      (countingState (st.fg.chainState (B.parent.getD sp.genesisRoot))
        (Store.blockView AsChainShape.encodeAC B)) = some p) :
    ∃ r ∈ AsChainShape.receipts st B,
      r.preState = st.fg.chainState (B.parent.getD sp.genesisRoot) ∧
      r.test.height = p.1 ∧ r.test.previous = r.preState.cfg.previous ∧
      r.test.current = r.preState.cfg.current ∧ r.test.passed = true ∧
      r.checkpoint = some p.2 ∧
      AsChainShape.accepted epochOf key st
        { st with consumed := st.consumed ++ AsChainShape.receipts st B }
        (AsChainShape.reindexEvent key (AsChainShape.testEvent sp epochOf r)) =
          some ((AsChainShape.prefixThrough sp.genesisRoot p.2 r.candidate).map (·.root)) := by
  obtain ⟨r, rs, he, hpre, _, hh, _, hp, hc, hpass, hroot⟩ :=
    selected_receipt_first st B hs htime hadmit hselect
  refine ⟨r, he ▸ List.mem_cons_self, hpre, hh, hp, hc, hpass, hroot, ?_⟩
  refine accepted_of_first_match epochOf key _ _ r [] rs ?_ hpass hroot ?_
  · change (st.consumed ++ AsChainShape.receipts st B).drop st.consumed.length = _
    rw [List.drop_left, he]
    rfl
  · intro q hq
    cases hq

set_option backward.isDefEq.respectTransparency false in
/-- A selected-finality batch accepts its checkpoint in the full transition
segment. Earlier batches cannot shadow it when their candidate tips differ. -/
theorem selected_batch_acceptance {sp : AC.ACParams} {binding : VoteBinding}
    {V : Type} [DecidableEq V] (epochOf : Nat → Nat) (key : Fin sp.n ≃ V)
    (pre post st : AsChainShape.State sp (canonicalRegistry _ epochOf) binding) (B : Blk sp)
    (hs : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st.fg)
    {next : Store sp.toParams (AC.Payload sp.n) (canonicalRegistry _ epochOf)}
    (htime : ¬ sp.toParams.slotOf st.envelope.now < B.slot)
    (hadmit : Store.onBlock AsChainShape.encodeAC st.fg B = some next)
    {p : Nat × Nat}
    (hselect : bestFinal (st.fg.chainState (B.parent.getD sp.genesisRoot)).cfg
      (countingState (st.fg.chainState (B.parent.getD sp.genesisRoot))
        (Store.blockView AsChainShape.encodeAC B)) = some p)
    (before after : List (AsChainShape.Receipt sp (canonicalRegistry _ epochOf)))
    (hseg : post.consumed.drop pre.consumed.length =
      before ++ AsChainShape.receipts st B ++ after)
    (htips : ∀ q ∈ before, (q.candidate.map (·.root)).getLast? ≠ some B.root) :
    ∃ r ∈ post.consumed.drop pre.consumed.length,
      r.candidate = (st.fg.chains (B.parent.getD sp.genesisRoot)).map
        (Store.blockView AsChainShape.encodeAC) ++ [Store.blockView AsChainShape.encodeAC B] ∧
      r.preState = st.fg.chainState (B.parent.getD sp.genesisRoot) ∧
      r.test.height = p.1 ∧ r.test.signers = (countingState r.preState
        (Store.blockView AsChainShape.encodeAC B)).fin p.1 ∧
      r.test.previous = r.preState.cfg.previous ∧ r.test.current = r.preState.cfg.current ∧
      r.test.passed = true ∧ r.checkpoint = some p.2 ∧
      AsChainShape.accepted epochOf key pre post
        (AsChainShape.reindexEvent key (AsChainShape.testEvent sp epochOf r)) =
          some ((AsChainShape.prefixThrough sp.genesisRoot p.2 r.candidate).map (·.root)) := by
  obtain ⟨r, rs, he, hpre, hcan, hh, hv, hp, hc, hpass, hroot⟩ :=
    selected_receipt_first st B hs htime hadmit hselect
  have hseg' : post.consumed.drop pre.consumed.length = before ++ r :: (rs ++ after) := by
    rw [hseg, he, List.append_assoc, List.cons_append]
  refine ⟨r, hseg' ▸ List.mem_append_right _ List.mem_cons_self,
    hcan, hpre, hh, hv, hp, hc, hpass, hroot, ?_⟩
  refine accepted_of_first_match epochOf key _ _ r before (rs ++ after) hseg' hpass hroot ?_
  intro q hq eq
  have hcan' := congrArg (fun e : Valset.TestEvent V => e.candidate) eq
  change r.candidate.map (·.root) = q.candidate.map (·.root) at hcan'
  apply htips q hq
  rw [← hcan', hcan, List.map_append, List.map_singleton, List.getLast?_concat]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Root-prefix acceptance and the store's ancestry lookup agree on the same
held replay, not merely on their final root. -/
theorem held_prefixThrough {sp : AC.ACParams} {R : Registry sp.n}
    {st : Store sp.toParams (AC.Payload sp.n) R}
    (hs : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st)
    {chain : List (FGBlock sp.n)} {s : ChainState sp.n R.App}
    (hr : replay { sp.toParams.fg with registry := R } chain = some s)
    (hl : ParentLinked sp.genesisRoot chain)
    (hu : (chain.map (·.root)).Nodup)
    (hm : ∀ b ∈ chain, ∃ B ∈ st.toStore.tree, Store.blockView AsChainShape.encodeAC B = b)
    {b : FGBlock sp.n} (hb : b ∈ chain) (hg : b.root ≠ sp.genesisRoot) :
    AsChainShape.prefixThrough sp.genesisRoot b.root chain =
      (st.chains b.root).map (Store.blockView AsChainShape.encodeAC) := by
  obtain ⟨pre, suf, he⟩ := List.mem_iff_append.mp hb
  have hp : pre ++ [b] <+: chain := ⟨suf, by rw [he, List.append_assoc]; rfl⟩
  have hnot : ∀ x ∈ pre, x.root ≠ b.root := by
    rw [he, List.map_append, List.map_cons, List.nodup_append] at hu
    intro x hx eq
    exact hu.2.2 x.root (List.mem_map.mpr ⟨x, hx, rfl⟩) b.root
      (List.mem_cons_self) eq
  have hprefix := prefixThrough_capture sp.genesisRoot pre b suf hg hnot
  obtain ⟨t, ht⟩ := replay_prefix_success _ hr hp
  have hlinked : ParentLinked sp.genesisRoot (pre ++ [b]) := by
    apply ((parentLinked_append sp.genesisRoot (pre ++ [b]) suf).mp _).1
    simpa only [List.append_assoc, he, List.singleton_append] using hl
  have ancestry := AsChainShape.held_replay_ancestry hs ht hlinked
    (fun x hx => hm x (hp.subset hx))
  have hlast : t.L = b.root := by
    rw [replay_append, Option.bind_eq_some_iff] at ht
    obtain ⟨u, _, hb⟩ := ht
    exact (stateTransition_latest _ hb).1
  rw [he, hprefix]
  exact ancestry.trans (by rw [hlast])

set_option backward.isDefEq.respectTransparency false in
/-- The selected finality event's accepted prefix is the exact current stored
read ancestry, even when its certificate candidate extends beyond the read. -/
theorem finality_prefixThrough {sp : AC.ACParams} {R : Registry sp.n}
    {st : Store sp.toParams (AC.Payload sp.n) R}
    (hs : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st)
    {chain candidate : List (FGBlock sp.n)} {j root : Nat}
    {s : ChainState sp.n R.App} {votes : Finset (Fin sp.n)}
    (hf : FinalityEvent { sp.toParams.fg with registry := R }
      chain j root s votes candidate)
    (hl : ParentLinked sp.genesisRoot chain)
    (hm : ∀ b ∈ chain, ∃ B ∈ st.toStore.tree, Store.blockView AsChainShape.encodeAC B = b)
    (hu : (candidate.map (·.root)).Nodup) (hg : root ≠ sp.genesisRoot) :
    AsChainShape.prefixThrough sp.genesisRoot root candidate =
      (st.chains root).map (Store.blockView AsChainShape.encodeAC) := by
  obtain ⟨pre, B, suf, t, he, hc, hr, ht, hbest, _⟩ :=
    (finalityEvent_iff _ _ _ _ _ _ _).mp hf
  have hpending := (bestFinal_mem s.cfg (countingState s B) hbest).1
  rw [(countingState_fields s B).2.2.2.2] at hpending
  have hroot := (Store.replay_roots hr).2.2.2 (j, root) hpending
  rcases List.mem_cons.mp hroot with heq | hmroot
  · exact (hg heq).elim
  obtain ⟨b, hb, hbr⟩ := List.mem_map.mp hmroot
  have hp : candidate <+: chain := ⟨suf, by rw [he, hc, List.append_assoc]; rfl⟩
  have hlinked : ParentLinked sp.genesisRoot candidate := by
    obtain ⟨tail, ht⟩ := hp
    exact ((parentLinked_append sp.genesisRoot candidate tail).mp (ht ▸ hl)).1
  have hrep : replay { sp.toParams.fg with registry := R } candidate = some t := by
    rw [hc, replay_append, hr, Option.bind_some, ht]
  change b.root = root at hbr
  rw [← hbr]
  apply held_prefixThrough hs hrep hlinked hu (fun x hx => hm x (hp.subset hx))
  · rw [hc]
    exact List.mem_append_left _ hb
  · exact hbr ▸ hg

set_option backward.isDefEq.respectTransparency false in
/-- A non-genesis cached finalization retains an actual selected-finality event
on one of the reader's archived histories. -/
theorem cached_finality_event {sp : AC.ACParams} {R : Registry sp.n}
    {st : Store sp.toParams (AC.Payload sp.n) R}
    (hs : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st)
    (hg : st.F.root ≠ sp.genesisRoot) :
    ∃ Y ∈ st.toStore.tree, ∃ j s votes candidate,
      FinalityEvent { sp.toParams.fg with registry := R }
        ((st.chains Y.root).map (Store.blockView AsChainShape.encodeAC))
        j st.F.root s votes candidate := by
  obtain ⟨Y, hY, hF⟩ := (Store.cache_invariants hs).2.2.2.2.2.2
  have hr := Store.chains_replay hs Y.root
  have ho := replay_ordered _ hr
  have hpos : 1 ≤ (st.chainState Y.root).hF := by
    by_contra hn
    have hz : (st.chainState Y.root).hF = 0 := by omega
    have he := ho.final_zero hz
    exact hg (hF.symm.trans he)
  obtain ⟨s, votes, candidate, hf⟩ := replay_finality_event _ hr hpos
  refine ⟨Y, hY, (st.chainState Y.root).hF, s, votes, candidate, ?_⟩
  simpa only [show (st.chainState Y.root).F = st.F.root from hF] using hf

/-- A justification receipt accepts its exact target, not merely its quorum verdict. -/
theorem justification_checkpoint {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} {r : AsChainShape.Receipt sp R}
    (ho : AsChainShape.ReceiptOrigin (binding := binding) r)
    (hh : r.test.height = r.preState.h)
    (b : FGBlock sp.n) (hb : r.candidate.getLast? = some b)
    (hg : JustificationGuard r.preState.cfg
      (finalizedCountingState r.preState.cfg
        (countingState r.preState b))) :
    r.checkpoint = some r.preState.Th := by
  obtain ⟨st, B, hs, hr⟩ := (AsChainShape.receiptOrigin_iff r).mp ho
  obtain ⟨hc, hp, ht⟩ := AsChainShape.mem_receipts st B hr
  have hrp := (AsChainShape.receipt_origin_facts ho).2.1
  have ordered := replay_ordered _ hrp
  have hlast : b = Store.blockView AsChainShape.encodeAC B := by
    rw [hc, List.getLast?_concat] at hb
    exact (Option.some.inj hb).symm
  rw [hlast, hp] at hg
  obtain ⟨next, hn⟩ := AsChainShape.test_admission st B ht
  have timely : ¬ sp.toParams.slotOf st.envelope.now < B.slot := by
    intro h
    unfold Node.blockTests at ht
    rw [ite_eq_left h] at ht
    cases ht
  have tests := AsChainShape.blockTests_of_admitted st.node st.envelope.now B timely hn
  obtain ⟨⟨test, i⟩, hm, he⟩ := List.mem_map.mp hr
  have hidx := List.mk_mem_zipIdx_iff_getElem?.mp hm
  obtain ⟨pr, t, hpar, _, _, _, htrans, _⟩ := Store.onBlock_eq_some hn
  have htrans' : stateTransition { sp.toParams.fg with registry := R }
      (st.fg.chainState (B.parent.getD sp.genesisRoot))
      (Store.blockView AsChainShape.encodeAC B) = some t := by
    rw [hpar]; exact htrans
  dsimp only [AsChainShape.State.node, Params.fg] at tests hidx hg
  rw [tests] at hidx
  unfold transitionTests at hidx
  dsimp only [Params.fg] at hidx
  split_ifs at hidx with hadm
  case neg => cases hidx
  simp only [List.append_nil] at hidx
  have height : test.height = (st.fg.chainState (B.parent.getD sp.genesisRoot)).h := by
    rw [← hp]
    exact (congrArg (fun x : AsChainShape.Receipt sp R => x.test.height) he).trans hh
  have hmid := countingState_fields
    (st.fg.chainState (B.parent.getD sp.genesisRoot)) (Store.blockView AsChainShape.encodeAC B)
  have index : i = (countingState
      (st.fg.chainState (B.parent.getD sp.genesisRoot))
      (Store.blockView AsChainShape.encodeAC B)).pending.length := by
    by_contra hne
    obtain ⟨hi, htest⟩ := List.getElem?_eq_some_iff.mp hidx
    simp only [List.length_append, List.length_map, List.length_singleton] at hi
    have hil : i < (countingState
        (st.fg.chainState (B.parent.getD sp.genesisRoot))
        (Store.blockView AsChainShape.encodeAC B)).pending.length := by omega
    rw [List.getElem_append_left (by simpa using hil), List.getElem_map] at htest
    have heh := congrArg QuorumTest.height htest
    dsimp only at heh
    have mem := List.getElem_mem hil
    have eqp := hmid.2.2.2.2.trans (congrArg (·.pending) hp.symm)
    have mem' := (congrArg (fun ps => _ ∈ ps) eqp).mp mem
    have hpend := ordered.pending _ mem'
    have hlt := ordered.hj_lt_h
    rw [hp] at hlt hpend
    omega
  rw [← he]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left ⟨index, hg⟩]
  rw [← hp]
  exact congrArg some ((finalizedCountingState_fields r.preState.cfg
    (countingState r.preState (Store.blockView AsChainShape.encodeAC B))).2.1.trans
      (countingState_fields r.preState (Store.blockView AsChainShape.encodeAC B)).2.1)

set_option backward.isDefEq.respectTransparency false in
/-- A finality event on the reader's history is accepted by the original handler
batch, retaining its exact candidate, pre-state, signer set and installed pair. -/
theorem finality_batch_acceptance {sp : AC.ACParams} {binding : VoteBinding}
    {V : Type} [DecidableEq V] (epochOf : Nat → Nat) (key : Fin sp.n ≃ V)
    (pre post st : AsChainShape.State sp (canonicalRegistry _ epochOf) binding) (B : Blk sp)
    (hs : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st.fg)
    {next : Store sp.toParams (AC.Payload sp.n) (canonicalRegistry _ epochOf)}
    (htime : ¬ sp.toParams.slotOf st.envelope.now < B.slot)
    (hadmit : Store.onBlock AsChainShape.encodeAC st.fg B = some next)
    {chain candidate : List (FGBlock sp.n)} {j root : Nat}
    {s : ChainState sp.n CanonApp} {votes : Finset (Fin sp.n)}
    (hf : FinalityEvent { sp.toParams.fg with registry := canonicalRegistry _ epochOf }
      chain j root s votes candidate)
    (hcan : candidate = (st.fg.chains (B.parent.getD sp.genesisRoot)).map
      (Store.blockView AsChainShape.encodeAC) ++ [Store.blockView AsChainShape.encodeAC B])
    (before after : List (AsChainShape.Receipt sp (canonicalRegistry _ epochOf)))
    (hseg : post.consumed.drop pre.consumed.length =
      before ++ AsChainShape.receipts st B ++ after)
    (htips : ∀ q ∈ before, (q.candidate.map (·.root)).getLast? ≠ some B.root) :
    ∃ r ∈ post.consumed.drop pre.consumed.length,
      r.candidate = candidate ∧ r.preState = s ∧ r.test.height = j ∧
      r.test.signers = votes ∧ r.test.previous = s.cfg.previous ∧
      r.test.current = s.cfg.current ∧ r.test.passed = true ∧
      r.checkpoint = some root ∧
      AsChainShape.accepted epochOf key pre post
        (AsChainShape.reindexEvent key (AsChainShape.testEvent sp epochOf r)) =
          some ((AsChainShape.prefixThrough sp.genesisRoot root candidate).map (·.root)) := by
  obtain ⟨prior, b, suffix, t, _, hc, hr, _, hbest, hvotes⟩ :=
    (finalityEvent_iff _ _ _ _ _ _ _).mp hf
  have he := hc.symm.trans hcan
  have hprefix := congrArg List.dropLast he
  simp only [List.dropLast_concat] at hprefix
  have hb := congrArg List.getLast? he
  simp only [List.getLast?_concat, Option.some.injEq] at hb
  have hstate : st.fg.chainState (B.parent.getD sp.genesisRoot) = s := by
    have hrep := Store.chains_replay hs (B.parent.getD sp.genesisRoot)
    rw [← hprefix] at hrep
    exact Option.some.inj (hrep.symm.trans hr)
  have hselect : bestFinal (st.fg.chainState (B.parent.getD sp.genesisRoot)).cfg
      (countingState (st.fg.chainState (B.parent.getD sp.genesisRoot))
        (Store.blockView AsChainShape.encodeAC B)) = some (j, root) := by
    rw [hstate, ← hb]
    exact hbest
  obtain ⟨r, hmem, hrc, hrp, hh, hv, hp, hq, hpass, hroot, ha⟩ :=
    selected_batch_acceptance epochOf key pre post st B hs htime hadmit hselect before after
      hseg htips
  have hrc' := hrc.trans hcan.symm
  have hrp' := hrp.trans hstate
  refine ⟨r, hmem, hrc', hrp', hh, ?_, ?_, ?_, hpass, hroot, ?_⟩
  · rw [hv, hrp', ← hb]
    exact hvotes.symm
  · exact hp.trans (congrArg (fun x => x.cfg.previous) hrp')
  · exact hq.trans (congrArg (fun x => x.cfg.current) hrp')
  · simpa only [hrc'] using ha

/-- Concrete acceptance is preserved by the fixed engine reader at the receipt's
actual consumed transition, rather than at an arbitrary later cut. -/
theorem receipt_engine_acceptance {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (v : V) (k : Nat)
    (r : AsChainShape.Receipt (S.params (Model.pubOf run.1) hn) (canonicalRegistry _ epochOf))
    (hr : r ∈ (Simulation.stateAt S epochOf run.2 hn v (k + 1)).consumed.drop
      (Simulation.stateAt S epochOf run.2 hn v k).consumed.length) :
    (AsChainShape.engineReadouts S epochOf V).acceptance run v (k + 1)
      (AsChainShape.reindexEvent run.2.key (AsChainShape.testEvent _ epochOf r)) =
      AsChainShape.accepted epochOf run.2.key (Simulation.stateAt S epochOf run.2 hn v k)
        (Simulation.stateAt S epochOf run.2 hn v (k + 1))
        (AsChainShape.reindexEvent run.2.key (AsChainShape.testEvent _ epochOf r)) := by
  obtain ⟨e, he, hv⟩ := Simulation.consumed_transition_event S epochOf run.2 hn v k r hr
  simp only [Valset.EngineReadouts.acceptance, he, ite_eq_left hv]
  dsimp only [AsChainShape.engineReadouts]
  rw [dite_eq_left hn]

end Consensus.Goldilocks.Dynasty.Binding
end
