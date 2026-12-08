module
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Forwarding
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Outbox
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Envelope
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EngineQueue
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDelivery

set_option linter.style.longFile 1700
public section

/-! # Native available-chain forwarding queues

The registry-indexed handler uses the stock publication envelope. These facts
retain the native handler result; they do not replay a stock FG transition.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Native handler application preserves the installed vote authenticator. -/
theorem apply_voteIO (st : AsChainShape.State sp R binding) origin r :
    (AsChainShape.apply st origin r).envelope.voteIO = st.envelope.voteIO := by rfl

theorem processOne_voteIO (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o :
    (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.voteIO =
      st.envelope.voteIO := by
  classical
  have relay (e : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      (relayIf e c o).voteIO = e.voteIO := by
    unfold relayIf
    split <;> rfl
  unfold NodeAsChainShape.processOne
  split
  · dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [relay]
    rfl
  · rfl
  · dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [relay]
  · rfl

mutual
theorem visit_voteIO (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) :
    (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.voteIO =
      st.envelope.voteIO := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_voteIO io hs st _
    · exact (visitList_voteIO io hs _ cs).trans (processOne_voteIO io hs st _)

theorem visitList_voteIO (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding)) :
    (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope.voteIO =
      st.envelope.voteIO := by
  cases os with
  | nil => rfl
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact (visitList_voteIO io hs _ os).trans (visit_voteIO io hs st o)
end

/-- Recursive receipt dispatch retains the same authenticator even across
registry-dependent block acceptances and refusals. -/
theorem process_voteIO (st : AsChainShape.State sp R binding) o hs :
    (AsChainShape.process st o hs).envelope.voteIO = st.envelope.voteIO :=
  visit_voteIO st.envelope.voteIO hs st o

theorem recordOwn_voteIO (st : AsChainShape.State sp R binding) o hs :
    (AsChainShape.recordOwn st o hs).envelope.voteIO = st.envelope.voteIO := by
  unfold AsChainShape.recordOwn
  split
  · rfl
  · unfold NodeAsChainShape.recordBlock
    split <;> rfl
  · rfl

theorem nodeTick_voteIO (st : AsChainShape.State sp R binding) sign release :
    (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).envelope.voteIO =
      st.envelope.voteIO := by
  classical
  unfold NodeAsChainShape.nodeTick
  split <;> rfl

theorem propose_voteIO (st : AsChainShape.State sp R binding) sign release s :
    (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st s).1.envelope.voteIO = st.envelope.voteIO := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> rfl

theorem fgUpdate_voteIO (st : AsChainShape.State sp R binding) sign release :
    (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).envelope.voteIO =
      st.envelope.voteIO := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · rfl
  · split
    · rfl
    · dsimp only [AsChainShape.adapter]
      split <;> rfl

theorem pollBatch_voteIO (st : AsChainShape.State sp R binding) release t :
    (AsChainShape.pollBatch release st t).1.envelope.voteIO = st.envelope.voteIO := by
  unfold AsChainShape.pollBatch
  dsimp only
  split <;> split
  · exact (fgUpdate_voteIO _ _ _).trans rfl
  · rfl
  · exact fgUpdate_voteIO _ _ _
  · rfl

/-- A native handler's authenticated fresh insertion queues the exact carried
object at its source clock. This is queue completeness, not engine release. -/
theorem apply_voteForward_of_admission (st : AsChainShape.State sp R binding) origin
    (r : NodeState (goldilocksNode sp) R × List (Cut (goldilocksNode sp)))
    (m : AC.Vote sp.n) (l : ACLabel (goldilocksNode sp)) (hl : .ac l ∈ r.2)
    (hsource : l.call = .message m ∨ ∃ e ∈ l.emits, e.msg = m)
    (hold : m ∉ st.node.ac.pool m.slot) (hnew : m ∈ r.1.ac.pool m.slot)
    {o : Wire sp.n binding}
    (hobj : (if m ∈ r.2.flatMap (fun
        | .fg _ => []
        | .ac l => l.emits.map (·.msg)) then
        (ownToken st.envelope.voteIO m).map (voteObj m) else origin) = some o) :
    (st.envelope.now, m, o) ∈ (AsChainShape.apply st origin r).envelope.voteForwards := by
  exact Goldilocks.Simulation.apply_voteForward_of_admission st.envelope origin
    (⟨r.1.fg.toStore, r.1.ac, r.1.record⟩, r.2) m l hl hsource hold hnew hobj

/-- A newly queued native forwarding entry retains its handler clock and
genuine pre/post pool insertion, rather than only a message-shaped candidate. -/
theorem apply_voteForward_fresh (st : AsChainShape.State sp R binding) origin
    (r : NodeState (goldilocksNode sp) R × List (Cut (goldilocksNode sp)))
    (t : Time) (m : AC.Vote sp.n) (o : Wire sp.n binding)
    (h : (t, m, o) ∈ (AsChainShape.apply st origin r).envelope.voteForwards)
    (hold : (t, m, o) ∉ st.envelope.voteForwards) :
    t = st.envelope.now ∧ m ∉ st.node.ac.pool m.slot ∧ m ∈ r.1.ac.pool m.slot := by
  exact Goldilocks.Simulation.apply_voteForward_fresh st.envelope origin
    (⟨r.1.fg.toStore, r.1.ac, r.1.record⟩, r.2) t m o h hold

/-- Every non-restart AC call's fresh pool insertion is queued by its native
handler, provided the actual wire/own-token lookup succeeds. -/
theorem acCall_pool_insertion_queued (st : AsChainShape.State sp R binding) origin
    (c : (goldilocksNode sp).Call) (hc : c ≠ .restart) (m : AC.Vote sp.n)
    (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (Node.acCall st.envelope.self st.node st.envelope.now c).1.ac.pool m.slot)
    {o : Wire sp.n binding}
    (hobj : (if m ∈ ((goldilocksNode sp).step st.envelope.self st.node.ac
        st.node.fg.toStore.toFrame st.envelope.now c).2.map (·.msg) then
        (ownToken st.envelope.voteIO m).map (voteObj m) else origin) = some o) :
    (st.envelope.now, m, o) ∈ (AsChainShape.apply st origin
      ((Node.acCall st.envelope.self st.node st.envelope.now c).1,
        [(Node.acCall st.envelope.self st.node st.envelope.now c).2])).envelope.voteForwards := by
  apply apply_voteForward_of_admission st origin _ m _ (List.mem_singleton_self _)
  · exact Compose.step_pool_insertion_source (FGP := List (FG.Att sp.n))
      st.envelope.self st.node.ac st.node.fg.toStore.toFrame st.envelope.now c hc m hold hnew
  · exact hold
  · exact hnew
  · simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Node.acCall] using hobj

/-- Fresh native admissions have a carried object when each actual emission
has its own token. Received admissions retain their actual receipt object. -/
private theorem apply_voteForward_exists (st : AsChainShape.State sp R binding) origin
    (r : NodeState (goldilocksNode sp) R × List (Cut (goldilocksNode sp)))
    (m : AC.Vote sp.n) (l : ACLabel (goldilocksNode sp)) (hl : .ac l ∈ r.2)
    (hsource : l.call = .message m ∨ ∃ e ∈ l.emits, e.msg = m)
    (hold : m ∉ st.node.ac.pool m.slot) (hnew : m ∈ r.1.ac.pool m.slot)
    (hown : ∀ l', Cut.ac l' ∈ r.2 → ∀ e ∈ l'.emits,
      ∃ z, ownToken st.envelope.voteIO e.msg = some z)
    (horigin : (∃ e ∈ l.emits, e.msg = m) ∨ ∃ o, origin = some o) :
    ∃ o, (st.envelope.now, m, o) ∈
      (AsChainShape.apply st origin r).envelope.voteForwards := by
  by_cases hm : m ∈ r.2.flatMap (fun
      | .fg _ => []
      | .ac l => l.emits.map (·.msg))
  · obtain ⟨c, hc, hmc⟩ := List.mem_flatMap.mp hm
    cases c with
    | fg _ => cases hmc
    | ac l' =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmc
      obtain ⟨z, hz⟩ := hown l' hc e he
      refine ⟨voteObj e.msg z,
        apply_voteForward_of_admission st origin r e.msg l hl hsource hold hnew ?_⟩
      rw [ite_eq_left hm, hz]
      rfl
  · rcases horigin with ⟨e, he, rfl⟩ | ⟨o, ho⟩
    · exact (hm (List.mem_flatMap.mpr ⟨_, hl, List.mem_map.mpr ⟨e, he, rfl⟩⟩)).elim
    · exact ⟨o, apply_voteForward_of_admission st origin r m l hl hsource hold hnew
        (by rw [ite_eq_right hm]; exact ho)⟩

/-- A non-restart native AC call needs no separate successful wire lookup:
its emitted tokens or its received object supply every fresh queued vote. -/
private theorem acCall_pool_insertion_exists (st : AsChainShape.State sp R binding) origin
    (c : (goldilocksNode sp).Call) (hc : c ≠ .restart) (m : AC.Vote sp.n)
    (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (Node.acCall st.envelope.self st.node st.envelope.now c).1.ac.pool m.slot)
    (hown : ∀ e ∈ ((goldilocksNode sp).step st.envelope.self st.node.ac
      st.node.fg.toStore.toFrame st.envelope.now c).2,
      ∃ z, ownToken st.envelope.voteIO e.msg = some z)
    (horigin : c = .message m → ∃ o, origin = some o) :
    ∃ o, (st.envelope.now, m, o) ∈ (AsChainShape.apply st origin
      ((Node.acCall st.envelope.self st.node st.envelope.now c).1,
        [(Node.acCall st.envelope.self st.node st.envelope.now c).2])).envelope.voteForwards := by
  have hsource := Compose.step_pool_insertion_source (FGP := List (FG.Att sp.n))
    st.envelope.self st.node.ac st.node.fg.toStore.toFrame st.envelope.now c hc m hold hnew
  apply apply_voteForward_exists st origin _ m _ (List.mem_singleton_self _)
    hsource hold hnew
  · intro l hl e he
    cases Cut.ac.inj (List.mem_singleton.mp hl)
    exact hown e he
  · rcases hsource with h | h
    · exact Or.inr (horigin h)
    · exact Or.inl h

/-- A successful dynasty block handler queues every fresh vote under the
same own-token gate as the unchanged AC handler. -/
private theorem onBlock_pool_insertion_queued (st : AsChainShape.State sp R binding)
    (hg : ∀ m : AC.Vote sp.n, st.node.ac.mayVote m.slot = true →
      ∃ z, ownToken st.envelope.voteIO m = some z)
    (B : Blk sp) (m : AC.Vote sp.n) (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node
      st.envelope.now B).1.ac.pool m.slot) :
    ∃ o, (st.envelope.now, m, o) ∈ (AsChainShape.apply st none
      (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node
        st.envelope.now B)).envelope.voteForwards := by
  classical
  unfold Node.onBlock at hnew ⊢
  split_ifs at hnew ⊢
  · exact (hold hnew).elim
  · split at hnew
    · exact (hold hnew).elim
    · rename_i fg hfg
      have hsource := Compose.step_pool_insertion_source (FGP := List (FG.Att sp.n))
        st.envelope.self st.node.ac fg.toStore.toFrame st.envelope.now (.block B)
        (by simp) m hold hnew
      apply apply_voteForward_exists st none _ m
        ⟨.block B, fg.toStore.toFrame,
          ((goldilocksNode sp).step st.envelope.self st.node.ac
            fg.toStore.toFrame st.envelope.now (.block B)).2⟩
        (by simp [Node.acCall]) hsource hold hnew
      · intro l hl e he
        simp only [Node.acCall, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with h | h
        · cases h
        · cases Cut.ac.inj h
          exact hg e.msg (AC.emits_mayVote _ _ _ _ _ e he)
      · rcases hsource with h | h
        · cases h
        · exact Or.inl h

/-- A received AC message uses its real wire origin for any fresh admission. -/
private theorem onMessage_pool_insertion_queued (st : AsChainShape.State sp R binding)
    (hg : ∀ m : AC.Vote sp.n, st.node.ac.mayVote m.slot = true →
      ∃ z, ownToken st.envelope.voteIO m = some z)
    (o : Wire sp.n binding) (v m : AC.Vote sp.n) (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (Node.onMessage st.envelope.self st.node st.envelope.now v).1.ac.pool m.slot) :
    ∃ w, (st.envelope.now, m, w) ∈ (AsChainShape.apply st (some o)
      (Node.onMessage st.envelope.self st.node st.envelope.now v)).envelope.voteForwards := by
  apply acCall_pool_insertion_exists st (some o) (.message v) (by simp) m hold hnew
  · intro e he
    exact hg e.msg (AC.emits_mayVote _ _ _ _ _ e he)
  · intro _
    exact ⟨o, rfl⟩

/-- Public ticks retain every fresh native AC vote in the forwarding queue. -/
private theorem nodeTick_pool_insertion_queued (st : AsChainShape.State sp R binding) sign release
    (hg : ∀ m : AC.Vote sp.n, st.node.ac.mayVote m.slot = true →
      ∃ z, ownToken st.envelope.voteIO m = some z)
    (m : AC.Vote sp.n) (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release)
      st).node.ac.pool m.slot) :
    ∃ o, (st.envelope.now, m, o) ∈
      (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).envelope.voteForwards := by
  classical
  unfold NodeAsChainShape.nodeTick at hnew ⊢
  split_ifs at hnew ⊢
  · apply acCall_pool_insertion_exists st none .tick (by simp) m hold hnew
    · intro e he
      exact hg e.msg (AC.emits_mayVote _ _ _ _ _ e he)
    · intro h
      cases h
  · exact (hold hnew).elim

private theorem processOne_pool_insertion_queued (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding)
    (hg : ∀ m : AC.Vote sp.n, st.node.ac.mayVote m.slot = true →
      ∃ z, ownToken st.envelope.voteIO m = some z)
    (o : Wire sp.n binding) (m : AC.Vote sp.n) (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).node.ac.pool m.slot) :
    ∃ w, (st.envelope.now, m, w) ∈ (NodeAsChainShape.processOne
      (wireCodec sp binding io) (AsChainShape.adapter (fun _ _ => true)
        (fun _ _ => true)) hs st o).envelope.voteForwards := by
  classical
  have relay (e : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      (relayIf e c o).voteForwards = e.voteForwards := by
    unfold relayIf
    split <;> rfl
  have relayAC (e : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      (relayIf e c o).node.ac = e.node.ac := by
    unfold relayIf
    split <;> rfl
  unfold NodeAsChainShape.processOne at hnew ⊢
  split at hnew
  · dsimp only [AsChainShape.adapter] at hnew ⊢
    rw (config := { transparency := .default }) [relay]
    change m ∈ (relayIf _ _ o).node.ac.pool m.slot at hnew
    rw (config := { transparency := .default }) [relayAC] at hnew
    exact onBlock_pool_insertion_queued _ hg _ m hold hnew
  · exact onMessage_pool_insertion_queued st hg o _ m hold hnew
  · exact (hold hnew).elim
  · exact (hold hnew).elim

private theorem processOne_mayVote (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) :
    (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).node.ac.mayVote =
      st.node.ac.mayVote := by
  classical
  have relayAC (e : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      (relayIf e c o).node.ac = e.node.ac := by
    unfold relayIf
    split <;> rfl
  unfold NodeAsChainShape.processOne
  split
  · dsimp only [AsChainShape.adapter]
    change (relayIf _ _ o).node.ac.mayVote = _
    rw (config := { transparency := .default }) [relayAC]
    change (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node
      st.envelope.now _).1.ac.mayVote = _
    unfold Node.onBlock
    split_ifs
    · rfl
    · split
      · rfl
      · exact AC.step_mayVote _ _ _ _ _
  · exact AC.step_mayVote _ _ _ _ _
  · rfl
  · rfl

private theorem processOne_voteForwards_subset (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) :
    st.envelope.voteForwards ⊆ (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o
      ).envelope.voteForwards := by
  classical
  have relay (e : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      (relayIf e c o).voteForwards = e.voteForwards := by
    unfold relayIf
    split <;> rfl
  unfold NodeAsChainShape.processOne
  split
  · dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [relay]
    exact List.subset_append_left _ _
  · exact List.subset_append_left _ _
  · dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [relay]
    exact List.subset_append_left _ _
  · exact List.Subset.refl _

mutual
private theorem visit_queue_fields (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) :
    let next := NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o
    next.node.ac.mayVote = st.node.ac.mayVote ∧
      st.envelope.voteForwards ⊆ next.envelope.voteForwards := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact ⟨processOne_mayVote io hs st _, processOne_voteForwards_subset io hs st _⟩
    · obtain ⟨hm, hq⟩ := visitList_queue_fields io hs _ cs
      exact ⟨hm.trans (processOne_mayVote io hs st _),
        fun _ h => hq (processOne_voteForwards_subset io hs st _ h)⟩

private theorem visitList_queue_fields (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding)) :
    let next := NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os
    next.node.ac.mayVote = st.node.ac.mayVote ∧
      st.envelope.voteForwards ⊆ next.envelope.voteForwards := by
  cases os with
  | nil => exact ⟨rfl, List.Subset.refl _⟩
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    obtain ⟨hm, hq⟩ := visitList_queue_fields io hs _ os
    obtain ⟨hm', hq'⟩ := visit_queue_fields io hs st o
    exact ⟨hm.trans hm', fun _ h => hq (hq' h)⟩
end

mutual
/-- Recursive native receipt dispatch retains a forwarding entry for every
fresh pool insertion, including admissions in carried descendants. -/
private theorem visit_pool_insertion_queued (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding)
    (hg : ∀ m : AC.Vote sp.n, st.node.ac.mayVote m.slot = true →
      ∃ z, ownToken st.envelope.voteIO m = some z)
    (o : Wire sp.n binding) (m : AC.Vote sp.n) (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).node.ac.pool m.slot) :
    ∃ w, (st.envelope.now, m, w) ∈ (NodeAsChainShape.visit
      (wireCodec sp binding io) (AsChainShape.adapter (fun _ _ => true)
        (fun _ _ => true)) hs st o).envelope.voteForwards := by
  classical
  cases o with
  | mk a b cs =>
    rw [NodeAsChainShape.visit] at hnew ⊢
    split_ifs at hnew ⊢
    · exact processOne_pool_insertion_queued io hs st hg _ m hold hnew
    · let next := NodeAsChainShape.processOne (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st (.mk a b cs)
      by_cases hm : m ∈ next.node.ac.pool m.slot
      · obtain ⟨w, hw⟩ := processOne_pool_insertion_queued io hs st hg _ m hold hm
        exact ⟨w, (visitList_queue_fields io hs next cs).2 hw⟩
      · have hg' : ∀ m : AC.Vote sp.n, next.node.ac.mayVote m.slot = true →
            ∃ z, ownToken next.envelope.voteIO m = some z := by
          intro m hm
          rw [processOne_mayVote] at hm
          rw [processOne_voteIO]
          exact hg m hm
        obtain ⟨w, hw⟩ := visitList_pool_insertion_queued io hs next hg' cs m hm hnew
        have htime := congrArg Prod.snd (processOne_identity io hs st (.mk a b cs))
        change next.envelope.now = st.envelope.now at htime
        rw [htime] at hw
        exact ⟨w, hw⟩

private theorem visitList_pool_insertion_queued (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding)
    (hg : ∀ m : AC.Vote sp.n, st.node.ac.mayVote m.slot = true →
      ∃ z, ownToken st.envelope.voteIO m = some z)
    (os : List (Wire sp.n binding)) (m : AC.Vote sp.n) (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).node.ac.pool m.slot) :
    ∃ w, (st.envelope.now, m, w) ∈ (NodeAsChainShape.visitList
      (wireCodec sp binding io) (AsChainShape.adapter (fun _ _ => true)
        (fun _ _ => true)) hs st os).envelope.voteForwards := by
  cases os with
  | nil => exact (hold hnew).elim
  | cons o os =>
    rw [NodeAsChainShape.visitList] at hnew ⊢
    let next := NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o
    by_cases hm : m ∈ next.node.ac.pool m.slot
    · obtain ⟨w, hw⟩ := visit_pool_insertion_queued io hs st hg o m hold hm
      exact ⟨w, (visitList_queue_fields io hs next os).2 hw⟩
    · have hg' : ∀ m : AC.Vote sp.n, next.node.ac.mayVote m.slot = true →
          ∃ z, ownToken next.envelope.voteIO m = some z := by
        intro m hm
        rw [(visit_queue_fields io hs st o).1] at hm
        rw [visit_voteIO]
        exact hg m hm
      obtain ⟨w, hw⟩ := visitList_pool_insertion_queued io hs next hg' os m hm hnew
      have htime := congrArg Prod.snd (visit_identity io hs st o)
      change next.envelope.now = st.envelope.now at htime
      rw [htime] at hw
      exact ⟨w, hw⟩
end

/-- Processing a whole native receipt queues every newly admitted AC vote. -/
theorem process_pool_insertion_queued (st : AsChainShape.State sp R binding) o hs
    (hg : ∀ m : AC.Vote sp.n, st.node.ac.mayVote m.slot = true →
      ∃ z, ownToken st.envelope.voteIO m = some z)
    (m : AC.Vote sp.n) (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (AsChainShape.process st o hs).node.ac.pool m.slot) :
    ∃ w, (st.envelope.now, m, w) ∈ (AsChainShape.process st o hs).envelope.voteForwards :=
  visit_pool_insertion_queued _ hs st hg o m hold hnew

/-- Recording the engine's own block also retains any newly admitted vote. -/
private theorem recordOwn_pool_insertion_queued (st : AsChainShape.State sp R binding) o hs
    (hg : ∀ m : AC.Vote sp.n, st.node.ac.mayVote m.slot = true →
      ∃ z, ownToken st.envelope.voteIO m = some z)
    (m : AC.Vote sp.n) (hold : m ∉ st.node.ac.pool m.slot)
    (hnew : m ∈ (AsChainShape.recordOwn st o hs).node.ac.pool m.slot) :
    ∃ w, (st.envelope.now, m, w) ∈ (AsChainShape.recordOwn st o hs).envelope.voteForwards := by
  classical
  unfold AsChainShape.recordOwn at hnew ⊢
  split at hnew
  · exact (hold hnew).elim
  · unfold NodeAsChainShape.recordBlock at hnew ⊢
    split at hnew
    · exact onBlock_pool_insertion_queued _ hg _ m hold hnew
    · exact (hold hnew).elim
  · exact (hold hnew).elim

/-- Native application retains the canonical carried vote and its actual
origin, or the same-token ordinary body that it queues for publication. -/
private theorem apply_voteForward_obj (st : AsChainShape.State sp R binding) origin r
    (t : Time) (m : AC.Vote sp.n) (w : Wire sp.n binding)
    (h : (t, m, w) ∈ (AsChainShape.apply st origin r).envelope.voteForwards) :
    (t, m, w) ∈ st.envelope.voteForwards ∨
      (∃ z, w = voteObj m z ∧ Body.vote (encodeVote m) z ∈
        (AsChainShape.apply st origin r).envelope.outbox ∧
        ownToken st.envelope.voteIO m = some z ∧
        ∃ l, Cut.ac l ∈ r.2 ∧ ∃ e ∈ l.emits, e.msg = m) ∨
      (origin = some w ∧ ∃ l, Cut.ac l ∈ r.2 ∧ l.call = .message m) := by
  classical
  change (t, m, w) ∈ (Goldilocks.AsChainShape.apply st.envelope origin
    (⟨r.1.fg.toStore, r.1.ac, r.1.record⟩, r.2)).voteForwards at h
  simp only [Goldilocks.AsChainShape.apply, List.mem_append] at h
  obtain h | h := h
  · exact Or.inl h
  obtain ⟨u, hu, he⟩ := List.mem_filterMap.mp h
  obtain ⟨w', hw', heq⟩ := Option.map_eq_some_iff.mp he
  cases heq
  right
  have hcand := List.mem_dedup.mp (List.mem_filter.mp hu).1
  split_ifs at hw' with hown
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hw'
    obtain ⟨c, hc, hmc⟩ := List.mem_flatMap.mp hown
    cases c with
    | fg _ => cases hmc
    | ac l =>
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp hmc
      refine Or.inl ⟨z, rfl, ?_, hz, l, hc, e, he', rfl⟩
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨.ac l, hc, ?_⟩
      apply List.mem_filterMap.mpr
      exact ⟨e, he', by rw [hz]; rfl⟩
  · refine Or.inr ⟨hw', ?_⟩
    obtain ⟨c, hc, hmc⟩ := List.mem_flatMap.mp hcand
    cases c with
    | fg _ => cases hmc
    | ac l =>
      rcases List.mem_append.mp hmc with hm | hm
      · refine ⟨l, hc, ?_⟩
        revert hm
        cases hcall : l.call <;> simp
        intro h
        exact h ▸ rfl
      · exact (hown (List.mem_flatMap.mpr ⟨.ac l, hc, hm⟩)).elim

private theorem processOne_voteForward_obj (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (t : Time) (m : AC.Vote sp.n) (w : Wire sp.n binding)
    (h : (t, m, w) ∈ (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.voteForwards) :
    (t, m, w) ∈ st.envelope.voteForwards ∨ ∃ z, w = voteObj m z ∧
      (Body.vote (encodeVote m) z ∈ (NodeAsChainShape.processOne (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.outbox ∨
        w = o) := by
  classical
  have relay (e : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      (relayIf e c o).voteForwards = e.voteForwards ∧
        (relayIf e c o).outbox = e.outbox := by
    unfold relayIf
    split <;> exact ⟨rfl, rfl⟩
  unfold NodeAsChainShape.processOne at h ⊢
  split at h
  · dsimp only [AsChainShape.adapter] at h ⊢
    rw (config := { transparency := .default }) [(relay _ _).1] at h
    rw (config := { transparency := .default }) [(relay _ _).2]
    rcases apply_voteForward_obj _ none _ t m w h with h | ⟨z, hz, hb, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨z, hz, Or.inl hb⟩
    · cases h
  · rename_i v he
    rcases apply_voteForward_obj st (some o) _ t m w h with h | ⟨z, hz, hb, _⟩ | ⟨h, l, hl, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨z, hz, Or.inl hb⟩
    · cases Option.some.inj h
      simp only [Node.onMessage, Node.acCall, List.mem_singleton] at hl
      cases Cut.ac.inj hl
      cases hc
      have he' : Goldilocks.AsChainShape.canonEvent sp io hs o = some (.message m) := he
      rcases Goldilocks.Simulation.canonEvent_eq_some he' with
        ⟨B, hB, _⟩ | ⟨v', z, hv, ho, _⟩ | ⟨a, ha, _⟩
      · cases hB
      · cases hv
        exact Or.inr ⟨z, ho, Or.inr rfl⟩
      · cases ha
  · dsimp only [AsChainShape.adapter] at h ⊢
    rw (config := { transparency := .default }) [(relay _ _).1] at h
    rw (config := { transparency := .default }) [(relay _ _).2]
    rcases apply_voteForward_obj st none _ t m w h with h | ⟨z, hz, hb, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨z, hz, Or.inl hb⟩
    · cases h
  · exact Or.inl h

mutual
/-- Every carried vote queued during native recursive processing is either
already accounted for, an own pending body, or an object of this receipt. -/
private theorem visit_voteForward_obj (io : VoteAuth sp.n binding) hs
    (L : Set (Wire sp.n binding)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (ho : ∀ w, Model.Obj.Contains o w → w ∈ L)
    (hbase : ∀ q ∈ st.envelope.voteForwards, ∃ z, q.2.2 = voteObj q.2.1 z ∧
      (Body.vote (encodeVote q.2.1) z ∈ st.envelope.outbox ∨ q.2.2 ∈ L)) :
    ∀ q ∈ (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.voteForwards,
      ∃ z, q.2.2 = voteObj q.2.1 z ∧
        (Body.vote (encodeVote q.2.1) z ∈ (NodeAsChainShape.visit (wireCodec sp binding io)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.outbox ∨
          q.2.2 ∈ L) := by
  classical
  have hp : ∀ q ∈ (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.voteForwards,
      ∃ z, q.2.2 = voteObj q.2.1 z ∧
        (Body.vote (encodeVote q.2.1) z ∈ (NodeAsChainShape.processOne (wireCodec sp binding io)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.outbox ∨
          q.2.2 ∈ L) := by
    rintro ⟨t, m, w⟩ hq
    rcases processOne_voteForward_obj io hs st o t m w hq with h | ⟨z, hz, hb | rfl⟩
    · obtain ⟨z, hz, hb | hb⟩ := hbase _ h
      · exact ⟨z, hz, Or.inl (processOne_outbox_mono io hs st o hb)⟩
      · exact ⟨z, hz, Or.inr hb⟩
    · exact ⟨z, hz, Or.inl hb⟩
    · exact ⟨z, hz, Or.inr (ho w (Model.Obj.Contains.refl w))⟩
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact hp
    · apply visitList_voteForward_obj io hs L _ cs _ hp
      intro c hc w hw
      exact ho w (Model.Obj.Contains.step hc hw)

private theorem visitList_voteForward_obj (io : VoteAuth sp.n binding) hs
    (L : Set (Wire sp.n binding)) (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding))
    (hos : ∀ o ∈ os, ∀ w, Model.Obj.Contains o w → w ∈ L)
    (hbase : ∀ q ∈ st.envelope.voteForwards, ∃ z, q.2.2 = voteObj q.2.1 z ∧
      (Body.vote (encodeVote q.2.1) z ∈ st.envelope.outbox ∨ q.2.2 ∈ L)) :
    ∀ q ∈ (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope.voteForwards,
      ∃ z, q.2.2 = voteObj q.2.1 z ∧
        (Body.vote (encodeVote q.2.1) z ∈ (NodeAsChainShape.visitList (wireCodec sp binding io)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope.outbox ∨
          q.2.2 ∈ L) := by
  cases os with
  | nil => exact hbase
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact visitList_voteForward_obj io hs L _ os
      (fun c hc => hos c (List.mem_cons_of_mem _ hc))
      (visit_voteForward_obj io hs L st o (hos o List.mem_cons_self) hbase)
end

private theorem processOneCuts_not_restart (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o l
    (hl : Cut.ac l ∈ processOneCuts io hs st o) : l.call ≠ .restart := by
  classical
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => rw [processOneCuts_none io hs st o he] at hl; cases hl
  | some e =>
    cases e with
    | tick x due => rw [processOneCuts_tick io hs st o x due he] at hl; cases hl
    | restart => rw [processOneCuts_restart io hs st o he] at hl; cases hl
    | attestation a => rw [processOneCuts_attestation io hs st o a he] at hl
                       simp [Node.onAttestation] at hl
    | message m =>
      rw [processOneCuts_message io hs st o m he] at hl
      have h := List.mem_singleton.mp hl
      cases Cut.ac.inj h
      simp
    | block b =>
      rw [processOneCuts_block io hs st o b he] at hl
      unfold Node.onBlock at hl
      split at hl
      · cases hl
      · split at hl
        · simp at hl
        · simp only [List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hl
          cases Cut.ac.inj hl
          simp

mutual
/-- Receipt traversal contains no restart cuts; pool retention can therefore
be used on either side of any internal admission. -/
private theorem visitCuts_not_restart (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) l
    (hl : Cut.ac l ∈ visitCuts io hs st o) : l.call ≠ .restart := by
  classical
  cases o with
  | mk a m cs =>
    rw [visitCuts_mk] at hl
    dsimp only at hl
    split at hl
    · exact processOneCuts_not_restart io hs st _ l hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact processOneCuts_not_restart io hs st _ l hl
      · exact visitListCuts_not_restart io hs _ cs l hl

private theorem visitListCuts_not_restart (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding)) l
    (hl : Cut.ac l ∈ visitListCuts io hs st os) : l.call ≠ .restart := by
  cases os with
  | nil => rw [visitListCuts_nil] at hl; cases hl
  | cons o os =>
    rw [visitListCuts_cons] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact visitCuts_not_restart io hs st o l hl
    · exact visitListCuts_not_restart io hs _ os l hl
end

/-- Every prefix of native non-restart cuts retains the initial AC pool. -/
private theorem cutFold_pool_mono (self : Fin sp.n) (t : Time)
    (st : NodeState (goldilocksNode sp) R) (cs : List (Cut (goldilocksNode sp)))
    (hnr : ∀ l, Cut.ac l ∈ cs → l.call ≠ .restart) (s : Nat) :
    st.ac.pool s ⊆ (cs.foldl (Node.cutPost AsChainShape.encodeAC self t) st).ac.pool s := by
  induction cs generalizing st with
  | nil => exact fun _ h => h
  | cons c cs ih =>
    apply List.Subset.trans ?_ (ih _ (fun l hl => hnr l (List.mem_cons_of_mem _ hl)))
    cases c with
    | fg l => rw [Node.cutPost_fg_ac]
    | ac l =>
      rw [Node.cutPost_ac]
      exact AC.step_pool_subset _ _ _ _ l.call (hnr l List.mem_cons_self) s

/-- A fresh insertion at an internal receipt cut was absent before the whole
receipt and is retained after it. This connects cut admission to publication. -/
theorem visitCuts_pool_insertion (st : AsChainShape.State sp R binding) o hs
    (k : Nat) (m : AC.Vote sp.n)
    (hold : m ∉ (((visitCuts st.envelope.voteIO hs st o).take k).foldl
      (Node.cutPost AsChainShape.encodeAC st.envelope.self st.envelope.now) st.node).ac.pool m.slot)
    (hnew : m ∈ (((visitCuts st.envelope.voteIO hs st o).take (k + 1)).foldl
      (Node.cutPost AsChainShape.encodeAC st.envelope.self st.envelope.now)
        st.node).ac.pool m.slot) :
    m ∉ st.node.ac.pool m.slot ∧ m ∈ (AsChainShape.process st o hs).node.ac.pool m.slot := by
  let cs := visitCuts st.envelope.voteIO hs st o
  have hnr : ∀ l, Cut.ac l ∈ cs → l.call ≠ .restart :=
    fun l hl => visitCuts_not_restart _ hs st o l hl
  constructor
  · intro hm
    exact hold (cutFold_pool_mono st.envelope.self st.envelope.now st.node (cs.take k)
      (fun l hl => hnr l (List.mem_of_mem_take hl)) m.slot hm)
  · rw [← foldl_processCuts]
    change m ∈ (cs.foldl (Node.cutPost AsChainShape.encodeAC st.envelope.self
      st.envelope.now) st.node).ac.pool m.slot
    rw [← List.take_append_drop (k + 1) cs, List.foldl_append]
    exact cutFold_pool_mono _ _ _ (cs.drop (k + 1))
      (fun l hl => hnr l (List.mem_of_mem_drop hl)) m.slot hnew

private theorem emitted_append (io : VoteAuth sp.n binding)
    (cs ds : List (Cut (goldilocksNode sp))) :
    emitted io (cs ++ ds) = emitted io cs ++ emitted io ds := by
  simp only [emitted, List.flatMap_append]

private theorem processOne_outbox (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o :
    (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.outbox =
      st.envelope.outbox ++ emitted st.envelope.voteIO (processOneCuts io hs st o) := by
  classical
  have relay (st' : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      (relayIf st' c o).outbox = st'.outbox := by
    unfold relayIf
    split <;> rfl
  unfold NodeAsChainShape.processOne
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none =>
    rw [processOneCuts_none io hs st o he]
    simp only [emitted, List.flatMap_nil, List.append_nil]
  | some e =>
    cases e with
    | block b =>
      rw [processOneCuts_block io hs st o b he]
      dsimp only [AsChainShape.adapter]
      rw (config := { transparency := .default }) [relay]
      rfl
    | message m => rw [processOneCuts_message io hs st o m he]; rfl
    | attestation a =>
      rw [processOneCuts_attestation io hs st o a he]
      dsimp only [AsChainShape.adapter]
      rw (config := { transparency := .default }) [relay]
      rfl
    | tick x due =>
      rw [processOneCuts_tick io hs st o x due he]
      simp only [emitted, List.flatMap_nil, List.append_nil]
    | restart =>
      rw [processOneCuts_restart io hs st o he]
      simp only [emitted, List.flatMap_nil, List.append_nil]

mutual
/-- Recursive native receipt output is exactly its actual cut emissions,
appended to the pre-existing queue, including the refused-parent case. -/
theorem visit_outbox (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) :
    (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.outbox =
      st.envelope.outbox ++ emitted st.envelope.voteIO (visitCuts io hs st o) := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit, visitCuts_mk]
    dsimp only
    split
    · exact processOne_outbox io hs st _
    · rw [visitList_outbox, processOne_outbox, processOne_voteIO, emitted_append,
        List.append_assoc]

private theorem visitList_outbox (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding)) :
    (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope.outbox =
      st.envelope.outbox ++ emitted st.envelope.voteIO (visitListCuts io hs st os) := by
  cases os with
  | nil => simp only [NodeAsChainShape.visitList, visitListCuts_nil, emitted,
      List.flatMap_nil, List.append_nil]
  | cons o os =>
    rw [NodeAsChainShape.visitList, visitListCuts_cons, visitList_outbox,
      visit_outbox, visit_voteIO, emitted_append, List.append_assoc]
end

private theorem apply_ownVote (st : AsChainShape.State sp R binding) origin
    (r : NodeState (goldilocksNode sp) R × List (Cut (goldilocksNode sp)))
    (hv : ∀ l, Cut.ac l ∈ r.2 → ∀ e ∈ l.emits, e.msg.val = st.envelope.self)
    (hbase : ∀ m : AC.Vote sp.n, ∀ z, Body.vote (encodeVote m) z ∈ st.envelope.outbox →
      m.val = st.envelope.self ∧ ownToken st.envelope.voteIO m = some z) :
    ∀ m : AC.Vote sp.n, ∀ z,
      Body.vote (encodeVote m) z ∈ (AsChainShape.apply st origin r).envelope.outbox →
      m.val = st.envelope.self ∧ ownToken st.envelope.voteIO m = some z := by
  intro m z hm
  change Body.vote (encodeVote m) z ∈ st.envelope.outbox ++ emitted st.envelope.voteIO r.2 at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hbase m z hm
  · obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
    cases c with
    | fg _ => cases hm
    | ac l =>
      obtain ⟨e, he, hm⟩ := List.mem_filterMap.mp hm
      obtain ⟨z', hz, hm⟩ := Option.map_eq_some_iff.mp hm
      have hbody := Body.vote.inj hm
      have hmsg := congrArg (decodeVote sp.n) hbody.1
      simp only [Goldilocks.Simulation.decodeVote_encodeVote, Option.some.injEq] at hmsg
      cases hmsg
      cases hbody.2
      exact ⟨hv l hc e he, hz⟩

private theorem acCall_emits_val (self : Fin sp.n) (node : NodeState (goldilocksNode sp) R)
    t c l (hl : Cut.ac l ∈ [(Node.acCall self node t c).2]) :
    ∀ e ∈ l.emits, e.msg.val = self := by
  have hl := List.mem_singleton.mp hl
  cases Cut.ac.inj hl
  exact Goldilocks.Simulation.emits_val _ _ _ _ _

private theorem onBlock_emits_val (self : Fin sp.n) (node : NodeState (goldilocksNode sp) R)
    t b l (hl : Cut.ac l ∈ (Node.onBlock AsChainShape.encodeAC self node t b).2) :
    ∀ e ∈ l.emits, e.msg.val = self := by
  classical
  unfold Node.onBlock at hl
  split at hl
  · cases hl
  · split at hl
    · simp at hl
    · simp only [List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil,
        or_false] at hl
      exact acCall_emits_val self _ t (.block b) l (List.mem_singleton.mpr hl)

private theorem processOne_ownVote (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o
    (hbase : ∀ m : AC.Vote sp.n, ∀ z, Body.vote (encodeVote m) z ∈ st.envelope.outbox →
      m.val = st.envelope.self ∧ ownToken st.envelope.voteIO m = some z) :
    ∀ m : AC.Vote sp.n, ∀ z, Body.vote (encodeVote m) z ∈
      (NodeAsChainShape.processOne (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.outbox →
      m.val = st.envelope.self ∧ ownToken st.envelope.voteIO m = some z := by
  classical
  have relay (st' : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      (relayIf st' c o).outbox = st'.outbox := by
    unfold relayIf
    split <;> rfl
  unfold NodeAsChainShape.processOne
  split
  · dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [relay]
    exact apply_ownVote st none _ (onBlock_emits_val _ _ _ _) hbase
  · exact apply_ownVote st (some o) _ (acCall_emits_val _ _ _ _) hbase
  · dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [relay]
    exact apply_ownVote st none _ (by intros; simp [Node.onAttestation] at *) hbase
  · exact hbase

mutual
theorem visit_ownVote (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (hbase : ∀ m : AC.Vote sp.n, ∀ z, Body.vote (encodeVote m) z ∈ st.envelope.outbox →
      m.val = st.envelope.self ∧ ownToken st.envelope.voteIO m = some z) :
    ∀ m : AC.Vote sp.n, ∀ z, Body.vote (encodeVote m) z ∈
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.outbox →
      m.val = st.envelope.self ∧ ownToken st.envelope.voteIO m = some z := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_ownVote io hs st _ hbase
    · have hself := congrArg Prod.fst (processOne_identity io hs st (.mk a m cs))
      dsimp only at hself
      have hio := processOne_voteIO io hs st (.mk a m cs)
      simpa only [hself, hio] using visitList_ownVote io hs
        (NodeAsChainShape.processOne (wireCodec sp binding io)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st (.mk a m cs)) cs (by
        simpa only [hself, hio] using processOne_ownVote io hs st (.mk a m cs) hbase)

private theorem visitList_ownVote (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding))
    (hbase : ∀ m : AC.Vote sp.n, ∀ z, Body.vote (encodeVote m) z ∈ st.envelope.outbox →
      m.val = st.envelope.self ∧ ownToken st.envelope.voteIO m = some z) :
    ∀ m : AC.Vote sp.n, ∀ z, Body.vote (encodeVote m) z ∈
      (NodeAsChainShape.visitList (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope.outbox →
      m.val = st.envelope.self ∧ ownToken st.envelope.voteIO m = some z := by
  cases os with
  | nil => exact hbase
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    have hself := congrArg Prod.fst (visit_identity io hs st o)
    dsimp only at hself
    have hio := visit_voteIO io hs st o
    simpa only [hself, hio] using visitList_ownVote io hs
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o) os (by
      simpa only [hself, hio] using visit_ownVote io hs st o hbase)
end

/-- A whole native receipt preserves the seen-or-pending canonical vote
inventory, including when a refused block stops descent into its children. -/
private theorem process_voteForward_obj (st : AsChainShape.State sp R binding) o hs
    (seen : List (Wire sp.n binding))
    (hbase : ∀ q ∈ st.envelope.voteForwards, ∃ z, q.2.2 = voteObj q.2.1 z ∧
      (Body.vote (encodeVote q.2.1) z ∈ st.envelope.outbox ∨
        q.2.2 ∈ seen.flatMap Model.Obj.parts)) :
    ∀ q ∈ (AsChainShape.process st o hs).envelope.voteForwards,
      ∃ z, q.2.2 = voteObj q.2.1 z ∧
        (Body.vote (encodeVote q.2.1) z ∈ (AsChainShape.process st o hs).envelope.outbox ∨
          q.2.2 ∈ (seen ++ [o]).flatMap Model.Obj.parts) := by
  apply visit_voteForward_obj _ hs {w | w ∈ (seen ++ [o]).flatMap Model.Obj.parts} st o
  · intro w hw
    exact List.mem_flatMap.mpr ⟨o, List.mem_append_right _ (List.mem_singleton_self _), hw⟩
  · intro q hq
    obtain ⟨z, hz, hb | hh⟩ := hbase q hq
    · exact ⟨z, hz, Or.inl hb⟩
    · refine ⟨z, hz, Or.inr ?_⟩
      rw [List.flatMap_append]
      exact List.mem_append_left _ hh

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)

/-- Native engine release drains a forwarding suffix once its canonical carried
votes are held after the actual earlier candidates. Failed prefix candidates
are permitted; no stock protocol state is substituted for the native state. -/
theorem releaseAll_voteForward_suffix (hash : Blocks.Header Info → Nat)
    (x : Fin (Fintype.card V))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (pre : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Object)
    (vs : List (Time × AC.Vote (Fintype.card V) × Wire (Fintype.card V) S.vote))
    (hheld : ∀ tv ∈ vs, ∃ z, tv.2.2 = voteObj tv.2.1 z ∧ voteObj tv.2.1 z ∈ Model.closure
      (Model.releaseAll (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
          E)
        hash x nd pre).1.seen) :
    let cs : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Object :=
      vs.map fun tv =>
        .mk (.signed x .poll) (.data (.voteForward tv.1 (encodeVote tv.2.1))) [tv.2.2]
    (Model.releaseAll (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
      hash x nd (pre ++ cs)).2 =
      (Model.releaseAll (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
          E)
        hash x nd pre).2 ++ cs := by
  dsimp only
  rw
      [Model.releaseAll_append
      (P := protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    hash x nd pre]
  dsimp only
  congr 1
  apply (Goldilocks.Simulation.releaseAll_of_prefix_guards
    (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) hash x _ _ ?_).1
  intro i o hi
  obtain ⟨tv, htv, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hi)
  obtain ⟨z, hz, hh⟩ := hheld tv htv
  rw [hz]
  constructor
  · simp only [Model.releasable, Model.Obj.carried, List.all_eq_true, decide_eq_true_eq]
    intro o ho
    obtain rfl := List.mem_singleton.mp ho
    exact Model.closure_mono (fun _ h => List.mem_append_left _ h) hh
  · exact Goldilocks.Simulation.dependencies_voteForward _ x tv.1 tv.2.1 z

variable (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem recordOwn_data_voteForwards
    (st : AsChainShape.State sp R binding) a b cs hs :
    (AsChainShape.recordOwn st (.mk a (.data b) cs) hs).envelope.voteForwards =
      st.envelope.voteForwards := by
  unfold AsChainShape.recordOwn
  split
  · rfl
  · rename_i h
    cases congrArg Model.Obj.msg h
  · rfl

/-- A selected poll empties the forwarding queue, independently of release
success. Its data candidates cannot add a fresh own-block admission. -/
private theorem dutyStep_poll_voteForwards (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        t
    (hsel : rho.ownKey v ∈ rho.sel .poll) :
    ((rho.dutyStep v nd (.poll t)).1.st.1 hn).envelope.voteForwards = [] := by
  have hr : ∀
      (n : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
          cs,
      (∀ o ∈ cs, ∃ a b children, o = Model.Obj.mk a (.data b) children) →
      ((Model.releaseAll _ rho.hash (rho.ownKey v) n cs).1.st.1 hn).envelope.voteForwards =
        (n.st.1 hn).envelope.voteForwards := by
    intro n cs hc
    induction cs generalizing n with
    | nil => rfl
    | cons c cs ih =>
      rw [Model.releaseAll]
      have tail := fun o ho => hc o (List.mem_cons_of_mem _ ho)
      split
      · rw [ih _ tail]
        obtain ⟨a, b, children, rfl⟩ := hc c List.mem_cons_self
        exact recordOwn_data_voteForwards _ _ _ _ _
      · exact ih _ tail
  rw (config := { transparency := .default }) [rho.dutyStep_eq]
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.poll t)) from
        hsel)]
  rw [hr]
  · dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    rfl
  · intro o ho
    obtain ⟨m, cs, hm, _, _, rfl⟩ := rho.mem_signedCandidate.mp ho
    obtain ⟨⟨b, children⟩, _, he⟩ := List.mem_map.mp hm
    injection he with hm hcs
    subst m cs
    exact ⟨_, b, children, rfl⟩

private theorem gossip_voteForwards (k : Fin (Fintype.card V))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        t :
    ((Model.releaseAll _ rho.hash k nd (Model.gossipCandidates _ nd.st t)).1.st.1 hn
      ).envelope.voteForwards = (nd.st.1 hn).envelope.voteForwards := by
  apply Model.releaseAll_invariant
    (fun st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State =>
      (st.1 hn).envelope.voteForwards = (nd.st.1 hn).envelope.voteForwards) rho.hash k
  · intro st o hs ho h
    obtain ⟨mc, _, rfl⟩ := Model.mem_gossipCandidates.mp
      (Model.releaseAll_subset _ _ _ _ o ho)
    have he : (AsChainShape.recordOwn (st.1 hn) (.mk .none mc.1 mc.2) hs
        ).envelope.voteForwards = (st.1 hn).envelope.voteForwards := by
      cases mc with
      | mk m cs =>
        cases m with
        | data b => exact recordOwn_data_voteForwards _ _ _ _ _
        | item h => rfl
    exact he.trans h
  · rfl

/-- Every queued vote envelope survives the native poll's candidate-role filter.
Only the poll role signs the envelope; the carried vote keeps its own role. -/
theorem poll_voteForward_candidate (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        (t : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll) (u : Time)
    (m : AC.Vote (Fintype.card V)) (o : Wire (Fintype.card V) S.vote)
    (hq : (u, m, o) ∈ (nd.st.1 hn).envelope.voteForwards) :
    Model.Obj.mk (.signed (rho.ownKey v) .poll) (.data (.voteForward u (encodeVote m))) [o] ∈
      rho.signedCandidate v (.poll t)
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            (.poll t)).2 := by
  have hr : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E).candidateRole
      (.poll t) (.data (.voteForward u (encodeVote m))) = .poll := by
    change (S.vote.candidateRole (Fintype.card V) (.poll t)
      (.data (.voteForward u (encodeVote m)))).getD .poll = _
    rw [Goldilocks.Simulation.candidateRole_of_not_vote S.vote _ _ _
      (fun _ _ h => by cases h)]
    rfl
  apply rho.mem_signedCandidate.mpr
  refine ⟨.data (.voteForward u (encodeVote m)), [o], ?_, hsel, ?_, ?_⟩
  · dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    apply List.mem_map.mpr
    refine ⟨(.voteForward u (encodeVote m), [o]), ?_, rfl⟩
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨(u, m, o), hq, rfl⟩
  · rw [hr]; exact hsel
  · rw [hr]
    rfl

/-- A forwarding candidate whose canonical child is already held survives
any earlier poll candidates, whether those candidates pass or fail. -/
private theorem releaseAll_voteForward_held
    (hash : Blocks.Header Info → Nat) (x : Fin (Fintype.card V))
    (u : Time) (m : AC.Vote (Fintype.card V)) (z : Nat) :
    ∀ (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) cs,
      Model.Obj.mk (.signed x .poll) (.data (.voteForward u (encodeVote m))) [voteObj m z] ∈ cs →
      voteObj m z ∈ Model.closure nd.seen →
      Model.Obj.mk (.signed x .poll) (.data (.voteForward u (encodeVote m))) [voteObj m z] ∈
        (Model.releaseAll _ hash x nd cs).2
  | _, [], hc, _ => absurd hc List.not_mem_nil
  | nd, c :: cs, hc, hh => by
    classical
    rw (config := { transparency := .default }) [Model.releaseAll.eq_def]
    dsimp only
    split
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        apply releaseAll_voteForward_held hash x u m z _ cs hc
        exact Model.closure_mono (fun _ h => List.mem_append_left _ h) hh
    · rename_i hf
      rcases List.mem_cons.mp hc with rfl | hc
      · apply False.elim (hf ?_)
        apply Bool.and_eq_true_iff.mpr
        refine ⟨?_, Goldilocks.Simulation.dependencies_voteForward _ x u m z⟩
        simp only [Model.releasable, Model.Obj.carried]
        dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
          Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps, skeleton]
        simp only [List.all_cons, List.all_nil, Bool.and_true]
        convert decide_eq_true hh using 1
        exact congrArg (fun d : Decidable (voteObj m z ∈ Model.closure nd.seen) =>
          @decide _ d) (Subsingleton.elim _ _)
      · exact releaseAll_voteForward_held hash x u m z nd cs hc hh

/-- A native poll actually releases every queued forwarding envelope whose
canonical carried vote is already held, not just a candidate for publication. -/
theorem poll_voteForward_released (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        (t : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll) (u : Time)
    (m : AC.Vote (Fintype.card V)) (z : Nat)
    (hq : (u, m, voteObj m z) ∈ (nd.st.1 hn).envelope.voteForwards)
    (hh : voteObj m z ∈ Model.closure nd.seen) :
    Model.Obj.mk (.signed (rho.ownKey v) .poll) (.data (.voteForward u (encodeVote m)))
      [voteObj m z] ∈ (rho.dutyStep v nd (.poll t)).2 := by
  have hc := poll_voteForward_candidate S epochOf rho hn v nd t hsel u m (voteObj m z) hq
  unfold Model.Run.dutyStep
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.poll t)) from
        hsel)]
  exact releaseAll_voteForward_held S epochOf rho.hash (rho.ownKey v) u m z _ _ hc hh

/-- An ordinary own vote supplies a later forwarding envelope's dependency in
the same release fold. The vote need not have been held before the poll, and
unrelated earlier candidates may fail their release guards. -/
theorem releaseAll_voteForward_after_vote
    (hash : Blocks.Header Info → Nat) (x : Fin (Fintype.card V))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (pre post : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Object)
    (u : Time) (m : AC.Vote (Fintype.card V)) (z : Nat)
    (hc : Model.Obj.mk (.signed x .poll) (.data (.voteForward u (encodeVote m)))
      [voteObj m z] ∈ post) :
    Model.Obj.mk (.signed x .poll) (.data (.voteForward u (encodeVote m)))
      [voteObj m z] ∈
      (Model.releaseAll _ hash x nd (List.append pre
        (List.cons
            (α := (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
                E).Object)
          (voteObj m z) post))).2 := by
  rw (config := { transparency := .default }) [Model.releaseAll_append]
  apply List.mem_append_right
  rw (config := { transparency := .default }) [Model.releaseAll.eq_def]
  dsimp only
  have hg :
      (Model.releasable (P := protoOf
          (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
      (Model.releaseAll _ hash x nd pre).1.seen (voteObj m z) &&
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
          E).dependencies.ready
        (Model.closure (Model.releaseAll _ hash x nd pre).1.seen) (voteObj m z)) = true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨rfl, ?_⟩
    change (dependencies (Fintype.card V)).ready _
      (.mk (.signed m.val (S.vote.voteRole m.slot)) (.data (.vote (encodeVote m) z)) []) = true
    generalize S.vote.voteRole m.slot = role
    cases role <;> rfl
  rw (config := { transparency := .default }) [ite_eq_left hg]
  apply List.mem_cons_of_mem
  apply releaseAll_voteForward_held S epochOf hash x u m z _ _ hc
  apply Model.mem_closure_of_mem
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- The native poll signs the pending own vote before its forwarding queues.
The role-selection premise is the binding's effective vote role, not the poll
role used to sign the later envelope. -/
theorem poll_own_vote_head (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        (t : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (m : AC.Vote (Fintype.card V)) (z : Nat) (hm : m.val = rho.ownKey v)
    (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole m.slot))
    (hout : (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox.head? =
      some (.vote (encodeVote m) z)) :
    ∃ tail, rho.signedCandidate v (.poll t)
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
          (.poll t)).2 =
        voteObj m z :: tail := by
  unfold Model.Run.signedCandidate
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.poll t)) from
        hsel)]
  dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
    Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
  rw [dite_eq_left hn]
  change ∃ tail, (List.map (fun p => (Model.Msg.data p.1, p.2))
    (AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) (t : Time)).2).filterMap _ =
      voteObj m z :: tail
  have hb : ∃ rest, (AsChainShape.pollBatch (S.release (pubOf E))
      (nd.st.1 hn) (t : Time)).2 = (.vote (encodeVote m) z, []) :: rest := by
    rw [pollPrepared_eq, pollAdmitted_eq] at hout
    dsimp only [AsChainShape.pollBatch]
    rw [hout]
    exact ⟨_, rfl⟩
  obtain ⟨rest, hb⟩ := hb
  rw [hb]
  simp only [List.map_cons]
  rw (config := { transparency := .default }) [List.filterMap_cons]
  dsimp only
  rw (config := { transparency := .default })
    [S.vote.candidateRole_poll_vote t m z, ite_eq_left hmem]
  exact ⟨_, by rw [← hm]; rfl⟩

/-- A canonical own vote at the selected poll's head passes both release
guards, independently of any later forwarding candidates. -/
theorem poll_own_vote_released (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        (t : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (m : AC.Vote (Fintype.card V)) (z : Nat) (hm : m.val = rho.ownKey v)
    (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole m.slot))
    (hout : (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox.head? =
      some (.vote (encodeVote m) z)) :
    voteObj m z ∈ (rho.dutyStep v nd (.poll t)).2 := by
  obtain ⟨tail, ht⟩ := poll_own_vote_head S epochOf rho hn v nd t hsel m z hm hmem hout
  unfold Model.Run.dutyStep
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.poll t)) from
        hsel)]
  dsimp only
  rw [ht]
  rw (config := { transparency := .default }) [Model.releaseAll.eq_def]
  dsimp only
  have hg :
      (Model.releasable (P := protoOf
          (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
      nd.seen (voteObj m z) &&
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
          E).dependencies.ready
        (Model.closure nd.seen) (voteObj m z)) = true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨rfl, ?_⟩
    change (dependencies (Fintype.card V)).ready _
      (.mk (.signed m.val (S.vote.voteRole m.slot)) (.data (.vote (encodeVote m) z)) []) = true
    generalize S.vote.voteRole m.slot = role
    cases role <;> rfl
  rw (config := { transparency := .default }) [ite_eq_left hg]
  exact List.mem_cons_self

/-- A queued native envelope is released in the same poll as its own carried
vote, without requiring the vote in the input holdings. -/
theorem poll_voteForward_released_own_vote (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        (t : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll) (u : Time)
    (m : AC.Vote (Fintype.card V)) (z : Nat) (hm : m.val = rho.ownKey v)
    (hmem : rho.ownKey v ∈ rho.sel (S.vote.voteRole m.slot))
    (hout : (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox.head? =
      some (.vote (encodeVote m) z))
    (hq : (u, m, voteObj m z) ∈ (nd.st.1 hn).envelope.voteForwards) :
    Model.Obj.mk (.signed (rho.ownKey v) .poll) (.data (.voteForward u (encodeVote m)))
      [voteObj m z] ∈ (rho.dutyStep v nd (.poll t)).2 := by
  obtain ⟨tail, ht⟩ := poll_own_vote_head S epochOf rho hn v nd t hsel m z hm hmem hout
  have hc := poll_voteForward_candidate S epochOf rho hn v nd t hsel u m (voteObj m z) hq
  rw [ht] at hc
  have hc' : Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward u (encodeVote m))) [voteObj m z] ∈ tail := by
    rcases List.mem_cons.mp hc with he | he
    · have he' := congrArg Model.Obj.msg he
      cases he'
    · exact he
  unfold Model.Run.dutyStep
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.poll t)) from
        hsel)]
  dsimp only
  rw [ht]
  exact releaseAll_voteForward_after_vote S epochOf rho.hash (rho.ownKey v) _ [] tail u m z hc'

variable [DecidableEq V]

/-- Native engine boundaries contain no pending vote-forward entries.
This is a queue fact only: successful publication is proved separately. -/
theorem stateAt_voteForwards_empty (hv : rho.ExecutionValid) (v : V) (i : Nat) :
    (stateAt S epochOf rho hn v i).envelope.voteForwards = [] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases he : rho.events[i]? with
    | none =>
      simpa only [stateAt, Model.Run.stateBefore, List.take_add_one, he,
        Option.toList_none, List.append_nil] using ih
    | some ev =>
      rw [show stateAt S epochOf rho hn v (i + 1) = (rho.step (rho.stateBefore i) ev v).st.1 hn
        from congrArg (fun w => (w v).st.1 hn) (rho.stateBefore_succ he)]
      have ht := (hv.in_horizon _ (List.mem_of_getElem? he)).1
      have hp : rho.ownKey v ∈ rho.sel .poll := by
        have h := hv.selValid .poll
        change rho.sel .poll = Finset.univ at h
        rw [h]
        exact Finset.mem_univ _
      cases ev with
      | tick u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          rw [rho.tick_of_awake _ _ _ (hv.tick_awake v t (List.mem_of_getElem? he)),
            gossip_voteForwards]
          have hd : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
              E).duties t
              =
              ([.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
                (skeleton (pubOf E) S.vote).proposeAt t ++ [.poll t.toNat]) ++
                [.poll t.toNat] := by
            exact Goldilocks.Simulation.duties_eq S t ht
          rw [hd]
          rw (config := { transparency := .default }) [rho.runDuties_append_fst]
          exact dutyStep_poll_voteForwards S epochOf rho hn v _ _ hp
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
      | deliver u o t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          unfold Model.Run.deliver
          rw [gossip_voteForwards]
          have hd :
              (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
                  E).deliverDuties
              t =
              [.poll t.toNat] := Goldilocks.Simulation.deliverDuties_eq S t ht
          rw [hd]
          exact dutyStep_poll_voteForwards S epochOf rho hn v _ _ hp
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
      | restart u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          change (stateAt S epochOf rho hn v i).envelope.voteForwards ++
            ([] : List (Time × AC.Vote (Fintype.card V) × Wire (Fintype.card V) S.vote)) = []
          exact List.append_nil _ ▸ ih
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih

/-- Every native receipt queues a canonical carried vote that is already
held or is the sole pending own vote, hence the next poll's head. -/
theorem delivery_voteForward_canonical_held (hv : rho.ExecutionValid) (v : V) (i : Nat)
    (o : Wire (Fintype.card V) S.vote) :
    ∀ q ∈ (AsChainShape.process (stateAt S epochOf rho hn v i) o
      (Model.digests rho.hash o)).envelope.voteForwards,
      ∃ z, q.2.2 = voteObj q.2.1 z ∧
        (voteObj q.2.1 z ∈ Model.closure (P := protoOf
          (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
          (List.append (α := Wire (Fintype.card V) S.vote) (rho.stateBefore i v).seen [o]) ∨
          (pollPrepared (S.release (pubOf E)) (AsChainShape.process
            (stateAt S epochOf rho hn v i) o (Model.digests rho.hash o))).envelope.outbox.head? =
              some (.vote (encodeVote q.2.1) z)) := by
  intro q hq
  have hnil := engine_outbox_empty S epochOf rho hn hv v i
  have hpre : Goldilocks.Simulation.OneVote (stateAt S epochOf rho hn v i).envelope.now
      (stateAt S epochOf rho hn v i).envelope := by
    rw [Goldilocks.Simulation.oneVote_iff]
    exact ⟨by simp only [hnil, List.not_mem_nil, false_implies, implies_true], Or.inl hnil⟩
  have hproc := process_oneVote (stateAt S epochOf rho hn v i) o (Model.digests rho.hash o)
    (engine_now_nonneg S epochOf rho hn hv v i) hpre
  have hlen := (Goldilocks.Simulation.atMostOneVote_iff _).mp hproc.atMost |>.2
  obtain ⟨z, hz, hb | hh⟩ := process_voteForward_obj (stateAt S epochOf rho hn v i) o
    (Model.digests rho.hash o) (rho.stateBefore i v).seen
    (fun q h => by rw [stateAt_voteForwards_empty S epochOf rho hn hv v i] at h; cases h) q hq
  · refine ⟨z, hz, Or.inr ?_⟩
    rw (config := { transparency := .default }) [pollPrepared_outbox_of_not_due _ _
      ((process_due _ o _).trans (engine_outbox_due S epochOf rho hn hv v i).2)]
    generalize (AsChainShape.process (stateAt S epochOf rho hn v i) o
      (Model.digests rho.hash o)).envelope.outbox = bs at hb hlen ⊢
    cases bs with
    | nil => cases hb
    | cons b bs =>
      cases bs with
      | nil => exact congrArg some (List.mem_singleton.mp hb).symm
      | cons c cs => simp at hlen
  · refine ⟨z, hz, Or.inl ?_⟩
    rw [← hz]
    exact hh

/-- A scheduled native poll publishes its queued vote carrier in the actual
tick, whether its dependency was already held or is the poll's own head vote. -/
theorem tick_voteForward_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t u : Time}
    (he : rho.events[i]? = some (.tick v t)) (n : Nat)
    (pre post : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Duty)
    (hschedule : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).duties t =
      pre ++ .poll n :: post)
    (m : AC.Vote (Fintype.card V)) (z : Nat)
    (hq : let nd := (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1
      (u, m, voteObj m z) ∈ (nd.st.1 hn).envelope.voteForwards)
    (hdep : let nd := (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1
      voteObj m z ∈ Model.closure nd.seen ∨
        (m.val = rho.ownKey v ∧ rho.ownKey v ∈ rho.sel (S.vote.voteRole m.slot) ∧
          (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox.head? =
            some (.vote (encodeVote m) z))) :
    Model.Obj.mk (.signed (rho.ownKey v) .poll) (.data (.voteForward u (encodeVote m)))
      [voteObj m z] ∈ rho.releasesAt i := by
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  have hsel : rho.ownKey v ∈ rho.sel .poll := by
    have h := hv.selValid .poll
    change rho.sel .poll = Finset.univ at h
    rw [h]
    exact Finset.mem_univ _
  have hrel : Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward u (encodeVote m))) [voteObj m z] ∈
      (rho.dutyStep v (rho.runDuties v clk pre).1 (.poll n)).2 := by
    rcases hdep with hh | ⟨hm, hmem, hout⟩
    · exact poll_voteForward_released S epochOf rho hn v _ n hsel u m z hq hh
    · exact poll_voteForward_released_own_vote S epochOf rho hn v _ n hsel u m z hm hmem
        hout hq
  simp only [Model.Run.releasesAt, he]
  rw (config := { transparency := .default })
    [rho.tick_of_awake _ v t (hv.tick_awake v t (List.mem_of_getElem? he))]
  change _ ∈ (rho.runDuties v clk _).2 ++ _
  apply List.mem_append_left
  rw [hschedule, rho.runDuties_append]
  apply List.mem_append_right
  rw (config := { transparency := .default }) [rho.runDuties_cons]
  exact List.mem_append_left _ hrel

/-- Receipt's trailing poll releases a queued vote carrier in that receipt
event. A vote signed by the same poll may supply the dependency. -/
theorem delivery_voteForward_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t u : Time} {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o t))
    (m : AC.Vote (Fintype.card V)) (z : Nat)
    (hq : let nd : Model.Node
                (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) :=
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process
          (rho.stateBefore i v).st o (Model.digests rho.hash o),
          List.append (α := Wire (Fintype.card V) S.vote) (rho.stateBefore i v).seen [o]⟩
      (u, m, voteObj m z) ∈ (nd.st.1 hn).envelope.voteForwards)
    (hdep : let nd : Model.Node
                  (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) :=
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process
          (rho.stateBefore i v).st o (Model.digests rho.hash o),
          List.append (α := Wire (Fintype.card V) S.vote) (rho.stateBefore i v).seen [o]⟩
      voteObj m z ∈ Model.closure nd.seen ∨
        (m.val = rho.ownKey v ∧ rho.ownKey v ∈ rho.sel (S.vote.voteRole m.slot) ∧
          (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox.head? =
            some (.vote (encodeVote m) z))) :
    Model.Obj.mk (.signed (rho.ownKey v) .poll) (.data (.voteForward u (encodeVote m)))
      [voteObj m z] ∈ rho.releasesAt i := by
  let nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process
      (rho.stateBefore i v).st o (Model.digests rho.hash o),
      List.append (α := Wire (Fintype.card V) S.vote) (rho.stateBefore i v).seen [o]⟩
  have hsel : rho.ownKey v ∈ rho.sel .poll := by
    have h := hv.selValid .poll
    change rho.sel .poll = Finset.univ at h
    rw [h]
    exact Finset.mem_univ _
  have hrel : Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward u (encodeVote m))) [voteObj m z] ∈
      (rho.dutyStep v nd (.poll t.toNat)).2 := by
    rcases hdep with hh | ⟨hm, hmem, hout⟩
    · exact poll_voteForward_released S epochOf rho hn v _ _ hsel u m z hq hh
    · exact poll_voteForward_released_own_vote S epochOf rho hn v _ _ hsel u m z hm hmem
        hout hq
  simp only [Model.Run.releasesAt, he]
  unfold Model.Run.deliver
  rw (config := { transparency := .default })
    [show (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).deliverDuties t =
      [.poll t.toNat] from Goldilocks.Simulation.deliverDuties_eq S t
        (hv.in_horizon _ (List.mem_of_getElem? he)).1]
  apply List.mem_append_left
  rw (config := { transparency := .default })
    [rho.runDuties_cons, rho.runDuties_nil, List.append_nil]
  exact hrel

end Consensus.Goldilocks.Dynasty.Simulation
end
