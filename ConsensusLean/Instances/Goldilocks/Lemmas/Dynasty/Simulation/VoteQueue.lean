module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ProposalQueue
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Outbox
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Envelope
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Lemmas.Model.DutyFold

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- A received AC call cannot queue a second vote after this slot's vote. -/
theorem apply_oneVote (st : AsChainShape.State sp R binding) origin
    (node : NodeState (goldilocksNode sp) R) (c : (goldilocksNode sp).Call)
    (ht : 0 ≤ st.envelope.now) (hc : c ≠ .restart)
    (ha : node.ac = st.node.ac)
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    Goldilocks.Simulation.OneVote st.envelope.now
      (AsChainShape.apply st origin
        ((Node.acCall st.envelope.self node st.envelope.now c).1,
          [(Node.acCall st.envelope.self node st.envelope.now c).2])).envelope := by
  classical
  have hv := Goldilocks.Simulation.step_voteStep st.envelope.self node.ac
    node.fg.toStore.toFrame st.envelope.now ht c
  rcases hv with ⟨he, _⟩ | hv
  · exact False.elim (hc he)
  rw [ha] at hv
  rw [Goldilocks.Simulation.voteStep_iff] at hv
  obtain ⟨_, hslot, hlen, hemit⟩ := hv
  rw [Goldilocks.Simulation.oneVote_iff] at h ⊢
  dsimp only [AsChainShape.apply, Goldilocks.AsChainShape.apply, Node.acCall, emitted,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [ha]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change (∀ b ∈ st.envelope.outbox ++
      (((goldilocksNode sp).step st.envelope.self st.node.ac node.fg.toStore.toFrame
        st.envelope.now c).2.filterMap fun e =>
          (ownToken st.envelope.voteIO e.msg).map fun z => Body.vote (encodeVote e.msg) z),
      ∃ w z, b = .vote w z) ∧ _
  constructor
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact h.1 b hb
    · obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hb
      obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.mp he
      exact ⟨_, _, rfl⟩
  · rcases h.2 with he | ⟨b, he, hs⟩
    · rw [he, List.nil_append]
      cases hes : ((goldilocksNode sp).step st.envelope.self st.node.ac
          node.fg.toStore.toFrame st.envelope.now c).2 with
      | nil => exact Or.inl rfl
      | cons e es =>
        rw [hes] at hlen
        cases es with
        | cons => simp at hlen
        | nil =>
          cases hz : ownToken st.envelope.voteIO e.msg with
          | none => exact Or.inl (by simp [hz])
          | some z =>
            refine Or.inr ⟨.vote (encodeVote e.msg) z, by simp [hz], ?_⟩
            exact (hemit e (by rw [hes]; exact List.mem_cons_self)).2.2
    · have hnil : ((goldilocksNode sp).step st.envelope.self st.node.ac
          node.fg.toStore.toFrame st.envelope.now c).2 = [] := by
        by_contra hn
        obtain ⟨e, hm⟩ := List.exists_mem_of_ne_nil _ hn
        exact (hemit e hm).2.1 hs
      refine Or.inr ⟨b, ?_, ?_⟩
      · simp only [hnil, List.filterMap_nil, List.append_nil, he]
      · rcases hslot with hslot | hslot
        · exact hslot.trans hs
        · exact hslot

/-- A block receipt may use a different dynasty frame, but its shared AC call
still has the same one-vote contract. -/
theorem onBlock_oneVote (st : AsChainShape.State sp R binding) b
    (ht : 0 ≤ st.envelope.now)
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    Goldilocks.Simulation.OneVote st.envelope.now
      (AsChainShape.apply st none
        (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node st.envelope.now b)
        ).envelope := by
  classical
  unfold Node.onBlock
  split
  · rw [Goldilocks.Simulation.oneVote_iff] at h ⊢
    simpa only [AsChainShape.apply, Goldilocks.AsChainShape.apply, emitted,
      List.flatMap_nil, List.append_nil, AsChainShape.State.node] using h
  · split
    · rw [Goldilocks.Simulation.oneVote_iff] at h ⊢
      simpa only [AsChainShape.apply, Goldilocks.AsChainShape.apply, emitted,
        List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
        AsChainShape.State.node] using h
    · rename_i fg he
      have hi := apply_oneVote st none {st.node with fg} (.block b) ht (by simp) rfl h
      simpa only [Goldilocks.Simulation.oneVote_iff, AsChainShape.apply,
        Goldilocks.AsChainShape.apply, emitted, List.flatMap_cons, List.flatMap_nil,
        List.nil_append] using hi

private theorem oneVote_relay (st : Goldilocks.AsChainShape.State sp binding)
    (t : Time) (c : Prop) [Decidable c] o
    (h : Goldilocks.Simulation.OneVote t st) :
    Goldilocks.Simulation.OneVote t (relayIf st c o) := by
  rw [Goldilocks.Simulation.oneVote_iff] at h ⊢
  unfold relayIf
  split <;> exact h

/-- Canonical receipt dispatch preserves the shared one-vote queue property. -/
theorem processOne_oneVote (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o (ht : 0 ≤ st.envelope.now)
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    Goldilocks.Simulation.OneVote st.envelope.now
      (NodeAsChainShape.processOne (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · apply oneVote_relay
    exact onBlock_oneVote st _ ht h
  · exact apply_oneVote st (some o) st.node _ ht (by simp) rfl h
  · dsimp only [AsChainShape.adapter]
    apply oneVote_relay
    rw [Goldilocks.Simulation.oneVote_iff] at h ⊢
    simpa only [AsChainShape.apply, Goldilocks.AsChainShape.apply, Node.onAttestation,
      emitted, List.flatMap_cons, List.flatMap_nil, List.nil_append,
      List.append_nil, AsChainShape.State.node] using h
  · exact h

mutual
theorem visit_oneVote (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (ht : 0 ≤ st.envelope.now)
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    Goldilocks.Simulation.OneVote st.envelope.now
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_oneVote io hs st _ ht h
    · have he := congrArg Prod.snd (processOne_identity io hs st (.mk a m cs))
      dsimp only at he
      have hi := visitList_oneVote io hs _ cs (by rwa [he])
        (by rw [he]; exact processOne_oneVote io hs st _ ht h)
      simpa only [he] using hi

theorem visitList_oneVote (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding))
    (ht : 0 ≤ st.envelope.now)
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    Goldilocks.Simulation.OneVote st.envelope.now
      (NodeAsChainShape.visitList (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    have he := congrArg Prod.snd (visit_identity io hs st o)
    dsimp only at he
    have hi := visitList_oneVote io hs _ os (by rwa [he])
      (by rw [he]; exact visit_oneVote io hs st o ht h)
    simpa only [he] using hi
end

/-- Full recursive delivery queues at most one vote, regardless of dynasty
acceptance decisions or the number of carried objects. -/
theorem process_oneVote (st : AsChainShape.State sp R binding) o hs
    (ht : 0 ≤ st.envelope.now)
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    Goldilocks.Simulation.OneVote st.envelope.now (AsChainShape.process st o hs).envelope :=
  visit_oneVote st.envelope.voteIO hs st o ht h

/-- The native public tick shares the AC one-vote contract. -/
theorem nodeTick_oneVote (st : AsChainShape.State sp R binding) sign release
    (ht : 0 ≤ st.envelope.now)
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    Goldilocks.Simulation.OneVote st.envelope.now
      (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).envelope := by
  classical
  unfold NodeAsChainShape.nodeTick
  split
  · have hi := apply_oneVote st none st.node .tick ht (by simp) rfl h
    rw [Goldilocks.Simulation.oneVote_iff] at hi ⊢
    exact hi
  · exact h

/-- Own-block recording cannot queue a second vote in the current slot. -/
theorem recordBlock_oneVote (st : AsChainShape.State sp R binding) k b hs
    (ht : 0 ≤ st.envelope.now)
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    Goldilocks.Simulation.OneVote st.envelope.now
      (NodeAsChainShape.recordBlock (wireCodec sp binding st.envelope.voteIO)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) st k b hs).envelope := by
  unfold NodeAsChainShape.recordBlock
  split
  · exact onBlock_oneVote st _ ht h
  · exact h

theorem recordOwn_oneVote (st : AsChainShape.State sp R binding) o hs
    (ht : 0 ≤ st.envelope.now)
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    Goldilocks.Simulation.OneVote st.envelope.now
      (AsChainShape.recordOwn st o hs).envelope := by
  unfold AsChainShape.recordOwn
  split
  · rw [Goldilocks.Simulation.oneVote_iff] at h ⊢
    exact h
  · exact recordBlock_oneVote st _ _ _ ht h
  · exact h

/-- After the FG duty has run, a poll drains a queue satisfying the shared
one-vote contract even when it also admits held attestations. -/
theorem pollBatch_empty_of_oneVote (st : AsChainShape.State sp R binding) release t
    (hd : st.envelope.fgDue = false)
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    (AsChainShape.pollBatch release st t).1.envelope.outbox = [] := by
  rw [pollBatch_outbox, pollPrepared_outbox_of_not_due _ _ hd]
  rw [Goldilocks.Simulation.oneVote_iff] at h
  rcases h.2 with he | ⟨b, he, _⟩ <;> simp only [he, List.drop_succ_cons,
    List.drop_nil]

/-- Proposal polling changes the AC proposal record but not its vote history or queue. -/
theorem propose_oneVote (st : AsChainShape.State sp R binding) sign release s
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    Goldilocks.Simulation.OneVote st.envelope.now
      (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
        (AsChainShape.adapter sign release) st s).1.envelope := by
  rw [Goldilocks.Simulation.oneVote_iff] at h ⊢
  unfold NodeAsChainShape.propose
  dsimp only
  split <;>
    simpa only [AsChainShape.adapter, AsChainShape.State.setNode,
      AsChainShape.State.node, ACInterface.proposal, AC.acProposal_state] using h

/-- Recording a data publication cannot execute an own-block call. -/
theorem recordOwn_data_outbox (st : AsChainShape.State sp R binding) a b cs hs :
    (AsChainShape.recordOwn st (Model.Obj.mk a (.data b) cs) hs).envelope.outbox =
      st.envelope.outbox := by
  unfold AsChainShape.recordOwn
  split
  · rfl
  · rename_i he
    cases congrArg Model.Obj.msg he
  · rfl

/-- Own admission never rearms the FG update duty. -/
theorem recordOwn_due (st : AsChainShape.State sp R binding) o hs :
    (AsChainShape.recordOwn st o hs).envelope.fgDue = st.envelope.fgDue := by
  unfold AsChainShape.recordOwn
  split
  · rfl
  · unfold NodeAsChainShape.recordBlock
    split <;> rfl
  · rfl

private theorem relay_due (st : Goldilocks.AsChainShape.State sp binding)
    (c : Prop) [Decidable c] o : (relayIf st c o).fgDue = st.fgDue := by
  unfold relayIf
  split <;> rfl

private theorem processOne_due (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o :
    (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.fgDue =
      st.envelope.fgDue := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · exact (relay_due _ _ _).trans rfl
  · rfl
  · exact (relay_due _ _ _).trans rfl
  · rfl

mutual
private theorem visit_due (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) :
    (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.fgDue =
      st.envelope.fgDue := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_due io hs st _
    · exact (visitList_due io hs _ cs).trans (processOne_due io hs st _)

private theorem visitList_due (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding)) :
    (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope.fgDue =
      st.envelope.fgDue := by
  cases os with
  | nil => rfl
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact (visitList_due io hs _ os).trans (visit_due io hs st o)
end

/-- Receipt processing cannot rearm the FG update duty. -/
theorem process_due (st : AsChainShape.State sp R binding) o hs :
    (AsChainShape.process st o hs).envelope.fgDue = st.envelope.fgDue :=
  visit_due _ hs st o

/-- The native two-poll prefix leaves a clean one-vote starting state for
the public AC tick; the initial queue need not contain votes. -/
theorem proposal_prefix_oneVote (st : AsChainShape.State sp R binding) sign release t t'
    (ht : 0 ≤ st.envelope.now) (hb : st.envelope.outbox.length ≤ 1) :
    Goldilocks.Simulation.OneVote st.envelope.now
      (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release)
        (AsChainShape.pollBatch release (AsChainShape.pollBatch release st t).1 t').1
        ).envelope := by
  let next := (AsChainShape.pollBatch release (AsChainShape.pollBatch release st t).1 t').1
  have he : next.envelope.now = st.envelope.now := by
    exact (congrArg Prod.snd (pollBatch_identity _ release t')).trans
      (congrArg Prod.snd (pollBatch_identity st release t))
  have hq : Goldilocks.Simulation.OneVote next.envelope.now next.envelope := by
    rw [Goldilocks.Simulation.oneVote_iff]
    have hn : next.envelope.outbox = [] := two_polls_empty release st t t' hb
    exact ⟨by simp only [hn, List.not_mem_nil, false_implies, implies_true], Or.inl hn⟩
  have hi := nodeTick_oneVote next sign release (by rwa [he]) hq
  rwa [he] at hi

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- Poll candidates are data objects, so their release fold leaves the queue
exactly as the native poll left it. -/
theorem dutyStep_poll_outbox (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (hsel : rho.ownKey v ∈ rho.sel .poll) :
    ((rho.dutyStep v nd (.poll t)).1.st.1 hn).envelope.outbox =
      (AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn)
        (t : Time)).1.envelope.outbox := by
  have hr : ∀
      (n : Model.Node
          (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) cs,
      (∀ o ∈ cs, ∃ a b children, o = Model.Obj.mk a (.data b) children) →
      ((Model.releaseAll _ rho.hash (rho.ownKey v) n cs).1.st.1 hn).envelope.outbox =
        (n.st.1 hn).envelope.outbox := by
    intro n cs hc
    induction cs generalizing n with
    | nil => rfl
    | cons c cs ih =>
      rw [Model.releaseAll]
      have tail := fun o ho => hc o (List.mem_cons_of_mem _ ho)
      split
      · rw [ih _ tail]
        obtain ⟨a, b, children, rfl⟩ := hc c List.mem_cons_self
        exact recordOwn_data_outbox _ _ _ _ _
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

omit [DecidableEq V] in
/-- The native poll clears the FG duty, and own-publication admission does
not rearm it. -/
theorem dutyStep_poll_due (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (hsel : rho.ownKey v ∈ rho.sel .poll) :
    ((rho.dutyStep v nd (.poll t)).1.st.1 hn).envelope.fgDue = false := by
  rw (config := { transparency := .default }) [rho.dutyStep_eq]
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.poll t)) from
        hsel)]
  apply Model.releaseAll_invariant
    (fun st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State =>
      (st.1 hn).envelope.fgDue = false) rho.hash (rho.ownKey v)
  · intro st o hs _ h
    exact (recordOwn_due (st.1 hn) o hs).trans h
  · dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact pollBatch_due (S.release (pubOf E)) (nd.st.1 hn) (t : Time)

omit [DecidableEq V] in
/-- A second native engine poll only drains the first poll's remaining queue. -/
theorem two_duty_polls_empty (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t t'
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hb : (nd.st.1 hn).envelope.outbox.length ≤ 1) :
    (((rho.dutyStep v (rho.dutyStep v nd (.poll t)).1 (.poll t')).1.st.1 hn)
      ).envelope.outbox = [] := by
  rw [dutyStep_poll_outbox S epochOf rho hn _ _ _ hsel, pollBatch_outbox,
    pollPrepared_outbox_of_not_due _ _ (dutyStep_poll_due S epochOf rho hn _ _ _ hsel),
    dutyStep_poll_outbox S epochOf rho hn _ _ _ hsel]
  have hd := pollBatch_due (S.release (pubOf E)) (nd.st.1 hn) (t : Time)
  have he := two_polls_empty (S.release (pubOf E)) (nd.st.1 hn)
    (t : Time) (t' : Time) hb
  rw [pollBatch_outbox, pollPrepared_outbox_of_not_due _ _ hd] at he
  exact he

omit [DecidableEq V] in
/-- The public-tick duty releases no objects, so the engine state is the
native tick state with the held-release flag set. -/
theorem dutyStep_pollPropose_state (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (hsel : rho.ownKey v ∈ rho.sel .poll) :
    ((rho.dutyStep v nd (.pollPropose t)).1.st.1 hn) =
      let next := NodeAsChainShape.nodeTick
        (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E))) (nd.st.1 hn)
      {next with envelope := {next.envelope with ticked := true}} := by
  rw (config := { transparency := .default }) [rho.dutyStep_eq]
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.pollPropose t))
        from hsel)]
  have hc : ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
      (.pollPropose t)).2 = [] := by
    dsimp only [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    rfl
  simp only [hc, Model.Run.signedCandidate, List.filterMap_nil, ite_self,
    Model.releaseAll]
  dsimp only [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
    Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
  rw [dite_eq_left hn]
  rfl

omit [DecidableEq V] in
/-- Own-publication folds preserve the fixed-clock one-vote contract. -/
theorem release_oneVote (k : Fin (Fintype.card V))
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) cs t
    (ht : 0 ≤ t) (hnow : (nd.st.1 hn).envelope.now = t)
    (h : Goldilocks.Simulation.OneVote t (nd.st.1 hn).envelope) :
    let post := (Model.releaseAll _ rho.hash k nd cs).1.st.1 hn
    post.envelope.now = t ∧ Goldilocks.Simulation.OneVote t post.envelope := by
  apply Model.releaseAll_invariant
    (fun st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State =>
      (st.1 hn).envelope.now = t ∧ Goldilocks.Simulation.OneVote t (st.1 hn).envelope)
    rho.hash k nd cs
  · intro st o hs _ hi
    constructor
    · exact (congrArg Prod.snd (recordOwn_identity (st.1 hn) o hs)).trans hi.1
    · have hq : Goldilocks.Simulation.OneVote (st.1 hn).envelope.now
          (st.1 hn).envelope := by rw [hi.1]; exact hi.2
      have hnext := recordOwn_oneVote (st.1 hn) o hs (by rwa [hi.1]) hq
      rwa [hi.1] at hnext
  · exact ⟨hnow, h⟩

omit [DecidableEq V] in
/-- The proposal duty preserves one-vote even when its own block is recorded. -/
theorem dutyStep_propose_oneVote (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) s hs
    (ht : 0 ≤ (nd.st.1 hn).envelope.now)
    (h : Goldilocks.Simulation.OneVote (nd.st.1 hn).envelope.now (nd.st.1 hn).envelope) :
    let post := (rho.dutyStep v nd (.propose s hs)).1.st.1 hn
    Goldilocks.Simulation.OneVote (nd.st.1 hn).envelope.now post.envelope := by
  rw (config := { transparency := .default }) [rho.dutyStep_eq]
  split
  · apply (release_oneVote S epochOf rho hn (rho.ownKey v) _ _ _ ht ?_ ?_).2
    · dsimp only
        [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      exact congrArg Prod.snd (propose_identity _ _ _ s)
    · dsimp only
        [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      exact propose_oneVote _ _ _ _ h
  · exact h

omit [DecidableEq V] in
/-- A proposal duty changes neither the engine clock nor the FG update flag. -/
theorem dutyStep_propose_clock_due (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) s hs :
    let post := (rho.dutyStep v nd (.propose s hs)).1.st.1 hn
    (post.envelope.now, post.envelope.fgDue) =
      ((nd.st.1 hn).envelope.now, (nd.st.1 hn).envelope.fgDue) := by
  rw (config := { transparency := .default }) [rho.dutyStep_eq]
  split
  · apply Model.releaseAll_invariant
      (fun st :
          (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State =>
        ((st.1 hn).envelope.now, (st.1 hn).envelope.fgDue) =
          ((nd.st.1 hn).envelope.now, (nd.st.1 hn).envelope.fgDue))
      rho.hash (rho.ownKey v)
    · intro st o hd _ h
      exact (Prod.ext (congrArg Prod.snd (recordOwn_identity (st.1 hn) o hd))
        (recordOwn_due (st.1 hn) o hd)).trans h
    · dsimp only
        [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      dsimp only [AsChainShape.nodeOps]
      unfold NodeAsChainShape.propose
      dsimp only
      split <;> rfl
  · rfl

omit [DecidableEq V] in
/-- Poll release preserves the clock as well as draining the queue. -/
theorem dutyStep_poll_now (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (hsel : rho.ownKey v ∈ rho.sel .poll) :
    ((rho.dutyStep v nd (.poll t)).1.st.1 hn).envelope.now = (nd.st.1 hn).envelope.now := by
  rw (config := { transparency := .default }) [rho.dutyStep_eq]
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.poll t)) from
        hsel)]
  apply Model.releaseAll_invariant
    (fun st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State =>
      (st.1 hn).envelope.now = (nd.st.1 hn).envelope.now) rho.hash (rho.ownKey v)
  · intro st o hs _ h
    exact (congrArg Prod.snd (recordOwn_identity (st.1 hn) o hs)).trans h
  · dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact congrArg Prod.snd (pollBatch_identity _ _ (t : Time))

omit [DecidableEq V] in
/-- The actual leading duties drain publications before starting the AC tick. -/
theorem preDuties_oneVote (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (ht : 0 ≤ (nd.st.1 hn).envelope.now)
    (hb : (nd.st.1 hn).envelope.outbox.length ≤ 1) :
    let post := (rho.runDuties v nd [.poll t, .poll t, .pollPropose t]).1.st.1 hn
    post.envelope.now = (nd.st.1 hn).envelope.now ∧
      Goldilocks.Simulation.OneVote (nd.st.1 hn).envelope.now post.envelope := by
  let mid := (rho.dutyStep v (rho.dutyStep v nd (.poll t)).1 (.poll t)).1
  have hmid : (mid.st.1 hn).envelope.now = (nd.st.1 hn).envelope.now :=
    (dutyStep_poll_now S epochOf rho hn _ _ _ hsel).trans
      (dutyStep_poll_now S epochOf rho hn _ _ _ hsel)
  have hnil : (mid.st.1 hn).envelope.outbox = [] :=
    two_duty_polls_empty S epochOf rho hn v nd t t hsel hb
  have hq : Goldilocks.Simulation.OneVote (mid.st.1 hn).envelope.now
      (mid.st.1 hn).envelope := by
    rw [Goldilocks.Simulation.oneVote_iff]
    exact ⟨by simp only [hnil, List.not_mem_nil, false_implies, implies_true], Or.inl hnil⟩
  have hnext := nodeTick_oneVote (mid.st.1 hn) (S.sign (pubOf E)) (S.release (pubOf E))
    (by rwa [hmid]) hq
  change let post := ((rho.dutyStep v mid (.pollPropose t)).1.st.1 hn)
    post.envelope.now = _ ∧ Goldilocks.Simulation.OneVote _ post.envelope
  rw [dutyStep_pollPropose_state S epochOf rho hn _ _ _ hsel]
  constructor
  · exact (congrArg Prod.snd (nodeTick_identity _ _ _)).trans hmid
  · rw [Goldilocks.Simulation.oneVote_iff] at hnext ⊢
    rwa [hmid] at hnext

omit [DecidableEq V] in
/-- At a slot start the actual leading engine duties leave no queued body. -/
theorem preDuties_outbox_empty (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
        (s : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (ht : (nd.st.1 hn).envelope.now = (S.params (pubOf E) hn).ts s)
    (hb : (nd.st.1 hn).envelope.outbox.length ≤ 1) :
    (((rho.runDuties v nd [.poll t, .poll t, .pollPropose t]).1.st.1 hn)
      ).envelope.outbox = [] := by
  let mid := (rho.dutyStep v (rho.dutyStep v nd (.poll t)).1 (.poll t)).1
  have hmid : (mid.st.1 hn).envelope.now = (nd.st.1 hn).envelope.now :=
    (dutyStep_poll_now S epochOf rho hn _ _ _ hsel).trans
      (dutyStep_poll_now S epochOf rho hn _ _ _ hsel)
  change ((rho.dutyStep v mid (.pollPropose t)).1.st.1 hn).envelope.outbox = []
  rw [dutyStep_pollPropose_state S epochOf rho hn _ _ _ hsel]
  dsimp only
  rw [nodeTick_outbox_of_not_vote]
  · exact two_duty_polls_empty S epochOf rho hn v nd t t hsel hb
  · rw [hmid, ht]
    exact slotStart_not_vote_phase s

omit [DecidableEq V] in
/-- A scheduled proposal, if present, preserves the clock and the one-vote bound. -/
theorem proposeAt_oneVote (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (ht : 0 ≤ (nd.st.1 hn).envelope.now)
    (h : Goldilocks.Simulation.OneVote (nd.st.1 hn).envelope.now (nd.st.1 hn).envelope) :
    let post := (rho.runDuties v nd ((skeleton (pubOf E) S.vote).proposeAt t)).1.st.1 hn
    post.envelope.now = (nd.st.1 hn).envelope.now ∧
      Goldilocks.Simulation.OneVote (nd.st.1 hn).envelope.now post.envelope := by
  rcases Goldilocks.Simulation.Skeleton.proposeAt_cases (skeleton (pubOf E) S.vote) t with
    ⟨he, _⟩ | ⟨s, hs, he, _⟩
  · rw [he]
    exact ⟨rfl, h⟩
  · rw [he]
    exact ⟨congrArg Prod.fst (dutyStep_propose_clock_due S epochOf rho hn v nd s hs),
      dutyStep_propose_oneVote S epochOf rho hn v nd s hs ht h⟩

omit [DecidableEq V] in
/-- The two trailing engine polls drain the AC vote and the new FG attestation. -/
theorem tickDuties_outbox_empty (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (ht : 0 ≤ t) (hnow : (nd.st.1 hn).envelope.now = t)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hb : (nd.st.1 hn).envelope.outbox.length ≤ 1) :
    (((rho.runDuties v nd
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties
          t)).1.st.1 hn)
      ).envelope.outbox = [] := by
  have hd : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t =
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
        (skeleton (pubOf E) S.vote).proposeAt t ++ [.poll t.toNat, .poll t.toNat] := by
    change (skeleton (pubOf E) S.vote).duties t = _
    simp only [Skeleton.duties, Skeleton.stepAt, skeleton, ht, ite_true,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append]
    rfl
  rw [hd]
  rw (config := { transparency := .default })
    [rho.runDuties_append_fst, rho.runDuties_append_fst]
  have hp := preDuties_oneVote S epochOf rho hn v nd t.toNat hsel (by rwa [hnow]) hb
  have hq := proposeAt_oneVote S epochOf rho hn v
    (rho.runDuties v nd [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]).1 t
    (by rw [hp.1, hnow]; exact ht)
    (by rw [hp.1]; exact hp.2)
  apply two_duty_polls_empty S epochOf rho hn v _ _ _ hsel
  exact (Goldilocks.Simulation.atMostOneVote_iff _).mp
    (Goldilocks.Simulation.OneVote.atMost hq.2) |>.2

omit [DecidableEq V] in
/-- Every nonnegative tick ends with a selected FG-clearing poll. -/
theorem tickDuties_due (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (ht : 0 ≤ t) (hsel : rho.ownKey v ∈ rho.sel .poll) :
    (((rho.runDuties v nd
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties
          t)).1.st.1 hn)
      ).envelope.fgDue = false := by
  have hd : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t =
      ([.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
        (skeleton (pubOf E) S.vote).proposeAt t ++ [.poll t.toNat]) ++ [.poll t.toNat] := by
    exact Goldilocks.Simulation.duties_eq S t ht
  rw [hd]
  rw (config := { transparency := .default }) [rho.runDuties_append_fst]
  exact dutyStep_poll_due S epochOf rho hn _ _ _ hsel

end Consensus.Goldilocks.Dynasty.Simulation

end
