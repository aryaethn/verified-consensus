module
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.VoteQueueStamp
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Reads
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Envelope
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSourceRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedClock
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.QueuePool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Lemmas.Model.Candidates

public section

/-! # Native adapter for vote-forward queue stamps -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

private theorem apply_voteStamped (t : Time) (st : AsChainShape.State sp R binding) origin r
    (h : Goldilocks.Simulation.VoteQueueStamped t st.envelope) :
    Goldilocks.Simulation.VoteQueueStamped t (AsChainShape.apply st origin r).envelope :=
  Goldilocks.Simulation.voteStamped_apply t st.envelope origin
    (⟨r.1.fg.toStore, r.1.ac, r.1.record⟩, r.2) h

private theorem processOne_voteStamped (t : Time) (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o
    (h : Goldilocks.Simulation.VoteQueueStamped t st.envelope) :
    Goldilocks.Simulation.VoteQueueStamped t (NodeAsChainShape.processOne
      (wireCodec sp binding io) (AsChainShape.adapter (fun _ _ => true)
        (fun _ _ => true)) hs st o).envelope := by
  classical
  have relay (e : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      Goldilocks.Simulation.VoteQueueStamped t (relayIf e c o) ↔
        Goldilocks.Simulation.VoteQueueStamped t e := by
    unfold relayIf
    split <;> simp only [Goldilocks.Simulation.voteQueueStamped_iff]
  unfold NodeAsChainShape.processOne
  split
  · dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [relay]
    exact apply_voteStamped t _ _ _ h
  · exact apply_voteStamped t _ _ _ h
  · dsimp only [AsChainShape.adapter]
    rw [relay]
    exact apply_voteStamped t _ _ _ h
  · exact h

mutual
private theorem visit_voteStamped (t : Time) (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (h : Goldilocks.Simulation.VoteQueueStamped t st.envelope) :
    Goldilocks.Simulation.VoteQueueStamped t (NodeAsChainShape.visit
      (wireCodec sp binding io) (AsChainShape.adapter (fun _ _ => true)
        (fun _ _ => true)) hs st o).envelope := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_voteStamped t io hs st _ h
    · exact visitList_voteStamped t io hs _ cs (processOne_voteStamped t io hs st _ h)

private theorem visitList_voteStamped (t : Time) (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding))
    (h : Goldilocks.Simulation.VoteQueueStamped t st.envelope) :
    Goldilocks.Simulation.VoteQueueStamped t (NodeAsChainShape.visitList
      (wireCodec sp binding io) (AsChainShape.adapter (fun _ _ => true)
        (fun _ _ => true)) hs st os).envelope := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact visitList_voteStamped t io hs _ os (visit_voteStamped t io hs st o h)
end

/-- Native recursive dispatch preserves the shared envelope's stamp invariant;
its registry-dependent block handler is not replaced by a stock transition. -/
theorem process_voteStamped (t : Time) (st : AsChainShape.State sp R binding) o hs
    (h : Goldilocks.Simulation.VoteQueueStamped t st.envelope) :
    Goldilocks.Simulation.VoteQueueStamped t (AsChainShape.process st o hs).envelope :=
  visit_voteStamped t st.envelope.voteIO hs st o h

private theorem recordOwn_voteStamped (t : Time)
    (st : AsChainShape.State sp R binding) o hs
    (h : Goldilocks.Simulation.VoteQueueStamped t st.envelope) :
    Goldilocks.Simulation.VoteQueueStamped t (AsChainShape.recordOwn st o hs).envelope := by
  unfold AsChainShape.recordOwn
  split
  · simpa only [Goldilocks.Simulation.voteQueueStamped_iff] using h
  · unfold NodeAsChainShape.recordBlock
    split
    · exact apply_voteStamped t _ _ _ h
    · exact h
  · exact h

private theorem propose_voteStamped (t : Time)
    (st : AsChainShape.State sp R binding) sign release s
    (h : Goldilocks.Simulation.VoteQueueStamped t st.envelope) :
    Goldilocks.Simulation.VoteQueueStamped t
      (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
        (AsChainShape.adapter sign release) st s).1.envelope := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> simpa only [Goldilocks.Simulation.voteQueueStamped_iff,
    AsChainShape.adapter, AsChainShape.State.setNode] using h

private theorem nodeTick_voteStamped (t : Time)
    (st : AsChainShape.State sp R binding) sign release
    (h : Goldilocks.Simulation.VoteQueueStamped t st.envelope) :
    Goldilocks.Simulation.VoteQueueStamped t
      (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).envelope := by
  unfold NodeAsChainShape.nodeTick
  split
  · simpa only [Goldilocks.Simulation.voteQueueStamped_iff, AsChainShape.adapter] using
      apply_voteStamped t st none _ h
  · exact h

private theorem pollBatch_voteStamped (t : Time)
    (st : AsChainShape.State sp R binding) release u
    (h : Goldilocks.Simulation.VoteQueueStamped t st.envelope) :
    Goldilocks.Simulation.VoteQueueStamped t
      (AsChainShape.pollBatch release st u).1.envelope := by
  rw [Goldilocks.Simulation.voteQueueStamped_iff] at h ⊢
  refine ⟨(congrArg Prod.snd (pollBatch_identity st release u)).trans h.1, ?_⟩
  intro q hq
  change q ∈ ([] : List (Time × AC.Vote sp.n × Wire sp.n binding)) at hq
  cases hq

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem act_voteStamped (t : Time)
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : Goldilocks.Simulation.VoteQueueStamped t (st.1 hn).envelope) :
    Goldilocks.Simulation.VoteQueueStamped t
      (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st d).1.1
          hn).envelope := by
  cases d with
  | act s k => exact h
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact propose_voteStamped t _ _ _ _ h
  | pollPropose u =>
    dsimp only [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    simpa only [Goldilocks.Simulation.voteQueueStamped_iff, AsChainShape.nodeOps] using
      nodeTick_voteStamped t (st.1 hn) (S.sign (pubOf E)) (S.release (pubOf E)) h
  | poll u =>
    dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact pollBatch_voteStamped t _ _ (u : Time) h

omit [DecidableEq V] in
/-- Actual selected duties, including own-publication admission folds, preserve
the native envelope's fixed-clock vote-forward stamp invariant. -/
theorem runDuties_voteStamped (t : Time) (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) ds
    (h : Goldilocks.Simulation.VoteQueueStamped t (nd.st.1 hn).envelope) :
    Goldilocks.Simulation.VoteQueueStamped t
      (((rho.runDuties v nd ds).1.st.1 hn).envelope) := by
  apply rho.runDuties_invariant
    (fun st => Goldilocks.Simulation.VoteQueueStamped t (st.1 hn).envelope) v ds nd
  · intro st d _ hi
    exact act_voteStamped S epochOf hn t st d hi
  · intro st o hs _ hi
    exact recordOwn_voteStamped t (st.1 hn) o hs hi
  · exact h

omit [DecidableEq V] in
private theorem poll_candidate_vote_queue (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        (u : Nat)
    {t : Time} {m : AC.Vote (Fintype.card V)} {w : Wire (Fintype.card V) S.vote}
    (ho : Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward t (encodeVote m))) [w] ∈ rho.signedCandidate v (.poll u)
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            (.poll u)).2) :
    ∃ q ∈ (nd.st.1 hn).envelope.voteForwards, q.1 = t ∧ q.2.1 = m ∧ q.2.2 = w := by
  obtain ⟨body, cs, hm, _, _, he⟩ := rho.mem_signedCandidate.mp ho
  have hmsg := congrArg Model.Obj.msg he
  have hcar := congrArg Model.Obj.carried he
  have ha :
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
      (.poll u)).2 =
      ((AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) (u : Time)).2.map
        (fun p => (Model.Msg.data p.1, p.2))) := by
    dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    rfl
  rw [ha] at hm
  obtain ⟨⟨b, children⟩, hb, he⟩ := List.mem_map.mp hm
  injection he with hm hcs
  subst body cs
  have hp : (AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) (u : Time)).2 =
    (((pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox.head?.map
      (fun b => (b, []))).toList ++
      ((nd.st.1 hn).envelope.forwards.map fun p => (.forward p.1, p.2)) ++
      ((nd.st.1 hn).envelope.voteForwards.map fun p =>
        (.voteForward p.1 (encodeVote p.2.1), [p.2.2]))) ++
      (if S.release (pubOf E) (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now &&
          (nd.st.1 hn).envelope.ticked then
        (nd.st.1 hn).envelope.held.map (fun a => (.att (encodeAtt a), [])) else []) := by
    rw [pollPrepared_eq, pollAdmitted_eq]
    rfl
  rw [hp] at hb
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · cases hh : (pollPrepared (S.release (pubOf E))
            (nd.st.1 hn)).envelope.outbox.head? with
        | none => rw [hh] at hb; cases hb
        | some b =>
          rw [hh] at hb
          cases List.mem_singleton.mp hb
          cases hcar
      · obtain ⟨q, _, he⟩ := List.mem_map.mp hb
        cases he
        cases hmsg
    · obtain ⟨q, hq, he⟩ := List.mem_map.mp hb
      cases he
      have he := Body.voteForward.inj (Model.Msg.data.inj hmsg)
      have hm := congrArg (decodeVote (Fintype.card V)) he.2
      simp only [Goldilocks.Simulation.decodeVote_encodeVote] at hm
      exact ⟨q, hq, he.1.symm, Option.some.inj hm.symm, (List.cons.inj hcar).1.symm⟩
  · split at hb
    · obtain ⟨a, _, he⟩ := List.mem_map.mp hb
      cases he
      cases hmsg
    · cases hb

omit [DecidableEq V] in
private theorem duty_candidate_vote_stamp (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) d u
    (h : Goldilocks.Simulation.VoteQueueStamped u (nd.st.1 hn).envelope)
    {t : Time} {m : AC.Vote (Fintype.card V)} {w : Wire (Fintype.card V) S.vote}
    (ho : Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward t (encodeVote m))) [w] ∈ rho.signedCandidate v d
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            d).2) : t
            = u := by
  cases d with
  | poll n =>
    obtain ⟨q, hq, ht, -, -⟩ := poll_candidate_vote_queue S epochOf rho hn v nd n ho
    exact ht.symm.trans (((Goldilocks.Simulation.voteQueueStamped_iff _ _).mp h).2 q hq)
  | act s k =>
    obtain ⟨_, _, hm, _⟩ := rho.mem_signedCandidate.mp ho
    exact absurd hm List.not_mem_nil
  | propose s hs =>
    obtain ⟨b, cs, _, _, _, he⟩ := rho.mem_signedCandidate.mp ho
    injection he with ha hm _
    subst b
    have hr : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).candidateRole
        (.propose s hs) (.data (.voteForward t (encodeVote m))) = .proposer s := by
      change (S.vote.candidateRole (Fintype.card V) (.propose s hs)
        (.data (.voteForward t (encodeVote m)))).getD (.proposer s) = _
      rw [Goldilocks.Simulation.candidateRole_of_not_vote S.vote _ _ _
        (fun _ _ h => by cases h)]
      rfl
    have ha' := Model.Auth.signed.inj ha
    have hc : (ShapeRole.poll : ShapeRole S.vote.Kind) = .proposer s := ha'.2.trans hr
    cases hc
  | pollPropose n =>
    have he : ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
        nd.st
        (.pollPropose n)).2 = [] := by
      dsimp only
          [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      rfl
    obtain ⟨_, _, hm, _⟩ := rho.mem_signedCandidate.mp ho
    rw [he] at hm
    cases hm

omit [DecidableEq V] in
private theorem runDuties_released_vote_stamp (v : V) ds
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) u
    (h : Goldilocks.Simulation.VoteQueueStamped u (nd.st.1 hn).envelope)
    {t : Time} {m : AC.Vote (Fintype.card V)} {w : Wire (Fintype.card V) S.vote}
    (ho : Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward t (encodeVote m))) [w] ∈ (rho.runDuties v nd ds).2) : t = u := by
  induction ds generalizing nd with
  | nil => cases ho
  | cons d ds ih =>
    rw [rho.runDuties_cons] at ho
    rcases List.mem_append.mp ho with ho | ho
    · rw [rho.dutyStep_eq] at ho
      split at ho
      · exact duty_candidate_vote_stamp S epochOf rho hn v nd d u h
          (Model.releaseAll_subset _ _ _ _ _ ho)
      · cases ho
    · apply ih _ ?_ ho
      have hi := runDuties_voteStamped S epochOf rho hn u v nd [d] h
      simpa only [rho.runDuties_cons, rho.runDuties_nil] using hi

omit [DecidableEq V] in
private theorem gossip_not_vote_wrapper
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (v : V) u t (m : AC.Vote (Fintype.card V)) (w : Wire (Fintype.card V) S.vote)
    (ho : Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward t (encodeVote m))) [w] ∈
        (Model.releaseAll _ rho.hash (rho.ownKey v) nd
          (Model.gossipCandidates _ nd.st u)).2) : False := by
  obtain ⟨mc, _, he⟩ := Model.mem_gossipCandidates.mp
    (Model.releaseAll_subset _ _ _ _ _ ho)
  have ha := congrArg Model.Obj.auth he
  cases ha

include hn in
/-- Every native released vote wrapper carries its actual sending event's
clock. This covers ticks and recursive deliveries, without a first-release premise. -/
theorem released_voteForward_stamp (hv : rho.ExecutionValid) {i : Nat} {v : V} {u t : Time}
    (he : rho.SendsAt v i u) (m : AC.Vote (Fintype.card V)) {w : Wire (Fintype.card V) S.vote}
    (ho : Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward t (encodeVote m))) [w] ∈ rho.releasesAt i) : t = u := by
  rcases he with he | ⟨receipt, he⟩
  · simp only [Model.Run.releasesAt, he, Model.Run.tick] at ho
    split at ho
    · rcases List.mem_append.mp ho with ho | ho
      · apply runDuties_released_vote_stamp S epochOf rho hn v _ _ u ?_ ho
        rw [Goldilocks.Simulation.voteQueueStamped_iff]
        change u = u ∧ ∀ q ∈ (stateAt S epochOf rho hn v i).envelope.voteForwards, q.1 = u
        rw [stateAt_voteForwards_empty S epochOf rho hn hv v i]
        exact ⟨rfl, fun q hq => (List.not_mem_nil hq).elim⟩
      · exact (gossip_not_vote_wrapper S epochOf rho _ v u t m w ho).elim
    · cases ho
  · simp only [Model.Run.releasesAt, he, Model.Run.deliver] at ho
    rcases List.mem_append.mp ho with ho | ho
    · apply runDuties_released_vote_stamp S epochOf rho hn v _ _ u ?_ ho
      change Goldilocks.Simulation.VoteQueueStamped u
        (AsChainShape.process (stateAt S epochOf rho hn v i) receipt _).envelope
      apply process_voteStamped
      rw [Goldilocks.Simulation.voteQueueStamped_iff,
        stateAt_voteForwards_empty S epochOf rho hn hv v i]
      exact ⟨(now_eq_lastClock S epochOf rho hn v i).trans
        (lastClock_of_deliver S epochOf rho hv v he), fun q hq => (List.not_mem_nil hq).elim⟩
    · exact (gossip_not_vote_wrapper S epochOf rho _ v u t m w ho).elim

private theorem apply_vote_pool (st : AsChainShape.State sp R binding) origin r
    (h : ∀ q ∈ st.envelope.voteForwards, q.2.1 ∈ st.node.ac.pool q.2.1.slot)
    (hg : ∀ s, st.node.ac.pool s ⊆ r.1.ac.pool s) :
    ∀ q ∈ (AsChainShape.apply st origin r).envelope.voteForwards,
      q.2.1 ∈ (AsChainShape.apply st origin r).node.ac.pool q.2.1.slot :=
  Goldilocks.Simulation.votePool_apply st.envelope origin
    (⟨r.1.fg.toStore, r.1.ac, r.1.record⟩, r.2) h hg

private theorem onBlock_pool_mono (st : AsChainShape.State sp R binding) b s :
    st.node.ac.pool s ⊆ (Node.onBlock AsChainShape.encodeAC st.envelope.self
      st.node st.envelope.now b).1.ac.pool s := by
  unfold Node.onBlock
  split
  · exact List.Subset.refl _
  · split
    · exact List.Subset.refl _
    · exact AC.step_pool_subset _ _ _ _ (.block b) (by simp) s

private theorem processOne_vote_pool (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o
    (h : ∀ q ∈ st.envelope.voteForwards, q.2.1 ∈ st.node.ac.pool q.2.1.slot) :
    let post := NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o
    (∀ s, st.node.ac.pool s ⊆ post.node.ac.pool s) ∧
      ∀ q ∈ post.envelope.voteForwards, q.2.1 ∈ post.node.ac.pool q.2.1.slot := by
  classical
  have relay (st : AsChainShape.State sp R binding) (c : Prop) [Decidable c]
      (h : ∀ q ∈ st.envelope.voteForwards, q.2.1 ∈ st.node.ac.pool q.2.1.slot) :
      ∀ q ∈ (relayIf st.envelope c o).voteForwards,
        q.2.1 ∈ st.node.ac.pool q.2.1.slot := by
    unfold relayIf
    split <;> exact h
  unfold NodeAsChainShape.processOne
  split
  · rename_i b hb
    dsimp only [AsChainShape.adapter]
    unfold relayIf
    by_cases hc : st.node.fg.blocks b.root ≠ some b ∧
        (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node st.envelope.now b
          ).1.fg.blocks b.root = some b
    · rw (config := { transparency := .default }) [ite_eq_left hc]
      exact ⟨onBlock_pool_mono st b,
        apply_vote_pool _ none _ h (onBlock_pool_mono st b)⟩
    · rw (config := { transparency := .default }) [ite_eq_right hc]
      exact ⟨onBlock_pool_mono st b,
        apply_vote_pool _ none _ h (onBlock_pool_mono st b)⟩
  · refine ⟨?_, apply_vote_pool st (some o) _ h ?_⟩ <;>
      exact fun s => AC.step_pool_subset _ _ _ _ (.message _) (by simp) s
  · dsimp only [AsChainShape.adapter]
    refine ⟨fun _ => List.Subset.refl _, ?_⟩
    exact relay _ _ (apply_vote_pool st none _ h (fun _ => List.Subset.refl _))
  · exact ⟨fun _ => List.Subset.refl _, h⟩

mutual
private theorem visit_vote_pool (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (h : ∀ q ∈ st.envelope.voteForwards, q.2.1 ∈ st.node.ac.pool q.2.1.slot) :
    let post := NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o
    (∀ s, st.node.ac.pool s ⊆ post.node.ac.pool s) ∧
      ∀ q ∈ post.envelope.voteForwards, q.2.1 ∈ post.node.ac.pool q.2.1.slot := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    have hp := processOne_vote_pool io hs st (.mk a m cs) h
    split
    · exact hp
    · have hq := visitList_vote_pool io hs _ cs hp.2
      exact ⟨fun s _ hm => hq.1 s (hp.1 s hm), hq.2⟩

private theorem visitList_vote_pool (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding))
    (h : ∀ q ∈ st.envelope.voteForwards, q.2.1 ∈ st.node.ac.pool q.2.1.slot) :
    let post := NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os
    (∀ s, st.node.ac.pool s ⊆ post.node.ac.pool s) ∧
      ∀ q ∈ post.envelope.voteForwards, q.2.1 ∈ post.node.ac.pool q.2.1.slot := by
  cases os with
  | nil => exact ⟨fun _ => List.Subset.refl _, h⟩
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    have hp := visit_vote_pool io hs st o h
    have hq := visitList_vote_pool io hs _ os hp.2
    exact ⟨fun s _ hm => hq.1 s (hp.1 s hm), hq.2⟩
end

private theorem recordOwn_vote_pool (st : AsChainShape.State sp R binding) o hs
    (h : ∀ q ∈ st.envelope.voteForwards, q.2.1 ∈ st.node.ac.pool q.2.1.slot) :
    let post := AsChainShape.recordOwn st o hs
    (∀ s, st.node.ac.pool s ⊆ post.node.ac.pool s) ∧
      ∀ q ∈ post.envelope.voteForwards, q.2.1 ∈ post.node.ac.pool q.2.1.slot := by
  unfold AsChainShape.recordOwn
  split
  · exact ⟨fun _ => List.Subset.refl _, h⟩
  · unfold NodeAsChainShape.recordBlock
    split
    · exact ⟨onBlock_pool_mono st _,
        apply_vote_pool _ none _ h (onBlock_pool_mono st _)⟩
    · exact ⟨fun _ => List.Subset.refl _, h⟩
  · exact ⟨fun _ => List.Subset.refl _, h⟩

private theorem propose_vote_pool (st : AsChainShape.State sp R binding) sign release s
    (h : ∀ q ∈ st.envelope.voteForwards, q.2.1 ∈ st.node.ac.pool q.2.1.slot) :
    let post := (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st s).1
    (∀ s, st.node.ac.pool s ⊆ post.node.ac.pool s) ∧
      ∀ q ∈ post.envelope.voteForwards, q.2.1 ∈ post.node.ac.pool q.2.1.slot := by
  unfold NodeAsChainShape.propose
  dsimp only [AsChainShape.adapter, AsChainShape.State.setNode, AsChainShape.State.node,
    ACInterface.proposal, AC.acProposal_state]
  split <;> simp only [AC.acProposal_state] <;> exact ⟨fun _ => List.Subset.refl _, h⟩

private theorem nodeTick_vote_pool (st : AsChainShape.State sp R binding) sign release
    (h : ∀ q ∈ st.envelope.voteForwards, q.2.1 ∈ st.node.ac.pool q.2.1.slot) :
    let post := NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st
    (∀ s, st.node.ac.pool s ⊆ post.node.ac.pool s) ∧
      ∀ q ∈ post.envelope.voteForwards, q.2.1 ∈ post.node.ac.pool q.2.1.slot := by
  unfold NodeAsChainShape.nodeTick
  split
  · dsimp only [AsChainShape.adapter]
    exact ⟨fun s => AC.step_pool_subset _ _ _ _ .tick (by simp) s,
      apply_vote_pool st none _ h (fun s => AC.step_pool_subset _ _ _ _ .tick (by simp) s)⟩
  · exact ⟨fun _ => List.Subset.refl _, h⟩

private theorem pollBatch_pool (st : AsChainShape.State sp R binding) release u :
    (AsChainShape.pollBatch release st u).1.node.ac.pool = st.node.ac.pool := by
  have fold : ∀ (as : List (FG.Att sp.n)) (node : NodeState (goldilocksNode sp) R),
      (as.foldl (fun n a => (Node.onAttestation n a).1) node).ac = node.ac := by
    intro as
    induction as with
    | nil => intro node; rfl
    | cons a as ih => intro node; exact ih _
  have hadmit : (pollAdmitted release st).node.ac = st.node.ac := by
    rw [pollAdmitted_eq]
    split
    · exact fold _ _
    · rfl
  have fg (st : AsChainShape.State sp R binding) :
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter (fun _ _ => true) release)
        st).node.ac = st.node.ac := by
    unfold NodeAsChainShape.fgUpdate
    dsimp only [AsChainShape.adapter]
    split
    · simpa only [AsChainShape.State.node, AsChainShape.State.setNode] using
        AC.acToFG_state st.node.ac st.node.fg.toStore.toFrame st.envelope.now
    · split
      · simpa only [AsChainShape.State.node, AsChainShape.State.setNode] using
          AC.acToFG_state st.node.ac st.node.fg.toStore.toFrame st.envelope.now
      · split <;>
          simp only [AsChainShape.State.node, AsChainShape.State.setNode,
            Node.onAttestation, AC.acToFG_state]
  have hp : (AsChainShape.pollBatch release st u).1.node.ac =
      (pollPrepared release st).node.ac := by
    rw [pollPrepared_eq, pollAdmitted_eq]
    rfl
  rw [hp]
  rw [pollPrepared_eq]
  dsimp only
  split
  · rw [fg, hadmit]
  · rw [hadmit]

omit [DecidableEq V] in
private theorem act_vote_pool
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) d
    (h : ∀ q ∈ (st.1 hn).envelope.voteForwards,
      q.2.1 ∈ (st.1 hn).node.ac.pool q.2.1.slot) :
    let post :=
        (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
            d).1.1 hn)
    (∀ s, (st.1 hn).node.ac.pool s ⊆ post.node.ac.pool s) ∧
      ∀ q ∈ post.envelope.voteForwards, q.2.1 ∈ post.node.ac.pool q.2.1.slot := by
  cases d with
  | act s k => exact ⟨fun _ => List.Subset.refl _, h⟩
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact propose_vote_pool _ _ _ _ h
  | pollPropose u =>
    dsimp only [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact nodeTick_vote_pool (st.1 hn) (S.sign (pubOf E)) (S.release (pubOf E)) h
  | poll u =>
    dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    refine ⟨?_, ?_⟩
    · change ∀ s, (st.1 hn).node.ac.pool s ⊆
        (AsChainShape.pollBatch (S.release (pubOf E)) (st.1 hn) (u : Time)).1.node.ac.pool s
      rw [pollBatch_pool]
      exact fun _ => List.Subset.refl _
    · intro q hq
      change q ∈ ([] : List (Time × AC.Vote (Fintype.card V) ×
        Wire (Fintype.card V) S.vote)) at hq
      cases hq

omit [DecidableEq V] in
private theorem runDuties_vote_pool (v : V) ds
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (h : ∀ q ∈ (nd.st.1 hn).envelope.voteForwards,
      q.2.1 ∈ (nd.st.1 hn).node.ac.pool q.2.1.slot) :
    let post := ((rho.runDuties v nd ds).1.st.1 hn)
    (∀ s, (nd.st.1 hn).node.ac.pool s ⊆ post.node.ac.pool s) ∧
      ∀ q ∈ post.envelope.voteForwards, q.2.1 ∈ post.node.ac.pool q.2.1.slot := by
  apply rho.runDuties_invariant
    (fun st => (∀ s, (nd.st.1 hn).node.ac.pool s ⊆ (st.1 hn).node.ac.pool s) ∧
      ∀ q ∈ (st.1 hn).envelope.voteForwards,
        q.2.1 ∈ (st.1 hn).node.ac.pool q.2.1.slot) v ds nd
  · intro st d _ hi
    have hp := act_vote_pool S epochOf hn st d hi.2
    exact ⟨fun s _ hm => hp.1 s (hi.1 s hm), hp.2⟩
  · intro st o hs _ hi
    have hp := recordOwn_vote_pool (st.1 hn) o hs hi.2
    exact ⟨fun s _ hm => hp.1 s (hi.1 s hm), hp.2⟩
  · exact ⟨fun _ => List.Subset.refl _, h⟩

omit [DecidableEq V] in
private theorem dutyStep_vote_pool (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) d
    (h : ∀ q ∈ (nd.st.1 hn).envelope.voteForwards,
      q.2.1 ∈ (nd.st.1 hn).node.ac.pool q.2.1.slot) :
    let post := ((rho.dutyStep v nd d).1.st.1 hn)
    (∀ s, (nd.st.1 hn).node.ac.pool s ⊆ post.node.ac.pool s) ∧
      ∀ q ∈ post.envelope.voteForwards, q.2.1 ∈ post.node.ac.pool q.2.1.slot := by
  have hi := runDuties_vote_pool S epochOf rho hn v [d] nd h
  simpa only [rho.runDuties_cons, rho.runDuties_nil] using hi

omit [DecidableEq V] in
private theorem duty_candidate_vote_pool (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) d
    (h : ∀ q ∈ (nd.st.1 hn).envelope.voteForwards,
      q.2.1 ∈ (nd.st.1 hn).node.ac.pool q.2.1.slot)
    {t : Time} {m : AC.Vote (Fintype.card V)} {w : Wire (Fintype.card V) S.vote}
    (ho : Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward t (encodeVote m))) [w] ∈ rho.signedCandidate v d
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            d).2) :
    m ∈ (nd.st.1 hn).node.ac.pool m.slot := by
  cases d with
  | poll n =>
    obtain ⟨q, hq, -, hm, -⟩ := poll_candidate_vote_queue S epochOf rho hn v nd n ho
    exact hm ▸ h q hq
  | act s k =>
    obtain ⟨_, _, hm, _⟩ := rho.mem_signedCandidate.mp ho
    exact absurd hm List.not_mem_nil
  | propose s hs =>
    obtain ⟨b, cs, _, _, _, he⟩ := rho.mem_signedCandidate.mp ho
    injection he with ha hm _
    subst b
    have hr : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).candidateRole
        (.propose s hs) (.data (.voteForward t (encodeVote m))) = .proposer s := by
      change (S.vote.candidateRole (Fintype.card V) (.propose s hs)
        (.data (.voteForward t (encodeVote m)))).getD (.proposer s) = _
      rw [Goldilocks.Simulation.candidateRole_of_not_vote S.vote _ _ _
        (fun _ _ h => by cases h)]
      rfl
    have ha' := Model.Auth.signed.inj ha
    have hc : (ShapeRole.poll : ShapeRole S.vote.Kind) = .proposer s := ha'.2.trans hr
    cases hc
  | pollPropose n =>
    have he : ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
        nd.st
        (.pollPropose n)).2 = [] := by
      dsimp only
          [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      rfl
    obtain ⟨_, _, hm, _⟩ := rho.mem_signedCandidate.mp ho
    rw [he] at hm
    cases hm

omit [DecidableEq V] in
private theorem runDuties_released_vote_pool (v : V) ds
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (h : ∀ q ∈ (nd.st.1 hn).envelope.voteForwards,
      q.2.1 ∈ (nd.st.1 hn).node.ac.pool q.2.1.slot)
    {t : Time} {m : AC.Vote (Fintype.card V)} {w : Wire (Fintype.card V) S.vote}
    (ho : Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward t (encodeVote m))) [w] ∈ (rho.runDuties v nd ds).2) :
    m ∈ ((rho.runDuties v nd ds).1.st.1 hn).node.ac.pool m.slot := by
  induction ds generalizing nd with
  | nil => cases ho
  | cons d ds ih =>
    rw [rho.runDuties_cons] at ho ⊢
    have hp := dutyStep_vote_pool S epochOf rho hn v nd d h
    rcases List.mem_append.mp ho with ho | ho
    · have hm : m ∈ (nd.st.1 hn).node.ac.pool m.slot := by
        rw [rho.dutyStep_eq] at ho
        split at ho
        · exact duty_candidate_vote_pool S epochOf rho hn v nd d h
            (Model.releaseAll_subset _ _ _ _ _ ho)
        · cases ho
      exact (runDuties_vote_pool S epochOf rho hn v ds _ hp.2).1 m.slot (hp.1 m.slot hm)
    · exact ih _ hp.2 ho

omit [DecidableEq V] in
private theorem gossip_pool (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (m : AC.Vote (Fintype.card V)) (hm : m ∈ (nd.st.1 hn).node.ac.pool m.slot) :
    m ∈ ((Model.releaseAll _ rho.hash (rho.ownKey v) nd
      (Model.gossipCandidates _ nd.st t)).1.st.1 hn).node.ac.pool m.slot := by
  apply Model.releaseAll_invariant (fun st => m ∈ (st.1 hn).node.ac.pool m.slot)
    rho.hash (rho.ownKey v) nd
  · intro st o hs ho hi
    obtain ⟨mc, _, rfl⟩ := Model.mem_gossipCandidates.mp
      (Model.releaseAll_subset _ _ _ _ _ ho)
    have he : (AsChainShape.recordOwn (st.1 hn) (.mk .none mc.1 mc.2) hs).node.ac =
        (st.1 hn).node.ac := by
      unfold AsChainShape.recordOwn
      split
      · rfl
      · rename_i he
        cases congrArg Model.Obj.auth he
      · rfl
    change m ∈ (AsChainShape.recordOwn (st.1 hn) _ hs).node.ac.pool m.slot
    rw (config := { transparency := .default }) [he]
    exact hi
  · exact hm

include hn in
/-- Native released wrappers are backed by the sender's pool at the end of
the actual sending event, including recursively handled deliveries. -/
theorem released_voteForward_pool (hv : rho.ExecutionValid) {i : Nat} {v : V} {u t : Time}
    (he : rho.SendsAt v i u) (m : AC.Vote (Fintype.card V)) {w : Wire (Fintype.card V) S.vote}
    (ho : Model.Obj.mk (.signed (rho.ownKey v) .poll)
      (.data (.voteForward t (encodeVote m))) [w] ∈ rho.releasesAt i) :
    m ∈ (stateAt S epochOf rho hn v (i + 1)).node.ac.pool m.slot := by
  have empty : ∀ q ∈ (stateAt S epochOf rho hn v i).envelope.voteForwards,
      q.2.1 ∈ (stateAt S epochOf rho hn v i).node.ac.pool q.2.1.slot := by
    rw [stateAt_voteForwards_empty S epochOf rho hn hv v i]
    exact fun q hq => (List.not_mem_nil hq).elim
  rcases he with he | ⟨receipt, he⟩
  · have hs := rho.stateBefore_succ he
    rw [show stateAt S epochOf rho hn v (i + 1) =
      ((rho.tick (rho.stateBefore i v) v u).1.st.1 hn) from
      by simpa only [stateAt, Model.Run.step, Function.update_self] using
        congrArg (fun st => (st v).st.1 hn) hs]
    simp only [Model.Run.releasesAt, he, Model.Run.tick] at ho
    unfold Model.Run.tick
    split at ho
    · rename_i hw
      rw [ite_eq_left hw]
      rcases List.mem_append.mp ho with ho | ho
      · apply gossip_pool S epochOf rho hn v _ u m
        apply runDuties_released_vote_pool S epochOf rho hn v _ _ ?_ ho
        change ∀ q ∈ (stateAt S epochOf rho hn v i).envelope.voteForwards,
          q.2.1 ∈ (stateAt S epochOf rho hn v i).node.ac.pool q.2.1.slot
        exact empty
      · exact (gossip_not_vote_wrapper S epochOf rho _ v u t m w ho).elim
    · cases ho
  · have hs := rho.stateBefore_succ he
    rw [show stateAt S epochOf rho hn v (i + 1) =
      ((rho.deliver (rho.stateBefore i v) v receipt u).1.st.1 hn) from
      by simpa only [stateAt, Model.Run.step, Function.update_self] using
        congrArg (fun st => (st v).st.1 hn) hs]
    simp only [Model.Run.releasesAt, he, Model.Run.deliver] at ho
    unfold Model.Run.deliver
    rcases List.mem_append.mp ho with ho | ho
    · apply gossip_pool S epochOf rho hn v _ u m
      apply runDuties_released_vote_pool S epochOf rho hn v _ _ ?_ ho
      exact (visit_vote_pool _ _ (stateAt S epochOf rho hn v i) receipt empty).2
    · exact (gossip_not_vote_wrapper S epochOf rho _ v u t m w ho).elim

end Consensus.Goldilocks.Dynasty.Simulation
