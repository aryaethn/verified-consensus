module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierAccounting
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ForwardingInvariant

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape Goldilocks.Simulation

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Native admission uses the shared acceptance fold, so each queued carrier
has exactly an optional parent wrapper followed by its canonical child. -/
theorem apply_forwardQueueCanonical (st : AsChainShape.State sp R binding) origin r
    (h : ForwardQueueCanonical st.envelope) :
    ForwardQueueCanonical (AsChainShape.apply st origin r).envelope := by
  rw [forwardQueueCanonical_iff] at h ⊢
  intro q hq
  rcases apply_forward_origin st.envelope origin
      (⟨r.1.fg.toStore, r.1.ac, r.1.record⟩, r.2) q hq with hq | ⟨B, p, _, he⟩
  · exact h q hq
  · exact ⟨p, B, congrArg Prod.snd he⟩

theorem processOne_forwardQueueCanonical (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o
    (h : ForwardQueueCanonical st.envelope) :
    ForwardQueueCanonical (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  have relay (e : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      ForwardQueueCanonical (relayIf e c o) ↔ ForwardQueueCanonical e := by
    unfold relayIf
    split <;> simp only [forwardQueueCanonical_iff]
  unfold NodeAsChainShape.processOne
  split
  · dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [relay]
    exact apply_forwardQueueCanonical _ _ _ h
  · exact apply_forwardQueueCanonical _ _ _ h
  · dsimp only [AsChainShape.adapter]
    rw [relay]
    exact apply_forwardQueueCanonical _ _ _ h
  · exact h

mutual
theorem visit_forwardQueueCanonical (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (h : ForwardQueueCanonical st.envelope) :
    ForwardQueueCanonical (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_forwardQueueCanonical io hs st _ h
    · exact visitList_forwardQueueCanonical io hs _ cs
        (processOne_forwardQueueCanonical io hs st _ h)

theorem visitList_forwardQueueCanonical (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding))
    (h : ForwardQueueCanonical st.envelope) :
    ForwardQueueCanonical (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact visitList_forwardQueueCanonical io hs _ os (visit_forwardQueueCanonical io hs st o h)
end

theorem process_forwardQueueCanonical (st : AsChainShape.State sp R binding) o hs
    (h : ForwardQueueCanonical st.envelope) :
    ForwardQueueCanonical (AsChainShape.process st o hs).envelope :=
  visit_forwardQueueCanonical _ hs st o h

theorem recordOwn_forwardQueueCanonical (st : AsChainShape.State sp R binding) o hs
    (h : ForwardQueueCanonical st.envelope) :
    ForwardQueueCanonical (AsChainShape.recordOwn st o hs).envelope := by
  classical
  unfold AsChainShape.recordOwn
  split
  · simpa only [forwardQueueCanonical_iff] using h
  · unfold NodeAsChainShape.recordBlock
    split
    · exact apply_forwardQueueCanonical _ _ _ h
    · exact h
  · exact h

theorem nodeTick_forwardQueueCanonical (st : AsChainShape.State sp R binding) sign release
    (h : ForwardQueueCanonical st.envelope) :
    ForwardQueueCanonical (NodeAsChainShape.nodeTick
      (AsChainShape.adapter sign release) st).envelope := by
  classical
  unfold NodeAsChainShape.nodeTick
  split
  · simpa only [forwardQueueCanonical_iff, Node.acCall, AsChainShape.apply,
      AsChainShape.adapter, AsChainShape.State.node,
      Goldilocks.AsChainShape.apply, List.foldl_cons, List.foldl_nil] using h
  · exact h

theorem propose_forwardQueueCanonical (st : AsChainShape.State sp R binding) sign release s
    (h : ForwardQueueCanonical st.envelope) :
    ForwardQueueCanonical (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st s).1.envelope := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> simpa only [forwardQueueCanonical_iff,
    AsChainShape.adapter, AsChainShape.State.setNode] using h

theorem pollBatch_forwardQueueCanonical (st : AsChainShape.State sp R binding) release t :
    ForwardQueueCanonical (AsChainShape.pollBatch release st t).1.envelope := by
  rw [forwardQueueCanonical_iff, (pollBatch_wrappers _ _ _).2]
  exact fun q h => False.elim (List.not_mem_nil h)

theorem pending_forwardQueueCanonical (st : Goldilocks.AsChainShape.State sp binding)
    (h : ForwardQueueCanonical st) :
    ∀ o ∈ pendingWrappers st, ∃ t p B, o = forwardObj sp st.self t p B := by
  rw [forwardQueueCanonical_iff] at h
  intro o ho
  rw [pendingWrappers_eq] at ho
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho
  obtain ⟨p, B, he⟩ := h q hq
  exact ⟨q.1, p, B, by simp only [he, forwardObj]⟩

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private abbrev QueueShaped
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) :=
  ForwardQueueCanonical (st.1 hn).envelope

omit [DecidableEq V] in
private theorem act_queueShaped
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : QueueShaped S epochOf hn st) :
    QueueShaped S epochOf hn
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
            d).1 := by
  cases d with
  | propose s hs =>
    dsimp only [QueueShaped, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact propose_forwardQueueCanonical _ _ _ s h
  | act s k => exact h
  | pollPropose t =>
    dsimp only [QueueShaped, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    simpa only [forwardQueueCanonical_iff, AsChainShape.nodeOps] using
      nodeTick_forwardQueueCanonical (st.1 hn) (S.sign (pubOf E)) (S.release (pubOf E)) h
  | poll t =>
    dsimp only [QueueShaped, protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact pollBatch_forwardQueueCanonical _ _ (t : Time)

/-- Every actual event preserves canonical carrier shape, without assumptions
about successful publication, execution validity or honest participants. -/
theorem step_forwardQueueCanonical
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E))
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object) (v :
            V)
    (h : ForwardQueueCanonical ((w v).st.1 hn).envelope) :
    ForwardQueueCanonical ((rho.step w e v).st.1 hn).envelope := by
  have hr : ∀ st o hs, QueueShaped S epochOf hn st → QueueShaped S epochOf hn
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn st o
          hs) :=
          by
    intro st o hs h
    exact recordOwn_forwardQueueCanonical (st.1 hn) o hs h
  cases e with
  | tick u t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      exact rho.tick_invariant (QueueShaped S epochOf hn) _ _ _
        (fun st d _ h => act_queueShaped S epochOf hn st d h)
        (fun st o hs _ h => hr st o hs h)
        (by
          change ForwardQueueCanonical
            { ((w u).st.1 hn).envelope with now := t, ticked := false }
          simpa only [forwardQueueCanonical_iff] using h)
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using h
  | deliver u o t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      exact rho.deliver_invariant (QueueShaped S epochOf hn) _ _ _ _
        (fun st d _ h => act_queueShaped S epochOf hn st d h)
        (fun st o hs _ h => hr st o hs h)
        (process_forwardQueueCanonical ((w u).st.1 hn) _ _ h)
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using h
  | restart u t =>
    by_cases he : u = v
    · subst v
      simp only [Model.Run.step, Function.update_self]
      change ForwardQueueCanonical
        (NodeAsChainShape.restore (AsChainShape.adapter (S.sign (pubOf E))
          (S.release (pubOf E))) (rho.ownKey u) ((w u).st.1 hn) t).envelope
      simpa only [forwardQueueCanonical_iff, NodeAsChainShape.restore,
        AsChainShape.adapter, AsChainShape.apply, Goldilocks.AsChainShape.apply,
        List.foldl_cons, List.foldl_nil, Node.restart, Node.acCall] using h
    · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm he)] using h

/-- Native engine queues always contain canonical parent/child payloads. -/
theorem stateAt_forwardQueueCanonical (v : V) (i : Nat) :
    ForwardQueueCanonical (stateAt S epochOf rho hn v i).envelope := by
  have init : ∀ v, ForwardQueueCanonical ((rho.initWorld v).st.1 hn).envelope := by
    intro v
    rw [forwardQueueCanonical_iff]
    exact fun q h => False.elim (List.not_mem_nil h)
  have fold : ∀ (es : List (Model.Event V
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object))
      (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
          E)),
      (∀ v, ForwardQueueCanonical ((w v).st.1 hn).envelope) →
      ∀ v, ForwardQueueCanonical (((es.foldl rho.step w) v).st.1 hn).envelope := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih =>
      exact fun w h => ih _ (fun v => step_forwardQueueCanonical S epochOf rho hn w e v (h v))
  exact fold (rho.events.take i) rho.initWorld init v

end Consensus.Goldilocks.Dynasty.Simulation

end
