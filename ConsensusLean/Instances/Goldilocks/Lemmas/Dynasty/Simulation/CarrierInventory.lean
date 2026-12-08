module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierShape
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.PublicationInventory
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.View
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EngineQueue
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierPending
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierRelease

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Both parts of the publisher inventory are threaded through the same actual
node, so a ready queue is never paired with another prefix's holdings. -/
def ForwardInventory
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :
        Prop :=
  WrappersAccounted (sp := S.params (pubOf E) hn)
      (fun c => c ∈ nd.seen.flatMap Model.Obj.parts) (nd.st.1 hn).envelope ∧
    PendingReady nd.seen (pendingWrappers (nd.st.1 hn).envelope)

omit [DecidableEq V] in
theorem forwardInventory_iff
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :
    ForwardInventory S epochOf hn nd ↔
      WrappersAccounted (sp := S.params (pubOf E) hn)
          (fun c => c ∈ nd.seen.flatMap Model.Obj.parts) (nd.st.1 hn).envelope ∧
        PendingReady nd.seen (pendingWrappers (nd.st.1 hn).envelope) := by rfl

omit [DecidableEq V] in
/-- All selected and unselected native duties preserve forwarding inventory. -/
theorem duty_forwardInventory (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (hk : (nd.st.1 hn).envelope.self = rho.ownKey v)
    (hq : ForwardQueueCanonical (nd.st.1 hn).envelope)
    (h : ForwardInventory S epochOf hn nd) :
    ForwardInventory S epochOf hn (rho.dutyStep v nd d).1 := by
  rw [forwardInventory_iff] at h ⊢
  cases d with
  | poll t =>
    by_cases hsel : rho.ownKey v ∈ rho.sel .poll
    · apply dutyStep_poll_forwardInventory S epochOf rho hn v nd t hsel hk h.1 h.2
      simpa only [hk] using pending_forwardQueueCanonical (nd.st.1 hn).envelope hq
    · unfold Model.Run.dutyStep
      rw (config := { transparency := .default }) [ite_eq_right hsel]
      exact h
  | act s k =>
    unfold Model.Run.dutyStep
    split
    · exact release_forwardInventory S epochOf rho hn _ _ _ h.1 h.2
        (candidate_canonical S epochOf rho hn v nd (.act s k))
    · exact h
  | propose s hs =>
    unfold Model.Run.dutyStep
    split
    · apply release_forwardInventory S epochOf rho hn
      · dsimp only [protoOf, compiled, compile, withMempool,
          Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
          Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        exact (propose_forwardInventory (sp := S.params (pubOf E) hn)
          nd.seen (nd.st.1 hn) _ _ s h.1 h.2).1
      · dsimp only [protoOf, compiled, compile, withMempool,
          Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
          Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        exact (propose_forwardInventory (sp := S.params (pubOf E) hn)
          nd.seen (nd.st.1 hn) _ _ s h.1 h.2).2
      · exact candidate_canonical S epochOf rho hn v nd (.propose s hs)
    · exact h
  | pollPropose t =>
    unfold Model.Run.dutyStep
    split
    · apply release_forwardInventory S epochOf rho hn
      · dsimp only [protoOf, compiled, compile, withMempool,
          Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
          Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        change WrappersAccounted (sp := S.params (pubOf E) hn)
          (fun c => c ∈ nd.seen.flatMap Model.Obj.parts)
          { (NodeAsChainShape.nodeTick (AsChainShape.adapter
              (S.sign (pubOf E)) (S.release (pubOf E))) (nd.st.1 hn)).envelope with
            ticked := true }
        rw [wrappersAccounted_iff, pendingWrappers_eq]
        have hi := (nodeTick_forwardInventory (sp := S.params (pubOf E) hn)
          nd.seen (nd.st.1 hn) (S.sign (pubOf E)) (S.release (pubOf E)) h.1 h.2).1
        rw [wrappersAccounted_iff, pendingWrappers_eq] at hi
        exact hi
      · dsimp only [protoOf, compiled, compile, withMempool,
          Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
          Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        simpa only [pendingWrappers_eq, AsChainShape.nodeOps] using
          (nodeTick_forwardInventory (sp := S.params (pubOf E) hn) nd.seen (nd.st.1 hn)
            (S.sign (pubOf E)) (S.release (pubOf E)) h.1 h.2).2
      · exact candidate_canonical S epochOf rho hn v nd (.pollPropose t)
    · exact h

omit [DecidableEq V] in
theorem duties_forwardQueueCanonical (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        ds
    (h : ForwardQueueCanonical (nd.st.1 hn).envelope) :
    ForwardQueueCanonical ((rho.runDuties v nd ds).1.st.1 hn).envelope := by
  apply rho.runDuties_invariant
    (fun st => ForwardQueueCanonical (st.1 hn).envelope) v ds nd
  · intro st d _ hi
    cases d with
    | act s k => exact hi
    | propose s hs =>
      dsimp only [protoOf, compiled, compile, withMempool,
        Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
        Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      exact propose_forwardQueueCanonical _ _ _ s hi
    | pollPropose t =>
      dsimp only [protoOf, compiled, compile, withMempool,
        Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
        Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      simpa only [forwardQueueCanonical_iff, AsChainShape.nodeOps] using
        nodeTick_forwardQueueCanonical (st.1 hn) (S.sign (pubOf E)) (S.release (pubOf E)) hi
    | poll t =>
      dsimp only [protoOf, compiled, compile,
        Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
        Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      exact pollBatch_forwardQueueCanonical _ _ (t : Time)
  · intro st o hs _ hi
    exact recordOwn_forwardQueueCanonical (st.1 hn) o hs hi
  · exact h

omit [DecidableEq V] in
/-- Intermediate holdings and queue shape follow the actual duty fold. -/
theorem duties_forwardInventory (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        ds
    (hk : (nd.st.1 hn).envelope.self = rho.ownKey v)
    (hq : ForwardQueueCanonical (nd.st.1 hn).envelope)
    (h : ForwardInventory S epochOf hn nd) :
    ForwardInventory S epochOf hn (rho.runDuties v nd ds).1 := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    rw [rho.runDuties_cons]
    apply ih
    · have he := duties_self S epochOf rho hn v nd [d]
      simpa only [rho.runDuties_cons, rho.runDuties_nil] using he.trans hk
    · have he := duties_forwardQueueCanonical S epochOf rho hn v nd [d] hq
      simpa only [rho.runDuties_cons, rho.runDuties_nil] using he
    · exact duty_forwardInventory S epochOf rho hn v nd d hk hq h

omit [DecidableEq V] in
private theorem gossip_forwardInventory (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        t
    (h : ForwardInventory S epochOf hn nd) :
    ForwardInventory S epochOf hn (Model.releaseAll _ rho.hash (rho.ownKey v) nd
      (Model.gossipCandidates _ nd.st t)).1 := by
  rw [forwardInventory_iff] at h ⊢
  apply release_forwardInventory S epochOf rho hn _ nd _ h.1 h.2
  intro o ho
  obtain ⟨mc, _, rfl⟩ := Model.mem_gossipCandidates.mp ho
  rw (config := { transparency := .default }) [canonicalOwn_iff]
  intro k s hd cs he
  cases he

omit [DecidableEq V] in
theorem tick_forwardInventory (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        t
    (hk : (nd.st.1 hn).envelope.self = rho.ownKey v)
    (hq : ForwardQueueCanonical (nd.st.1 hn).envelope)
    (h : ForwardInventory S epochOf hn nd) :
    ForwardInventory S epochOf hn (rho.tick nd v t).1 := by
  let start : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock nd.st t
      (Model.mempool rho.inbox v t), nd.seen⟩
  have hi : ForwardInventory S epochOf hn start := by
    rw [forwardInventory_iff] at h ⊢
    rw [wrappersAccounted_iff, pendingWrappers_eq] at h ⊢
    exact h
  have hq' : ForwardQueueCanonical (start.st.1 hn).envelope := by
    rw [forwardQueueCanonical_iff] at hq ⊢
    exact hq
  unfold Model.Run.tick
  split
  · apply gossip_forwardInventory S epochOf rho hn v
    exact duties_forwardInventory S epochOf rho hn v start _ hk hq' hi
  · exact hi

omit [DecidableEq V] in
theorem deliver_forwardInventory (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        o t
    (hk : (nd.st.1 hn).envelope.self = rho.ownKey v)
    (hq : ForwardQueueCanonical (nd.st.1 hn).envelope)
    (h : ForwardInventory S epochOf hn nd) :
    ForwardInventory S epochOf hn (rho.deliver nd v o t).1 := by
  unfold Model.Run.deliver
  apply gossip_forwardInventory S epochOf rho hn v
  apply duties_forwardInventory S epochOf rho hn v
  · exact (congrArg Prod.fst (process_identity (nd.st.1 hn) o _)).trans hk
  · exact process_forwardQueueCanonical (nd.st.1 hn) o _ hq
  · rw [forwardInventory_iff] at h ⊢
    have hm : ∀ c ∈ nd.seen.flatMap Model.Obj.parts,
        c ∈ (nd.seen ++ [o]).flatMap Model.Obj.parts := by
      intro c hc
      rw [List.flatMap_append]
      exact List.mem_append_left _ hc
    apply process_forwardInventory (sp := S.params (pubOf E) hn)
      (nd.seen ++ [o]) (nd.st.1 hn) _ o
    · rw [wrappersAccounted_iff] at h ⊢
      intro root c hw
      exact (h.1 root c hw).imp (hm c) id
    · exact pendingReady_mono hm h.2
    · intro c hc
      exact List.mem_flatMap.mpr
        ⟨o, List.mem_append_right _ (List.mem_singleton_self _), hc⟩

/-- Durable wrapper accounting and ordered readiness hold at every actual
engine cut, independently of honesty, validity, synchrony and collisions. -/
theorem engine_forwardInventory (v : V) (i : Nat) :
    ForwardInventory S epochOf hn (rho.stateBefore i v) := by
  induction i with
  | zero =>
    rw [forwardInventory_iff, wrappersAccounted_iff, pendingWrappers_eq]
    constructor
    · intro root o ho
      change none = some o at ho
      cases ho
    · apply (pendingReady_iff _ []).mpr
      intro k o ho
      simp only [List.getElem?_nil] at ho
      cases ho
  | succ i ih =>
    cases he : rho.events[i]? with
    | none =>
      simpa only [Model.Run.stateBefore, List.take_add_one, he,
        Option.toList_none, List.append_nil] using ih
    | some ev =>
      rw [rho.stateBefore_succ he]
      cases ev with
      | tick u t =>
        by_cases huv : u = v
        · subst u
          simpa only [Model.Run.step, Function.update_self] using
            tick_forwardInventory S epochOf rho hn v _ t (self_eq_ownKey S epochOf rho hn v i)
              (stateAt_forwardQueueCanonical S epochOf rho hn v i) ih
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
      | deliver u o t =>
        by_cases huv : u = v
        · subst u
          simpa only [Model.Run.step, Function.update_self] using
            deliver_forwardInventory S epochOf rho hn v _ o t (self_eq_ownKey S epochOf rho hn v i)
              (stateAt_forwardQueueCanonical S epochOf rho hn v i) ih
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
      | restart u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          rw [forwardInventory_iff] at ih ⊢
          change WrappersAccounted (sp := S.params (pubOf E) hn)
              (fun c => c ∈ (rho.stateBefore i v).seen.flatMap Model.Obj.parts)
              (NodeAsChainShape.restore (AsChainShape.adapter
                (S.sign (pubOf E)) (S.release (pubOf E))) (rho.ownKey v)
                ((rho.stateBefore i v).st.1 hn) t).envelope ∧
            PendingReady (rho.stateBefore i v).seen (pendingWrappers
              (NodeAsChainShape.restore (AsChainShape.adapter
                (S.sign (pubOf E)) (S.release (pubOf E))) (rho.ownKey v)
                ((rho.stateBefore i v).st.1 hn) t).envelope)
          rw [wrappersAccounted_iff, pendingWrappers_eq] at ih ⊢
          simpa only [NodeAsChainShape.restore, AsChainShape.adapter, AsChainShape.apply,
            Goldilocks.AsChainShape.apply, Node.restart, Node.acCall,
            List.foldl_cons, List.foldl_nil, self_eq_ownKey S epochOf rho hn v i] using ih
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih

/-- Every pending carrier after receipt processing is released by the same
delivery event, including carriers retained through later refused children. -/
theorem receipt_pending_released (hv : rho.ExecutionValid) (v : V) (i : Nat)
    (o : Wire (Fintype.card V) S.vote) (t : Time)
    (he : rho.events[i]? = some (.deliver v o t))
    (c : Wire (Fintype.card V) S.vote)
    (hc : c ∈ pendingWrappers (AsChainShape.process (stateAt S epochOf rho hn v i) o
      (Model.digests rho.hash o)).envelope) : c ∈ rho.releasesAt i := by
  let nd := rho.stateBefore i v
  let processed : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process nd.st o
      (Model.digests rho.hash o),
      List.append (α := Wire (Fintype.card V) S.vote) nd.seen [o]⟩
  have hi := (forwardInventory_iff S epochOf hn nd).mp
      (engine_forwardInventory S epochOf rho hn v i)
  have hm : ∀ (c : Wire (Fintype.card V) S.vote), c ∈ nd.seen.flatMap Model.Obj.parts →
      c ∈ (List.append (α := Wire (Fintype.card V) S.vote) nd.seen [o]).flatMap
        Model.Obj.parts := by
    intro c hc
    rw (config := { transparency := .default }) [List.flatMap_append]
    exact List.mem_append_left _ hc
  have hp : ForwardInventory S epochOf hn processed := by
    rw [forwardInventory_iff]
    apply process_forwardInventory (sp := S.params (pubOf E) hn)
      (List.append (α := Wire (Fintype.card V) S.vote) nd.seen [o]) (nd.st.1 hn) _ o
    · rw [wrappersAccounted_iff] at hi ⊢
      intro root c hw
      exact (hi.1 root c hw).imp (hm c) id
    · exact pendingReady_mono hm hi.2
    · intro c hc
      exact List.mem_flatMap.mpr
        ⟨o, List.mem_append_right _ (List.mem_singleton_self _), hc⟩
  have hshape := process_forwardQueueCanonical (nd.st.1 hn) o (Model.digests rho.hash o)
    (stateAt_forwardQueueCanonical S epochOf rho hn v i)
  have hkey : (processed.st.1 hn).envelope.self = rho.ownKey v :=
    (congrArg Prod.fst (process_identity (nd.st.1 hn) o _)).trans
      (self_eq_ownKey S epochOf rho hn v i)
  have hrel := dutyStep_poll_pending S epochOf rho hn v processed t.toNat
    (engine_poll_selected S epochOf rho hv v) hkey
    ((forwardInventory_iff S epochOf hn processed).mp hp).2
    (by
      have hs : ForwardQueueCanonical (processed.st.1 hn).envelope := hshape
      have hp := pending_forwardQueueCanonical (processed.st.1 hn).envelope hs
      rw [hkey] at hp
      exact hp) c hc
  rw [Model.Run.releasesAt, he]
  dsimp only
  unfold Model.Run.deliver
  rw (config := { transparency := .default })
    [show (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).deliverDuties t =
    [.poll t.toNat] from Goldilocks.Simulation.deliverDuties_eq S t
      (hv.in_horizon _ (List.mem_of_getElem? he)).1]
  dsimp only
  apply List.mem_append_left
  rw (config := { transparency := .default })
    [rho.runDuties_cons, rho.runDuties_nil, List.append_nil]
  exact hrel

/-- Successful recursive receipt admission is forwarded by the same delivery
event, with the exact native acceptance clock. -/
theorem receipt_acceptance_released (hv : rho.ExecutionValid) (v : V) (i : Nat)
    (o : Wire (Fintype.card V) S.vote) (t : Time)
    (he : rho.events[i]? = some (.deliver v o t))
    (B : Blk (S.params (pubOf E) hn))
    (hc : .fg (.block B true) ∈ visitCuts (stateAt S epochOf rho hn v i).envelope.voteIO
      (Model.digests rho.hash o) (stateAt S epochOf rho hn v i) o) :
    ∃ p : Option (Wire (Fintype.card V) S.vote),
      forwardObj (S.params (pubOf E) hn) (rho.ownKey v)
        (stateAt S epochOf rho hn v i).envelope.now p B ∈ rho.releasesAt i := by
  obtain ⟨p, hp⟩ := visitCuts_acceptance_pending _ _ _ o B
    (stateAt_wrappersCover S epochOf rho hn v i) hc
  refine ⟨p, receipt_pending_released S epochOf rho hn hv v i o t he _ ?_⟩
  rw [pendingWrappers_eq]
  have hkey := (congrArg Prod.fst
    (process_identity (stateAt S epochOf rho hn v i) o (Model.digests rho.hash o))).trans
      (self_eq_ownKey S epochOf rho hn v i)
  dsimp only [Prod.fst] at hkey
  rw [hkey]
  exact List.mem_map.mpr ⟨_, hp, rfl⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
