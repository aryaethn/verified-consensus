module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedActions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDelivery
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedHistory
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFGActions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFGDelivery
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEnvelope
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Native cuts from one protocol action, before its candidates are released. -/
noncomputable def actCuts
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    List (Cut (goldilocksNode (S.params (pubOf E) hn))) :=
  match d with
  | .propose _ _ => proposalCuts (st.1 hn)
  | .act _ _ => []
  | .pollPropose _ => tickCuts (st.1 hn)
  | .poll _ => pollCuts (S.release (pubOf E)) (st.1 hn)

omit [DecidableEq V] in
theorem actCuts_propose
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (s hs) : actCuts S epochOf hn st (.propose s hs) = proposalCuts (st.1 hn) := by rfl

omit [DecidableEq V] in
theorem actCuts_act
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (s k) : actCuts S epochOf hn st (.act s k) = [] := by rfl

omit [DecidableEq V] in
theorem actCuts_pollPropose
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (t) : actCuts S epochOf hn st (.pollPropose t) = tickCuts (st.1 hn) := by rfl

omit [DecidableEq V] in
theorem actCuts_poll
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (t) : actCuts S epochOf hn st (.poll t) = pollCuts (S.release (pubOf E)) (st.1 hn) := by rfl

omit [DecidableEq V] in
theorem foldl_actCuts
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    (actCuts S epochOf hn st d).foldl
      (Node.cutPost AsChainShape.encodeAC (st.1 hn).envelope.self (st.1 hn).envelope.now)
      (st.1 hn).node =
      (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st d).1.1
          hn).node := by
  cases d with
  | act s k => rfl
  | propose s hs =>
    dsimp only [actCuts, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact foldl_proposalCuts (st.1 hn) (S.sign (pubOf E)) (S.release (pubOf E)) s
  | pollPropose t =>
    dsimp only [actCuts, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact foldl_tickCuts (st.1 hn) (S.sign (pubOf E)) (S.release (pubOf E))
  | poll t =>
    dsimp only [actCuts, protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact foldl_pollCuts (S.release (pubOf E)) (st.1 hn) (t : Time)

/-- Own publications contribute cuts only when the engine actually admits them. -/
noncomputable def releaseCuts (k : Model.Key (pubOf E)) :
    Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) →
    List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object →
    List (Cut (goldilocksNode (S.params (pubOf E) hn)))
  | _, [] => []
  | nd, c :: cs =>
      let pr := protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E
      if Model.releasable nd.seen c && pr.dependencies.ready (Model.closure nd.seen) c then
        let hs := Model.digests rho.hash c
        recordOwnCuts (nd.st.1 hn) c hs ++
          releaseCuts k ⟨pr.recordOwn nd.st c hs, nd.seen ++ [c]⟩ cs
      else releaseCuts k nd cs

omit [DecidableEq V] in
theorem releaseCuts_nil (k : Model.Key (pubOf E))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :
    releaseCuts S epochOf rho hn k nd [] = [] := by rfl

omit [DecidableEq V] in
theorem releaseCuts_cons (k : Model.Key (pubOf E))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (c : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
        (cs) :
    releaseCuts S epochOf rho hn k nd (c :: cs) =
      if Model.releasable nd.seen c &&
          (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
              E).dependencies.ready
            (Model.closure nd.seen) c then
        recordOwnCuts (nd.st.1 hn) c (Model.digests rho.hash c) ++
          releaseCuts S epochOf rho hn k
            ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
                nd.st
                c
              (Model.digests rho.hash c), nd.seen ++ [c]⟩ cs
      else releaseCuts S epochOf rho hn k nd cs := by rfl

omit [DecidableEq V] in
theorem foldl_releaseCuts (k : Model.Key (pubOf E))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (cs : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Object) :
    (releaseCuts S epochOf rho hn k nd cs).foldl
      (Node.cutPost AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now)
      (nd.st.1 hn).node =
      ((Model.releaseAll (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
          E)
        rho.hash k nd cs).1.st.1 hn).node := by
  induction cs generalizing nd with
  | nil => rfl
  | cons c cs ih =>
    rw [releaseCuts, Model.releaseAll]
    split
    · rw [List.foldl_append,
        foldl_recordOwnCuts (nd.st.1 hn) c (Model.digests rho.hash c)]
      have h := recordOwn_identity (nd.st.1 hn) c (Model.digests rho.hash c)
      have hk := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      dsimp only at hk ht
      have hr :
          (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
              nd.st
          c
          (Model.digests rho.hash c)).1 hn) =
          AsChainShape.recordOwn (nd.st.1 hn) c (Model.digests rho.hash c) := by rfl
      simpa only [hr, hk, ht] using ih
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
            nd.st c
          (Model.digests rho.hash c), nd.seen ++ [c]⟩
    · exact ih nd

noncomputable def dutyCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    List (Cut (goldilocksNode (S.params (pubOf E) hn))) :=
  if rho.ownKey v ∈ rho.sel
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role d) then
    let a := (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
        d
    actCuts S epochOf hn nd.st d ++
      releaseCuts S epochOf rho hn (rho.ownKey v) ⟨a.1, nd.seen⟩ (rho.signedCandidate v d a.2)
  else []

omit [DecidableEq V] in
theorem dutyCuts_eq (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    dutyCuts S epochOf rho hn v nd d =
      if rho.ownKey v ∈ rho.sel
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role d)
              then
        let a := (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
            nd.st d
        actCuts S epochOf hn nd.st d ++
          releaseCuts S epochOf rho hn (rho.ownKey v) ⟨a.1, nd.seen⟩ (rho.signedCandidate v d a.2)
      else [] := by rfl

omit [DecidableEq V] in
theorem foldl_dutyCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    (dutyCuts S epochOf rho hn v nd d).foldl
      (Node.cutPost AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now)
      (nd.st.1 hn).node = ((rho.dutyStep v nd d).1.st.1 hn).node := by
  classical
  unfold dutyCuts Model.Run.dutyStep
  split
  · rw [List.foldl_append, foldl_actCuts]
    have h := act_envelope_identity S epochOf hn nd.st d
    have hk := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    dsimp only at hk ht
    simpa only [hk, ht] using foldl_releaseCuts S epochOf rho hn (rho.ownKey v)
      ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
          d).1,
          nd.seen⟩
      (rho.signedCandidate v d
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            d).2)
  · rfl

noncomputable def dutiesCuts (v : V) :
    Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) →
    List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty →
    List (Cut (goldilocksNode (S.params (pubOf E) hn)))
  | _, [] => []
  | nd, d :: ds => dutyCuts S epochOf rho hn v nd d ++
      dutiesCuts v (rho.dutyStep v nd d).1 ds

omit [DecidableEq V] in
theorem dutiesCuts_nil (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :
    dutiesCuts S epochOf rho hn v nd [] = [] := by rfl

omit [DecidableEq V] in
theorem dutiesCuts_cons (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) (ds) :
    dutiesCuts S epochOf rho hn v nd (d :: ds) = dutyCuts S epochOf rho hn v nd d ++
      dutiesCuts S epochOf rho hn v (rho.dutyStep v nd d).1 ds := by rfl

omit [DecidableEq V] in
theorem foldl_dutiesCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    (dutiesCuts S epochOf rho hn v nd ds).foldl
      (Node.cutPost AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now)
      (nd.st.1 hn).node = ((rho.runDuties v nd ds).1.st.1 hn).node := by
  induction ds generalizing nd with
  | nil => rfl
  | cons d ds ih =>
    rw [dutiesCuts, List.foldl_append, foldl_dutyCuts, rho.runDuties_cons]
    have h := dutyStep_envelope_identity S epochOf rho hn v nd d
    have hk := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    dsimp only at hk ht
    simpa only [hk, ht] using ih (rho.dutyStep v nd d).1

omit [DecidableEq V] in
private theorem duties_identity (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    let post := (rho.runDuties v nd ds).1.st.1 hn
    (post.envelope.self, post.envelope.now) =
      ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now) := by
  induction ds generalizing nd with
  | nil => rfl
  | cons d ds ih =>
    rw [rho.runDuties_cons]
    exact (ih (rho.dutyStep v nd d).1).trans (dutyStep_envelope_identity S epochOf rho hn v nd d)

/-- Cuts of the duties followed by the engine's final gossip release. -/
noncomputable def dutiesGossipCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    List (Cut (goldilocksNode (S.params (pubOf E) hn))) :=
  let post := (rho.runDuties v nd ds).1
  dutiesCuts S epochOf rho hn v nd ds ++ releaseCuts S epochOf rho hn (rho.ownKey v) post
    (Model.gossipCandidates (protoOf (compiled
        (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
        post.st t)

omit [DecidableEq V] in
theorem dutiesGossipCuts_eq (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    dutiesGossipCuts S epochOf rho hn v t nd ds =
      let post := (rho.runDuties v nd ds).1
      dutiesCuts S epochOf rho hn v nd ds ++ releaseCuts S epochOf rho hn (rho.ownKey v) post
        (Model.gossipCandidates
            (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) post.st
                t) :=
  by rfl

omit [DecidableEq V] in
theorem foldl_dutiesGossipCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    (dutiesGossipCuts S epochOf rho hn v t nd ds).foldl
      (Node.cutPost AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now)
      (nd.st.1 hn).node =
      ((Model.releaseAll (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
          E)
        rho.hash (rho.ownKey v) (rho.runDuties v nd ds).1
        (Model.gossipCandidates
            (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
          (rho.runDuties v nd ds).1.st t)).1.st.1 hn).node := by
  rw [dutiesGossipCuts, List.foldl_append, foldl_dutiesCuts]
  have h := duties_identity S epochOf rho hn v nd ds
  have hk := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  dsimp only at hk ht
  simpa only [hk, ht] using foldl_releaseCuts S epochOf rho hn (rho.ownKey v)
    (rho.runDuties v nd ds).1 _

noncomputable def engineTickCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :
    List (Cut (goldilocksNode (S.params (pubOf E) hn))) :=
  let pr := protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E
  let clocked : Model.Node pr :=
    ⟨pr.clock nd.st t (Model.mempool rho.inbox v t), nd.seen⟩
  if E.awake v t then dutiesGossipCuts S epochOf rho hn v t clocked (pr.duties t) else []

omit [DecidableEq V] in
theorem engineTickCuts_eq (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :
    engineTickCuts S epochOf rho hn v t nd =
      if E.awake v t then
        dutiesGossipCuts S epochOf rho hn v t
          ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock nd.st
              t
            (Model.mempool rho.inbox v t), nd.seen⟩
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t)
      else [] := by rfl

omit [DecidableEq V] in
theorem foldl_engineTickCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :
    (engineTickCuts S epochOf rho hn v t nd).foldl
      (Node.cutPost AsChainShape.encodeAC (nd.st.1 hn).envelope.self t)
      (nd.st.1 hn).node = ((rho.tick nd v t).1.st.1 hn).node := by
  classical
  unfold engineTickCuts Model.Run.tick
  by_cases ha : E.awake v t = true <;> simp only [ha, ↓reduceIte]
  · exact foldl_dutiesGossipCuts S epochOf rho hn v t
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock nd.st t
        (Model.mempool rho.inbox v t), nd.seen⟩ _
  · rfl

noncomputable def engineDeliveryCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object) :
    List (Cut (goldilocksNode (S.params (pubOf E) hn))) :=
  let pr := protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E
  let hs := Model.digests rho.hash o
  visitCuts (nd.st.1 hn).envelope.voteIO hs (nd.st.1 hn) o ++
    dutiesGossipCuts S epochOf rho hn v t ⟨pr.process nd.st o hs, nd.seen ++ [o]⟩
      (pr.deliverDuties t)

omit [DecidableEq V] in
theorem engineDeliveryCuts_eq (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object) :
    engineDeliveryCuts S epochOf rho hn v t nd o =
      visitCuts (nd.st.1 hn).envelope.voteIO (Model.digests rho.hash o) (nd.st.1 hn) o ++
        dutiesGossipCuts S epochOf rho hn v t
          ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process
              nd.st o
            (Model.digests rho.hash o), nd.seen ++ [o]⟩
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
              E).deliverDuties
              t) := by rfl

omit [DecidableEq V] in
theorem foldl_engineDeliveryCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object) :
    (engineDeliveryCuts S epochOf rho hn v t nd o).foldl
      (Node.cutPost AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now)
      (nd.st.1 hn).node = ((rho.deliver nd v o t).1.st.1 hn).node := by
  rw [engineDeliveryCuts, List.foldl_append,
    foldl_processCuts (nd.st.1 hn) o (Model.digests rho.hash o)]
  have h := process_identity (nd.st.1 hn) o (Model.digests rho.hash o)
  have hk := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  dsimp only at hk ht
  have hr :
      (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process nd.st
          o
      (Model.digests rho.hash o)).1 hn) =
      AsChainShape.process (nd.st.1 hn) o (Model.digests rho.hash o) := by rfl
  simpa only [hr, hk, ht, Model.Run.deliver] using foldl_dutiesGossipCuts S epochOf rho hn v t
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process nd.st o
      (Model.digests rho.hash o), nd.seen ++ [o]⟩ _

/-- Native per-event micro-cuts of a fixed engine node. -/
noncomputable def engineEventCuts (v : V)
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :
    Model.Event V (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Object →
      List (Cut (goldilocksNode (S.params (pubOf E) hn)))
  | .tick u t => if u = v then engineTickCuts S epochOf rho hn v t (w v) else []
  | .deliver u o t => if u = v then engineDeliveryCuts S epochOf rho hn v t (w v) o else []
  | .restart u t => if u = v then restartCuts ((w v).st.1 hn) (rho.ownKey v) t else []

theorem engineEventCuts_tick (v u : V) (t : Time)
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :
    engineEventCuts S epochOf rho hn v w (.tick u t) =
      if u = v then engineTickCuts S epochOf rho hn v t (w v) else [] := by rfl

theorem engineEventCuts_deliver (v u : V) (t : Time)
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E))
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object) :
    engineEventCuts S epochOf rho hn v w (.deliver u o t) =
      if u = v then engineDeliveryCuts S epochOf rho hn v t (w v) o else [] := by rfl

theorem engineEventCuts_restart (v u : V) (t : Time)
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :
    engineEventCuts S epochOf rho hn v w (.restart u t) =
      if u = v then restartCuts ((w v).st.1 hn) (rho.ownKey v) t else [] := by rfl

/-- A tick or restart supplies a new cut clock; receipt processing uses the stored clock. -/
def engineEventClock (v : V)
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :
    Model.Event V (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Object →
        Time
  | .tick u t | .restart u t => if u = v then t else ((w v).st.1 hn).envelope.now
  | .deliver _ _ _ => ((w v).st.1 hn).envelope.now

theorem engineEventClock_tick (v u : V) (t : Time)
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :
    engineEventClock S epochOf hn v w (.tick u t) =
      if u = v then t else ((w v).st.1 hn).envelope.now := by rfl

theorem engineEventClock_deliver (v u : V) (t : Time)
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E))
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object) :
    engineEventClock S epochOf hn v w (.deliver u o t) =
      ((w v).st.1 hn).envelope.now := by rfl

theorem engineEventClock_restart (v u : V) (t : Time)
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :
    engineEventClock S epochOf hn v w (.restart u t) =
      if u = v then t else ((w v).st.1 hn).envelope.now := by rfl

theorem foldl_engineEventCuts (v : V)
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E))
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (hkey : ((w v).st.1 hn).envelope.self = rho.ownKey v) :
    (engineEventCuts S epochOf rho hn v w e).foldl
      (Node.cutPost AsChainShape.encodeAC (rho.ownKey v) (engineEventClock S epochOf hn v w e))
      ((w v).st.1 hn).node = ((rho.step w e v).st.1 hn).node := by
  cases e with
  | tick u t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts, engineEventClock,
        Model.Run.step, Function.update_self]
      rw [← hkey]
      exact foldl_engineTickCuts S epochOf rho hn v t (w v)
    · simp only [engineEventCuts, engineEventClock, he, ite_false,
        List.foldl_nil, Model.Run.step, Function.update_of_ne (Ne.symm he)]
  | deliver u o t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts, engineEventClock,
        Model.Run.step, Function.update_self]
      rw [← hkey]
      exact foldl_engineDeliveryCuts S epochOf rho hn v t (w v) o
    · simp only [engineEventCuts, engineEventClock, he, ite_false,
        List.foldl_nil, Model.Run.step, Function.update_of_ne (Ne.symm he)]
  | restart u t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts, engineEventClock,
        Model.Run.step, Function.update_self]
      exact foldl_restartCuts ((w v).st.1 hn) _ _ (rho.ownKey v) t
    · simp only [engineEventCuts, engineEventClock, he, ite_false,
        List.foldl_nil, Model.Run.step, Function.update_of_ne (Ne.symm he)]

/-- The native timed micro-history, grouped by engine events. The clock on every
cut is the actual handler clock, which need not be the delivery event's time. -/
noncomputable def timedCutsAt (v : V) (i : Nat) :
    List (Time × Cut (goldilocksNode (S.params (pubOf E) hn))) :=
  match rho.events[i]? with
  | none => []
  | some e => (engineEventCuts S epochOf rho hn v (rho.stateBefore i) e).map
      fun c => (engineEventClock S epochOf hn v (rho.stateBefore i) e, c)

theorem timedCutsAt_eq (v : V) {i : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) :
    timedCutsAt S epochOf rho hn v i =
      (engineEventCuts S epochOf rho hn v (rho.stateBefore i) e).map
        (fun c => (engineEventClock S epochOf hn v (rho.stateBefore i) e, c)) := by
  simp only [timedCutsAt, he]

theorem timedCutsAt_tick (v : V) (i : Nat) (t : Time)
    (he : rho.events[i]? = some (.tick v t)) :
    timedCutsAt S epochOf rho hn v i =
      (engineTickCuts S epochOf rho hn v t (rho.stateBefore i v)).map (fun c => (t, c)) := by
  simp only [timedCutsAt, he, engineEventCuts, engineEventClock, ite_true]

theorem timedCutsAt_deliver (v : V) (i : Nat) (t : Time)
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (he : rho.events[i]? = some (.deliver v o t)) :
    timedCutsAt S epochOf rho hn v i =
      (visitCuts (stateAt S epochOf rho hn v i).envelope.voteIO (Model.digests rho.hash o)
          (stateAt S epochOf rho hn v i) o ++
        dutiesGossipCuts S epochOf rho hn v t
          ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process
            (rho.stateBefore i v).st o (Model.digests rho.hash o),
            (rho.stateBefore i v).seen ++ [o]⟩
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
              E).deliverDuties
              t)).map
        (fun c => ((stateAt S epochOf rho hn v i).envelope.now, c)) := by
  simp only [timedCutsAt, he, engineEventCuts, engineEventClock, ite_true,
    engineDeliveryCuts_eq]

theorem timedCutsAt_restart (v : V) (i : Nat) (t : Time)
    (he : rho.events[i]? = some (.restart v t)) :
    timedCutsAt S epochOf rho hn v i =
      (restartCuts (stateAt S epochOf rho hn v i) (rho.ownKey v) t).map (fun c => (t, c)) := by
  simp only [timedCutsAt, he, engineEventCuts, engineEventClock, ite_true]

theorem timedCutsAt_other (v u : V) (i : Nat)
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (he : rho.events[i]? = some e) (hnode : e.node = u) (hne : u ≠ v) :
    timedCutsAt S epochOf rho hn v i = [] := by
  cases e <;> simp only [Model.Event.node] at hnode <;> subst u <;>
    simp only [timedCutsAt, he, engineEventCuts, ite_eq_right hne, List.map_nil]

noncomputable def timedNativeState (v : V) : Nat →
    NodeState (goldilocksNode (S.params (pubOf E) hn)) (canonicalRegistry (Fintype.card V) epochOf)
  | 0 => (stateAt S epochOf rho hn v 0).node
  | i + 1 => (timedCutsAt S epochOf rho hn v i).foldl
      (fun st tc => Node.cutPost AsChainShape.encodeAC (rho.ownKey v) tc.1 st tc.2)
      (timedNativeState v i)

theorem timedCutsAt_none (v : V) {i : Nat} (he : rho.events[i]? = none) :
    timedCutsAt S epochOf rho hn v i = [] := by
  simp only [timedCutsAt, he]

/-- Full dynasty state agreement after replaying actual timed micro-cuts. -/
theorem timedNativeState_eq (v : V) (i : Nat) :
    timedNativeState S epochOf rho hn v i = (stateAt S epochOf rho hn v i).node := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [timedNativeState, ih, timedCutsAt]
    cases he : rho.events[i]? with
    | none =>
      simp only [List.foldl_nil]
      simp only [stateAt, Model.Run.stateBefore, List.take_add_one, he,
        Option.toList_none, List.append_nil]
    | some e =>
      rw [List.foldl_map]
      have h := foldl_engineEventCuts S epochOf rho hn v (rho.stateBefore i) e
        (self_eq_ownKey S epochOf rho hn v i)
      unfold stateAt
      rw [rho.stateBefore_succ he]
      exact h

/-- Valid receipt processing uses the event's time, because its local tick came first. -/
theorem engineEventClock_eq (hv : rho.ExecutionValid) {v : V} {i : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) (hev : e.node = v) :
    engineEventClock S epochOf hn v (rho.stateBefore i) e = e.time := by
  cases e with
  | tick u t =>
    simp only [Model.Event.node] at hev
    subst u
    simp only [engineEventClock, ite_true, Model.Event.time]
  | restart u t =>
    simp only [Model.Event.node] at hev
    subst u
    simp only [engineEventClock, ite_true, Model.Event.time]
  | deliver u o t =>
    simp only [Model.Event.node] at hev
    subst u
    change (stateAt S epochOf rho hn v i).envelope.now = t
    rw [now_eq_lastClock]
    exact lastClock_of_deliver S epochOf rho hv v he

theorem timedCutsAt_clock (hv : rho.ExecutionValid) {v : V} {i : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) (hev : e.node = v)
    {tc : Time × Cut (goldilocksNode (S.params (pubOf E) hn))}
    (htc : tc ∈ timedCutsAt S epochOf rho hn v i) : tc.1 = e.time := by
  rw [timedCutsAt, he] at htc
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp htc
  exact engineEventClock_eq S epochOf rho hn hv he hev

/-- AC-only replay retains actual frames and skips registry-sensitive FG writes. -/
noncomputable def timedACPost (self : Fin (S.params (pubOf E) hn).n)
    (ac : AC.ACState (S.params (pubOf E) hn).n)
    (tc : Time × Cut (goldilocksNode (S.params (pubOf E) hn))) :
    AC.ACState (S.params (pubOf E) hn).n :=
  match tc.2 with
  | .ac l => ((goldilocksNode (S.params (pubOf E) hn)).step self ac l.frame tc.1 l.call).1
  | .fg _ => ac

omit [DecidableEq V] in
theorem foldl_timedACPost
    (self : Fin (S.params (pubOf E) hn).n)
    (st : NodeState (goldilocksNode (S.params (pubOf E) hn))
      (canonicalRegistry (Fintype.card V) epochOf))
    (cs : List (Time × Cut (goldilocksNode (S.params (pubOf E) hn)))) :
    (cs.foldl (fun st tc => Node.cutPost AsChainShape.encodeAC self tc.1 st tc.2) st).ac =
      cs.foldl (timedACPost S hn self) st.ac := by
  induction cs generalizing st with
  | nil => rfl
  | cons tc cs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    congr 1
    rcases tc with ⟨t, c⟩
    cases c with
    | ac l => rw [Node.cutPost_ac]; rfl
    | fg l => exact Node.cutPost_fg_ac _ _ _ _ _

noncomputable def timedACState (v : V) : Nat → AC.ACState (S.params (pubOf E) hn).n
  | 0 => (stateAt S epochOf rho hn v 0).node.ac
  | i + 1 => (timedCutsAt S epochOf rho hn v i).foldl (timedACPost S hn (rho.ownKey v))
      (timedACState v i)

theorem timedACState_eq (v : V) (i : Nat) :
    timedACState S epochOf rho hn v i = (stateAt S epochOf rho hn v i).node.ac := by
  have h : timedACState S epochOf rho hn v i = (timedNativeState S epochOf rho hn v i).ac := by
    induction i with
    | zero => rfl
    | succ i ih => rw [timedACState, timedNativeState, foldl_timedACPost, ih]
  rw [h, timedNativeState_eq]

/-- Full native state before micro-cut `k` of engine event `i`. -/
noncomputable def timedMicroState (v : V) (i k : Nat) :=
  ((timedCutsAt S epochOf rho hn v i).take k).foldl
    (fun st tc => Node.cutPost AsChainShape.encodeAC (rho.ownKey v) tc.1 st tc.2)
    (timedNativeState S epochOf rho hn v i)

theorem timedMicroState_eq (v : V) (i k : Nat) :
    timedMicroState S epochOf rho hn v i k =
      ((timedCutsAt S epochOf rho hn v i).take k).foldl
        (fun st tc => Node.cutPost AsChainShape.encodeAC (rho.ownKey v) tc.1 st tc.2)
        (timedNativeState S epochOf rho hn v i) := by rfl

theorem timedMicroState_zero (v : V) (i : Nat) :
    timedMicroState S epochOf rho hn v i 0 = (stateAt S epochOf rho hn v i).node := by
  rw [timedMicroState, List.take_zero, List.foldl_nil, timedNativeState_eq]

theorem timedMicroState_end (v : V) (i : Nat) :
    timedMicroState S epochOf rho hn v i (timedCutsAt S epochOf rho hn v i).length =
      (stateAt S epochOf rho hn v (i + 1)).node := by
  rw [timedMicroState, List.take_length]
  exact timedNativeState_eq S epochOf rho hn v (i + 1)

/-- Every indexed micro-cut executes its native cut transition. -/
theorem timedMicroState_succ (v : V) (i k : Nat)
    {tc : Time × Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (timedCutsAt S epochOf rho hn v i)[k]? = some tc) :
    timedMicroState S epochOf rho hn v i (k + 1) =
      Node.cutPost AsChainShape.encodeAC (rho.ownKey v) tc.1
        (timedMicroState S epochOf rho hn v i k) tc.2 := by
  rw [timedMicroState, List.take_add_one, hc, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  rfl

/-- The AC history executes the shared AC step at every AC micro-cut. -/
theorem timedMicroState_ac (v : V) (i k : Nat) (t : Time)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hc : (timedCutsAt S epochOf rho hn v i)[k]? = some (t, .ac l)) :
    (timedMicroState S epochOf rho hn v i (k + 1)).ac =
      ((goldilocksNode (S.params (pubOf E) hn)).step (rho.ownKey v)
        (timedMicroState S epochOf rho hn v i k).ac l.frame t l.call).1 := by
  rw [timedMicroState_succ S epochOf rho hn v i k hc, Node.cutPost_ac]

/-- Registry-sensitive FG micro-cuts leave votes and locks in the AC untouched. -/
theorem timedMicroState_fg_ac (v : V) (i k : Nat) (t : Time)
    (l : FGLabel (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V)))
    (hc : (timedCutsAt S epochOf rho hn v i)[k]? = some (t, .fg l)) :
    (timedMicroState S epochOf rho hn v i (k + 1)).ac =
      (timedMicroState S epochOf rho hn v i k).ac := by
  rw [timedMicroState_succ S epochOf rho hn v i k hc, Node.cutPost_fg_ac]

/-- Timed native cuts of a finite engine prefix, in execution order. -/
noncomputable def timedNativePrefix (v : V) : Nat →
    List (Time × Cut (goldilocksNode (S.params (pubOf E) hn)))
  | 0 => []
  | i + 1 => timedNativePrefix v i ++ timedCutsAt S epochOf rho hn v i

theorem foldl_timedNativePrefix (v : V) (i : Nat) :
    (timedNativePrefix S epochOf rho hn v i).foldl
      (fun st tc => Node.cutPost AsChainShape.encodeAC (rho.ownKey v) tc.1 st tc.2)
      (stateAt S epochOf rho hn v 0).node = (stateAt S epochOf rho hn v i).node := by
  have h : (timedNativePrefix S epochOf rho hn v i).foldl
      (fun st tc => Node.cutPost AsChainShape.encodeAC (rho.ownKey v) tc.1 st tc.2)
      (stateAt S epochOf rho hn v 0).node = timedNativeState S epochOf rho hn v i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [timedNativePrefix, List.foldl_append, ih, timedNativeState]
  rw [h, timedNativeState_eq]

/-- The native prefix's AC-only replay is the actual AC, including its vote pool
and locks. This conclusion needs no stock FG execution law. -/
theorem foldl_timedNativePrefix_ac (v : V) (i : Nat) :
    (timedNativePrefix S epochOf rho hn v i).foldl (timedACPost S hn (rho.ownKey v))
      (stateAt S epochOf rho hn v 0).node.ac = (stateAt S epochOf rho hn v i).node.ac := by
  rw [← foldl_timedACPost S epochOf hn, foldl_timedNativePrefix]

theorem timedNativePrefix_prefix (v : V) {i j : Nat} (hij : i ≤ j) :
    (timedNativePrefix S epochOf rho hn v i).IsPrefix (timedNativePrefix S epochOf rho hn v j) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact ⟨[], by simp⟩
  | succ j ih =>
    by_cases h : i ≤ j
    · exact (ih h).trans (List.prefix_append _ _)
    · have : i = j + 1 := by omega
      subst i
      exact ⟨[], by simp⟩

/-- Ready readers see the same full dynasty state in the native micro-history;
the one-unit engine-to-stored-clock slack is kept explicit. -/
theorem timed_native_reader_at (hv : rho.ExecutionValid) {v : V} {i : Nat}
    (hi : i ≤ rho.events.length) {c : Time} (hc : 0 ≤ c)
    (hr : rho.point.Ready (c + 1) v (rho.cutTime i)) :
    timedNativeState S epochOf rho hn v i = (stateAt S epochOf rho hn v i).node ∧
      rho.point.Ready c v (lastClock S epochOf rho v i) := by
  refine ⟨timedNativeState_eq S epochOf rho hn v i, ?_⟩
  rw [← now_eq_lastClock S epochOf rho hn v i]
  exact ready_at_stored_now S epochOf rho hn hv hi hc hr

theorem timed_native_read_at (v : V) (i : Nat) (g : Out) :
    (chainTrace rho).read g v i = outOf (project (timedNativeState S epochOf rho hn v i))
      (lastClock S epochOf rho v i) g := by
  rw [timedNativeState_eq, project_eq, read_eq_out S epochOf rho hn,
    ← now_eq_lastClock S epochOf rho hn v i]
  rfl

theorem timedCutsAt_node {v : V} {i : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e)
    {tc : Time × Cut (goldilocksNode (S.params (pubOf E) hn))}
    (htc : tc ∈ timedCutsAt S epochOf rho hn v i) : e.node = v := by
  rw [timedCutsAt, he] at htc
  obtain ⟨c, hc, _⟩ := List.mem_map.mp htc
  by_contra hn
  cases e <;> simp only [Model.Event.node] at hn <;>
    simp only [engineEventCuts, hn, ite_false, List.not_mem_nil] at hc

theorem timedCutsAt_time_bounds (hv : rho.ExecutionValid) {v : V} {i : Nat}
    {tc : Time × Cut (goldilocksNode (S.params (pubOf E) hn))}
    (htc : tc ∈ timedCutsAt S epochOf rho hn v i) : 0 ≤ tc.1 ∧ tc.1 ≤ rho.horizon := by
  cases he : rho.events[i]? with
  | none => simp only [timedCutsAt, he, List.not_mem_nil] at htc
  | some e =>
    rw [timedCutsAt_clock S epochOf rho hn hv he (timedCutsAt_node S epochOf rho hn he htc) htc]
    exact hv.in_horizon e (List.mem_of_getElem? he)

theorem timedCutsAt_time_mono (hv : rho.ExecutionValid) {v : V} {i j : Nat}
    (hij : i < j)
    {a b : Time × Cut (goldilocksNode (S.params (pubOf E) hn))}
    (ha : a ∈ timedCutsAt S epochOf rho hn v i) (hb : b ∈ timedCutsAt S epochOf rho hn v j) :
    a.1 ≤ b.1 := by
  cases hi : rho.events[i]? with
  | none => simp only [timedCutsAt, hi, List.not_mem_nil] at ha
  | some e =>
    cases hj : rho.events[j]? with
    | none => simp only [timedCutsAt, hj, List.not_mem_nil] at hb
    | some f =>
      rw [timedCutsAt_clock S epochOf rho hn hv hi (timedCutsAt_node S epochOf rho hn hi ha) ha,
        timedCutsAt_clock S epochOf rho hn hv hj (timedCutsAt_node S epochOf rho hn hj hb) hb]
      have h := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv hi hj hij
      exact h.elim le_of_lt (fun h => h.1.le)

theorem timedCutsAt_awake (hv : rho.ExecutionValid) {v : V} {i : Nat}
    {tc : Time × Cut (goldilocksNode (S.params (pubOf E) hn))}
    (htc : tc ∈ timedCutsAt S epochOf rho hn v i) : E.awake v tc.1 = true := by
  cases he : rho.events[i]? with
  | none => simp only [timedCutsAt, he, List.not_mem_nil] at htc
  | some e =>
    have hnode := timedCutsAt_node S epochOf rho hn he htc
    rw [timedCutsAt_clock S epochOf rho hn hv he hnode htc]
    have hm := List.mem_of_getElem? he
    cases e with
    | tick u t =>
      simp only [Model.Event.node] at hnode
      subst u
      exact hv.tick_awake v t hm
    | deliver u o t =>
      simp only [Model.Event.node] at hnode
      subst u
      exact hv.deliver_awake v o t hm
    | restart u t =>
      simp only [Model.Event.node] at hnode
      subst u
      exact (hv.restart_at_wake v t hm).2.1

omit [DecidableEq V] in
theorem blockLaws_actCuts
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    Node.BlockLaws AsChainShape.encodeAC (st.1 hn).envelope.self (st.1 hn).envelope.now
      (st.1 hn).node (actCuts S epochOf hn st d) := by
  cases d with
  | act s k => exact .nil _
  | propose s hs => exact blockLaws_proposalCuts (st.1 hn)
  | pollPropose t => exact blockLaws_tickCuts (st.1 hn)
  | poll t => exact blockLaws_pollCuts (st.1 hn) _

omit [DecidableEq V] in
theorem blockLaws_releaseCuts (k : Model.Key (pubOf E))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (cs : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Object) :
    Node.BlockLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (releaseCuts S epochOf rho hn k nd cs) := by
  induction cs generalizing nd with
  | nil => exact .nil _
  | cons c cs ih =>
    rw [releaseCuts]
    split
    · apply Node.blockLaws_append
      · exact blockLaws_recordOwnCuts (nd.st.1 hn) _ _
      · rw [foldl_recordOwnCuts (nd.st.1 hn) c (Model.digests rho.hash c)]
        have h := recordOwn_identity (nd.st.1 hn) c (Model.digests rho.hash c)
        have hk := congrArg Prod.fst h
        have ht := congrArg Prod.snd h
        dsimp only at hk ht
        have hr :
            (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
                E).recordOwn
            nd.st c
            (Model.digests rho.hash c)).1 hn) =
            AsChainShape.recordOwn (nd.st.1 hn) c (Model.digests rho.hash c) := by rfl
        simpa only [hr, hk, ht] using ih
          ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
              nd.st c
            (Model.digests rho.hash c), nd.seen ++ [c]⟩
    · exact ih nd

omit [DecidableEq V] in
theorem blockLaws_dutyCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    Node.BlockLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (dutyCuts S epochOf rho hn v nd d) := by
  classical
  unfold dutyCuts
  split
  · apply Node.blockLaws_append
    · exact blockLaws_actCuts _ _ _ _ _
    · rw [foldl_actCuts]
      have h := act_envelope_identity S epochOf hn nd.st d
      have hk := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      dsimp only at hk ht
      simpa only [hk, ht] using blockLaws_releaseCuts S epochOf rho hn (rho.ownKey v)
        ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            d).1,
            nd.seen⟩
        (rho.signedCandidate v d
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
              d).2)
  · exact .nil _

omit [DecidableEq V] in
theorem blockLaws_dutiesCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    Node.BlockLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (dutiesCuts S epochOf rho hn v nd ds) := by
  induction ds generalizing nd with
  | nil => exact .nil _
  | cons d ds ih =>
    rw [dutiesCuts]
    apply Node.blockLaws_append
    · exact blockLaws_dutyCuts _ _ _ _ _ _ _
    · rw [foldl_dutyCuts]
      have h := dutyStep_envelope_identity S epochOf rho hn v nd d
      have hk := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      dsimp only at hk ht
      simpa only [hk, ht] using ih (rho.dutyStep v nd d).1

omit [DecidableEq V] in
theorem blockLaws_dutiesGossipCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    Node.BlockLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (dutiesGossipCuts S epochOf rho hn v t nd ds) := by
  rw [dutiesGossipCuts]
  apply Node.blockLaws_append
  · exact blockLaws_dutiesCuts _ _ _ _ _ _ _
  · rw [foldl_dutiesCuts]
    have h := duties_identity S epochOf rho hn v nd ds
    have hk := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    dsimp only at hk ht
    simpa only [hk, ht] using blockLaws_releaseCuts S epochOf rho hn (rho.ownKey v)
      (rho.runDuties v nd ds).1 _

omit [DecidableEq V] in
theorem blockLaws_engineTickCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :
    Node.BlockLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self t
      (nd.st.1 hn).node (engineTickCuts S epochOf rho hn v t nd) := by
  classical
  unfold engineTickCuts
  dsimp only
  split
  · exact blockLaws_dutiesGossipCuts S epochOf rho hn v t
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock nd.st t
        (Model.mempool rho.inbox v t), nd.seen⟩ _
  · exact .nil _

omit [DecidableEq V] in
theorem blockLaws_engineDeliveryCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object) :
    Node.BlockLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (engineDeliveryCuts S epochOf rho hn v t nd o) := by
  rw [engineDeliveryCuts]
  apply Node.blockLaws_append
  · exact blockLaws_visitCuts _ _ (nd.st.1 hn) _
  · rw [foldl_processCuts (nd.st.1 hn) o (Model.digests rho.hash o)]
    have h := process_identity (nd.st.1 hn) o (Model.digests rho.hash o)
    have hk := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    dsimp only at hk ht
    have hr :
        (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process
            nd.st o
        (Model.digests rho.hash o)).1 hn) =
        AsChainShape.process (nd.st.1 hn) o (Model.digests rho.hash o) := by rfl
    simpa only [hr, hk, ht] using blockLaws_dutiesGossipCuts S epochOf rho hn v t
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process nd.st o
        (Model.digests rho.hash o), nd.seen ++ [o]⟩ _

theorem blockLaws_engineEventCuts (v : V)
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E))
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (hkey : ((w v).st.1 hn).envelope.self = rho.ownKey v) :
    Node.BlockLaws AsChainShape.encodeAC (rho.ownKey v)
      (engineEventClock S epochOf hn v w e) ((w v).st.1 hn).node
      (engineEventCuts S epochOf rho hn v w e) := by
  cases e with
  | tick u t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts, engineEventClock, ite_true]
      rw [← hkey]
      exact blockLaws_engineTickCuts S epochOf rho hn v t (w v)
    · simp only [engineEventCuts, engineEventClock, he, ite_false]
      exact .nil _
  | deliver u o t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts, engineEventClock, ite_true]
      rw [← hkey]
      exact blockLaws_engineDeliveryCuts S epochOf rho hn v t (w v) o
    · simp only [engineEventCuts, engineEventClock, he, ite_false]
      exact .nil _
  | restart u t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts, engineEventClock, ite_true]
      exact blockLaws_restartCuts ((w v).st.1 hn) (rho.ownKey v) t
    · simp only [engineEventCuts, engineEventClock, he, ite_false]
      exact .nil _

omit [DecidableEq V] in
theorem acLaws_actCuts
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    Node.ACLaws AsChainShape.encodeAC (st.1 hn).envelope.self (st.1 hn).envelope.now
      (st.1 hn).node (actCuts S epochOf hn st d) := by
  cases d with
  | act s k => exact Node.acLaws_nil _ _ _ _
  | propose s hs => exact acLaws_proposalCuts (st.1 hn)
  | pollPropose t => exact acLaws_tickCuts (st.1 hn)
  | poll t => exact acLaws_pollCuts (st.1 hn) _

omit [DecidableEq V] in
theorem acLaws_releaseCuts (k : Model.Key (pubOf E))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (cs : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Object) :
    Node.ACLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (releaseCuts S epochOf rho hn k nd cs) := by
  induction cs generalizing nd with
  | nil => exact Node.acLaws_nil _ _ _ _
  | cons c cs ih =>
    rw [releaseCuts]
    split
    · apply Node.acLaws_append
      · exact acLaws_recordOwnCuts (nd.st.1 hn) _ _
      · rw [foldl_recordOwnCuts (nd.st.1 hn) c (Model.digests rho.hash c)]
        have h := recordOwn_identity (nd.st.1 hn) c (Model.digests rho.hash c)
        have hk := congrArg Prod.fst h
        have ht := congrArg Prod.snd h
        dsimp only at hk ht
        have hr :
            (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
                E).recordOwn
            nd.st c
            (Model.digests rho.hash c)).1 hn) =
            AsChainShape.recordOwn (nd.st.1 hn) c (Model.digests rho.hash c) := by rfl
        simpa only [hr, hk, ht] using ih
          ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
              nd.st c
            (Model.digests rho.hash c), nd.seen ++ [c]⟩
    · exact ih nd

omit [DecidableEq V] in
theorem acLaws_dutyCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    Node.ACLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (dutyCuts S epochOf rho hn v nd d) := by
  classical
  unfold dutyCuts
  split
  · apply Node.acLaws_append
    · exact acLaws_actCuts _ _ _ _ _
    · rw [foldl_actCuts]
      have h := act_envelope_identity S epochOf hn nd.st d
      have hk := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      dsimp only at hk ht
      simpa only [hk, ht] using acLaws_releaseCuts S epochOf rho hn (rho.ownKey v)
        ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            d).1,
            nd.seen⟩
        (rho.signedCandidate v d
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
              d).2)
  · exact Node.acLaws_nil _ _ _ _

omit [DecidableEq V] in
theorem acLaws_dutiesCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    Node.ACLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (dutiesCuts S epochOf rho hn v nd ds) := by
  induction ds generalizing nd with
  | nil => exact Node.acLaws_nil _ _ _ _
  | cons d ds ih =>
    rw [dutiesCuts]
    apply Node.acLaws_append
    · exact acLaws_dutyCuts _ _ _ _ _ _ _
    · rw [foldl_dutyCuts]
      have h := dutyStep_envelope_identity S epochOf rho hn v nd d
      have hk := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      dsimp only at hk ht
      simpa only [hk, ht] using ih (rho.dutyStep v nd d).1

omit [DecidableEq V] in
theorem acLaws_dutiesGossipCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    Node.ACLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (dutiesGossipCuts S epochOf rho hn v t nd ds) := by
  rw [dutiesGossipCuts]
  apply Node.acLaws_append
  · exact acLaws_dutiesCuts _ _ _ _ _ _ _
  · rw [foldl_dutiesCuts]
    have h := duties_identity S epochOf rho hn v nd ds
    have hk := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    dsimp only at hk ht
    simpa only [hk, ht] using acLaws_releaseCuts S epochOf rho hn (rho.ownKey v)
      (rho.runDuties v nd ds).1 _

omit [DecidableEq V] in
theorem acLaws_engineTickCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :
    Node.ACLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self t
      (nd.st.1 hn).node (engineTickCuts S epochOf rho hn v t nd) := by
  classical
  unfold engineTickCuts
  dsimp only
  split
  · exact acLaws_dutiesGossipCuts S epochOf rho hn v t
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock nd.st t
        (Model.mempool rho.inbox v t), nd.seen⟩ _
  · exact Node.acLaws_nil _ _ _ _

omit [DecidableEq V] in
theorem acLaws_engineDeliveryCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object) :
    Node.ACLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (engineDeliveryCuts S epochOf rho hn v t nd o) := by
  rw [engineDeliveryCuts]
  apply Node.acLaws_append
  · exact acLaws_visitCuts _ _ (nd.st.1 hn) _
  · rw [foldl_processCuts (nd.st.1 hn) o (Model.digests rho.hash o)]
    have h := process_identity (nd.st.1 hn) o (Model.digests rho.hash o)
    have hk := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    dsimp only at hk ht
    have hr :
        (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process
            nd.st o
        (Model.digests rho.hash o)).1 hn) =
        AsChainShape.process (nd.st.1 hn) o (Model.digests rho.hash o) := by rfl
    simpa only [hr, hk, ht] using acLaws_dutiesGossipCuts S epochOf rho hn v t
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process nd.st o
        (Model.digests rho.hash o), nd.seen ++ [o]⟩ _

theorem acLaws_engineEventCuts (v : V)
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E))
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (hkey : ((w v).st.1 hn).envelope.self = rho.ownKey v) :
    Node.ACLaws AsChainShape.encodeAC (rho.ownKey v)
      (engineEventClock S epochOf hn v w e) ((w v).st.1 hn).node
      (engineEventCuts S epochOf rho hn v w e) := by
  cases e with
  | tick u t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts, engineEventClock, ite_true]
      rw [← hkey]
      exact acLaws_engineTickCuts S epochOf rho hn v t (w v)
    · simp only [engineEventCuts, engineEventClock, he, ite_false]
      exact Node.acLaws_nil _ _ _ _
  | deliver u o t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts, engineEventClock, ite_true]
      rw [← hkey]
      exact acLaws_engineDeliveryCuts S epochOf rho hn v t (w v) o
    · simp only [engineEventCuts, engineEventClock, he, ite_false]
      exact Node.acLaws_nil _ _ _ _
  | restart u t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts, engineEventClock, ite_true]
      exact acLaws_restartCuts ((w v).st.1 hn) (rho.ownKey v) t
    · simp only [engineEventCuts, engineEventClock, he, ite_false]
      exact Node.acLaws_nil _ _ _ _

/-- A real accepting micro-cut carries successful dynasty admission and its
immediate AC block call at the same clock, not a fallback replay assumption. -/
theorem timedMicroState_accept_next (v : V) (i k : Nat) (t : Time)
    (b : (goldilocksNode (S.params (pubOf E) hn)).Blk)
    (hc : (timedCutsAt S epochOf rho hn v i)[k]? = some (t, .fg (.block b true))) :
    ∃ fg, (timedMicroState S epochOf rho hn v i k).fg.onBlock AsChainShape.encodeAC b = some fg ∧
      b.slot ≤ (S.params (pubOf E) hn).toParams.slotOf t ∧
      (timedCutsAt S epochOf rho hn v i)[k + 1]? = some (t,
        (Node.acCall (rho.ownKey v)
          { timedMicroState S epochOf rho hn v i k with fg } t (.block b)).2) := by
  unfold timedCutsAt at hc
  cases he : rho.events[i]? with
  | none => simp only [he, List.getElem?_nil] at hc; contradiction
  | some e =>
    simp only [he, List.getElem?_map] at hc
    cases hg : (engineEventCuts S epochOf rho hn v (rho.stateBefore i) e)[k]? with
    | none => simp only [hg, Option.map_none] at hc; contradiction
    | some c =>
      simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨ht, rfl⟩ := hc
      subst t
      obtain ⟨fg, ha, ht, hnxt⟩ := Node.blockLaws_accept_next AsChainShape.encodeAC
        (rho.ownKey v) (engineEventClock S epochOf hn v (rho.stateBefore i) e)
        ((rho.stateBefore i v).st.1 hn).node _
        (blockLaws_engineEventCuts S epochOf rho hn v (rho.stateBefore i) e
          (self_eq_ownKey S epochOf rho hn v i)) k b hg
      refine ⟨fg, ?_, ht, ?_⟩
      · simpa only [timedMicroState, timedCutsAt, he, ← List.map_take, List.foldl_map,
          timedNativeState_eq, stateAt] using ha
      · simp only [timedCutsAt, he, List.getElem?_map, hnxt, Option.map_some]
        congr 3
        simp only [timedMicroState, timedCutsAt, he, ← List.map_take, List.foldl_map,
          timedNativeState_eq, stateAt]

/-- AC block calls cannot appear without the preceding accepting micro-cut. -/
theorem timedMicroState_block_prev (v : V) (i k : Nat) (t : Time)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (b : (goldilocksNode (S.params (pubOf E) hn)).Blk)
    (hc : (timedCutsAt S epochOf rho hn v i)[k]? = some (t, .ac l))
    (hb : l.call = .block b) :
    ∃ j, k = j + 1 ∧
      (timedCutsAt S epochOf rho hn v i)[j]? = some (t, .fg (.block b true)) := by
  unfold timedCutsAt at hc
  cases he : rho.events[i]? with
  | none => simp only [he, List.getElem?_nil] at hc; contradiction
  | some e =>
    simp only [he, List.getElem?_map] at hc
    cases hg : (engineEventCuts S epochOf rho hn v (rho.stateBefore i) e)[k]? with
    | none => simp only [hg, Option.map_none] at hc; contradiction
    | some c =>
      simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨ht, rfl⟩ := hc
      subst t
      obtain ⟨j, hj, hjc⟩ := Node.blockLaws_block_prev AsChainShape.encodeAC
        (rho.ownKey v) (engineEventClock S epochOf hn v (rho.stateBefore i) e)
        ((rho.stateBefore i v).st.1 hn).node _
        (blockLaws_engineEventCuts S epochOf rho hn v (rho.stateBefore i) e
          (self_eq_ownKey S epochOf rho hn v i)) k l b hg hb
      exact ⟨j, hj, by simp only [timedCutsAt, he, List.getElem?_map, hjc, Option.map_some]⟩

/-- Each AC call observes the actual native FG frame and records exactly the
emissions of its AC step, even when dynasty FG cuts intervene. -/
theorem timedMicroState_ac_law (v : V) (i k : Nat) (t : Time)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hc : (timedCutsAt S epochOf rho hn v i)[k]? = some (t, .ac l)) :
    l.frame = (timedMicroState S epochOf rho hn v i k).fg.toStore.toFrame ∧
      ((goldilocksNode (S.params (pubOf E) hn)).step (rho.ownKey v)
        (timedMicroState S epochOf rho hn v i k).ac l.frame t l.call).2 = l.emits := by
  unfold timedCutsAt at hc
  cases he : rho.events[i]? with
  | none => simp only [he, List.getElem?_nil] at hc; contradiction
  | some e =>
    simp only [he, List.getElem?_map] at hc
    cases hg : (engineEventCuts S epochOf rho hn v (rho.stateBefore i) e)[k]? with
    | none => simp only [hg, Option.map_none] at hc; contradiction
    | some c =>
      simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨ht, rfl⟩ := hc
      subst t
      have h := Node.acLaws_getElem AsChainShape.encodeAC (rho.ownKey v)
        (engineEventClock S epochOf hn v (rho.stateBefore i) e)
        ((rho.stateBefore i v).st.1 hn).node _
        (acLaws_engineEventCuts S epochOf rho hn v (rho.stateBefore i) e
          (self_eq_ownKey S epochOf rho hn v i)) k l hg
      simpa only [timedMicroState, timedCutsAt, he, ← List.map_take, List.foldl_map,
        timedNativeState_eq, stateAt] using h

omit [DecidableEq V] in
theorem fgLaws_actCuts
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    Node.FGLaws AsChainShape.encodeAC (st.1 hn).envelope.self (st.1 hn).envelope.now
      (st.1 hn).node (actCuts S epochOf hn st d) := by
  cases d with
  | act s k => rw [actCuts_act]; exact Node.fgLaws_nil _ _ _ _
  | propose s hs => rw [actCuts_propose]; exact fgLaws_proposalCuts (st.1 hn)
  | pollPropose t => rw [actCuts_pollPropose]; exact fgLaws_tickCuts (st.1 hn)
  | poll t => rw [actCuts_poll]; exact fgLaws_pollCuts (st.1 hn) _

omit [DecidableEq V] in
theorem fgLaws_releaseCuts (k : Model.Key (pubOf E))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (cs : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Object) :
    Node.FGLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (releaseCuts S epochOf rho hn k nd cs) := by
  induction cs generalizing nd with
  | nil => rw [releaseCuts_nil]; exact Node.fgLaws_nil _ _ _ _
  | cons c cs ih =>
    rw [releaseCuts_cons]
    split
    · apply Node.fgLaws_append
      · exact fgLaws_recordOwnCuts (nd.st.1 hn) _ _
      · rw [foldl_recordOwnCuts (nd.st.1 hn) c (Model.digests rho.hash c)]
        have h := recordOwn_identity (nd.st.1 hn) c (Model.digests rho.hash c)
        have hk := congrArg Prod.fst h
        have ht := congrArg Prod.snd h
        dsimp only at hk ht
        have hr :
            (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
                E).recordOwn
            nd.st c
            (Model.digests rho.hash c)).1 hn) =
            AsChainShape.recordOwn (nd.st.1 hn) c (Model.digests rho.hash c) := by rfl
        simpa only [hr, hk, ht] using ih
          ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
              nd.st c
            (Model.digests rho.hash c), nd.seen ++ [c]⟩
    · exact ih nd

omit [DecidableEq V] in
theorem fgLaws_dutyCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    Node.FGLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (dutyCuts S epochOf rho hn v nd d) := by
  classical
  rw [dutyCuts_eq]
  split
  · apply Node.fgLaws_append
    · exact fgLaws_actCuts _ _ _ _ _
    · rw [foldl_actCuts]
      have h := act_envelope_identity S epochOf hn nd.st d
      have hk := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      dsimp only at hk ht
      simpa only [hk, ht] using fgLaws_releaseCuts S epochOf rho hn (rho.ownKey v)
        ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            d).1,
            nd.seen⟩
        (rho.signedCandidate v d
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
              d).2)
  · exact Node.fgLaws_nil _ _ _ _

omit [DecidableEq V] in
theorem fgLaws_dutiesCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    Node.FGLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (dutiesCuts S epochOf rho hn v nd ds) := by
  induction ds generalizing nd with
  | nil => rw [dutiesCuts_nil]; exact Node.fgLaws_nil _ _ _ _
  | cons d ds ih =>
    rw [dutiesCuts_cons]
    apply Node.fgLaws_append
    · exact fgLaws_dutyCuts _ _ _ _ _ _ _
    · rw [foldl_dutyCuts]
      have h := dutyStep_envelope_identity S epochOf rho hn v nd d
      have hk := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      dsimp only at hk ht
      simpa only [hk, ht] using ih (rho.dutyStep v nd d).1

omit [DecidableEq V] in
theorem fgLaws_dutiesGossipCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    Node.FGLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (dutiesGossipCuts S epochOf rho hn v t nd ds) := by
  rw [dutiesGossipCuts_eq]
  dsimp only
  apply Node.fgLaws_append
  · exact fgLaws_dutiesCuts _ _ _ _ _ _ _
  · rw [foldl_dutiesCuts]
    have h := duties_identity S epochOf rho hn v nd ds
    have hk := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    dsimp only at hk ht
    simpa only [hk, ht] using fgLaws_releaseCuts S epochOf rho hn (rho.ownKey v)
      (rho.runDuties v nd ds).1 _

omit [DecidableEq V] in
theorem fgLaws_engineTickCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)) :
    Node.FGLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self t
      (nd.st.1 hn).node (engineTickCuts S epochOf rho hn v t nd) := by
  rw [engineTickCuts_eq]
  split
  · exact fgLaws_dutiesGossipCuts S epochOf rho hn v t
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock nd.st t
        (Model.mempool rho.inbox v t), nd.seen⟩ _
  · exact Node.fgLaws_nil _ _ _ _

omit [DecidableEq V] in
theorem fgLaws_engineDeliveryCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object) :
    Node.FGLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (engineDeliveryCuts S epochOf rho hn v t nd o) := by
  rw [engineDeliveryCuts_eq]
  apply Node.fgLaws_append
  · exact fgLaws_visitCuts _ _ (nd.st.1 hn) _
  · rw [foldl_processCuts (nd.st.1 hn) o (Model.digests rho.hash o)]
    have h := process_identity (nd.st.1 hn) o (Model.digests rho.hash o)
    have hk := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    dsimp only at hk ht
    have hr :
        (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process
            nd.st o
        (Model.digests rho.hash o)).1 hn) =
        AsChainShape.process (nd.st.1 hn) o (Model.digests rho.hash o) := by rfl
    simpa only [hr, hk, ht] using fgLaws_dutiesGossipCuts S epochOf rho hn v t
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process nd.st o
        (Model.digests rho.hash o), nd.seen ++ [o]⟩ _

theorem fgLaws_engineEventCuts (v : V)
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E))
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (hkey : ((w v).st.1 hn).envelope.self = rho.ownKey v) :
    Node.FGLaws AsChainShape.encodeAC (rho.ownKey v)
      (engineEventClock S epochOf hn v w e) ((w v).st.1 hn).node
      (engineEventCuts S epochOf rho hn v w e) := by
  cases e with
  | tick u t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts_tick, engineEventClock, ite_true]
      rw [← hkey]
      exact fgLaws_engineTickCuts S epochOf rho hn v t (w v)
    · simp only [engineEventCuts_tick, he, ite_false]
      exact Node.fgLaws_nil _ _ _ _
  | deliver u o t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts_deliver, engineEventClock, ite_true]
      rw [← hkey]
      exact fgLaws_engineDeliveryCuts S epochOf rho hn v t (w v) o
    · simp only [engineEventCuts_deliver, he, ite_false]
      exact Node.fgLaws_nil _ _ _ _
  | restart u t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts_restart, engineEventClock, ite_true]
      exact fgLaws_restartCuts ((w v).st.1 hn) (rho.ownKey v) t
    · simp only [engineEventCuts_restart, he, ite_false]
      exact Node.fgLaws_nil _ _ _ _

theorem timedMicroState_fg_law (v : V) (i k : Nat) (t : Time)
    (l : FGLabel (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V)))
    (hc : (timedCutsAt S epochOf rho hn v i)[k]? = some (t, .fg l)) :
    FGLabel.StepWith (OnBlockLaw.dynasty (canonicalRegistry (Fintype.card V) epochOf)
      AsChainShape.encodeAC) (rho.ownKey v)
      ((timedMicroState S epochOf rho hn v i k).fg.toStore,
        (timedMicroState S epochOf rho hn v i k).record) l
      ((timedMicroState S epochOf rho hn v i (k + 1)).fg.toStore,
        (timedMicroState S epochOf rho hn v i (k + 1)).record) := by
  rw [timedMicroState_succ S epochOf rho hn v i k hc]
  unfold timedCutsAt at hc
  cases he : rho.events[i]? with
  | none => simp only [he, List.getElem?_nil] at hc; contradiction
  | some e =>
    simp only [he, List.getElem?_map] at hc
    cases hg : (engineEventCuts S epochOf rho hn v (rho.stateBefore i) e)[k]? with
    | none => simp only [hg, Option.map_none] at hc; contradiction
    | some c =>
      simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨ht, rfl⟩ := hc
      subst t
      have h := Node.fgLaws_getElem AsChainShape.encodeAC (rho.ownKey v)
        (engineEventClock S epochOf hn v (rho.stateBefore i) e)
        ((rho.stateBefore i v).st.1 hn).node _
        (fgLaws_engineEventCuts S epochOf rho hn v (rho.stateBefore i) e
          (self_eq_ownKey S epochOf rho hn v i)) k l hg
      rw [Node.fgLabelLaw_fg] at h
      simpa only [timedMicroState, timedCutsAt, he, ← List.map_take, List.foldl_map,
        timedNativeState_eq, stateAt] using h

end Consensus.Goldilocks.Dynasty.Simulation

end
