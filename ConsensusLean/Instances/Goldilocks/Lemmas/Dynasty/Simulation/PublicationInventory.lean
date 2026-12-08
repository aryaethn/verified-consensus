module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EnvelopeInventory
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Envelope
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Clock
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.View

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Own block admission appends only emissions; it cannot lose pending attestations. -/
theorem recordOwn_outbox_mono (st : AsChainShape.State sp R binding) o hs :
    st.envelope.outbox ⊆ (AsChainShape.recordOwn st o hs).envelope.outbox := by
  classical
  unfold AsChainShape.recordOwn
  split
  · exact fun _ h => h
  · unfold NodeAsChainShape.recordBlock
    split
    · exact List.subset_append_left _ _
    · exact fun _ h => h
  · exact fun _ h => h

/-- A fixed future publication log can cover an entire own-admission fold. -/
theorem attInventory_recordOwn_seen (seen : List (Wire sp.n binding))
    (st : AsChainShape.State sp R binding) o hs
    (h : AttInventory (AttAvailable seen st) st.fg)
    (hc : CanonicalOwn o) (ho : o ∈ seen) :
    AttInventory (AttAvailable seen (AsChainShape.recordOwn st o hs))
      (AsChainShape.recordOwn st o hs).fg := by
  have hi := attInventory_recordOwn seen st o hs h hc
  apply attInventory_mono hi
  intro w hw
  apply attAvailable_mono ?_ (fun _ h => h) hw
  intro w hw
  rw [List.flatMap_append, List.mem_append] at hw
  rcases hw with hw | hw
  · exact hw
  · obtain ⟨c, hc, hw⟩ := List.mem_flatMap.mp hw
    have he := List.mem_singleton.mp hc
    subst c
    exact List.mem_flatMap.mpr ⟨o, ho, hw⟩

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- Use the release fold's final log while checking each intermediate admission. -/
theorem release_attInventory_finalSeen (k : Fin (Fintype.card V))
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) cs
    (h : let seen := (Model.releaseAll _ rho.hash k nd cs).1.seen
      AttInventory (AttAvailable seen (nd.st.1 hn)) (nd.st.1 hn).fg)
    (hc : ∀ o ∈ cs, CanonicalOwn (sp := S.params (pubOf E) hn) o) :
    let next := (Model.releaseAll _ rho.hash k nd cs).1
    AttInventory (AttAvailable next.seen (next.st.1 hn)) (next.st.1 hn).fg := by
  let seen := (Model.releaseAll _ rho.hash k nd cs).1.seen
  apply Model.releaseAll_invariant
    (fun st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State =>
      AttInventory (AttAvailable seen (st.1 hn)) (st.1 hn).fg)
    rho.hash k nd cs ?_ h
  intro st o hs ho hi
  apply attInventory_recordOwn_seen seen (st.1 hn) o hs hi
  · exact hc o (Model.releaseAll_subset _ _ _ _ o ho)
  · dsimp only [seen]
    rw [Model.releaseAll_seen]
    exact List.mem_append_right _ ho

set_option maxHeartbeats 800000 in
-- The registry-indexed engine adapter needs extra elaboration through the publication fold.
omit [DecidableEq V] in
/-- A selected poll publishes every attestation it removes or admits from held,
so its actual release fold preserves seen-or-pending FG inventory. -/
theorem poll_attInventory (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        (t : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hk : (nd.st.1 hn).envelope.self = rho.ownKey v)
    (hq : OwnAttQueue (nd.st.1 hn).envelope)
    (h : AttInventory (AttAvailable nd.seen (nd.st.1 hn)) (nd.st.1 hn).fg) :
    let next := (rho.dutyStep v nd (.poll t)).1
    AttInventory (AttAvailable next.seen (next.st.1 hn)) (next.st.1 hn).fg := by
  let next := (rho.dutyStep v nd (.poll t)).1
  have hnext : next = (Model.releaseAll _ rho.hash (rho.ownKey v)
      ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
          (.poll t)).1, nd.seen⟩
      (rho.signedCandidate v (.poll t)
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            (.poll t)).2)).1 := by
    dsimp only [next]
    rw (config := { transparency := .default }) [rho.dutyStep_eq]
    rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
          (.poll t)) from
          hsel)]
  have hs : Model.closure nd.seen ⊆ Model.closure next.seen := by
    intro o ho
    dsimp only [next]
    rw (config := { transparency := .default }) [rho.dutyStep_eq]
    rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
          (.poll t)) from
          hsel)]
    rw [Model.releaseAll_seen, Model.closure, List.flatMap_append]
    exact List.mem_append_left _ ho
  have hi : AttInventory (AttAvailable next.seen (nd.st.1 hn)) (nd.st.1 hn).fg :=
    attInventory_mono h (fun _ => attAvailable_mono
      (show nd.seen.flatMap Model.Obj.parts ⊆ next.seen.flatMap Model.Obj.parts from hs)
      (fun _ h => h))
  have hf : (S.release (pubOf E) (nd.st.1 hn).envelope.self
      (nd.st.1 hn).envelope.now && (nd.st.1 hn).envelope.ticked) = true →
      ∀ a ∈ (nd.st.1 hn).envelope.held, attObj a ∈ next.seen.flatMap Model.Obj.parts := by
    intro hf a ha
    have he := pollBatch_att_of_held (S.release (pubOf E)) (nd.st.1 hn) (t : Time) hf a ha
    exact poll_att_seen_of_queue S epochOf rho hn v nd t hsel hk hq a he
  have hh : ∀ a, (pollPrepared (S.release (pubOf E)) (nd.st.1 hn)).envelope.outbox.head? =
      some (.att (encodeAtt a)) → attObj a ∈ next.seen.flatMap Model.Obj.parts := by
    intro a ha
    have he := pollBatch_att_of_head (S.release (pubOf E)) (nd.st.1 hn) (t : Time) a ha
    exact poll_att_seen_of_queue S epochOf rho hn v nd t hsel hk hq a he
  have hp := attInventory_pollBatch (S.release (pubOf E)) next.seen (nd.st.1 hn) (t : Time)
    hi hf hh
  change AttInventory (AttAvailable next.seen (next.st.1 hn)) (next.st.1 hn).fg
  dsimp only [next]
  rw (config := { transparency := .default }) [rho.dutyStep_eq]
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.poll t)) from
        hsel)]
  apply release_attInventory_finalSeen S epochOf rho hn (rho.ownKey v)
    ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
        (.poll t)).1, nd.seen⟩
  · have hact :
        (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            (.poll t)).1.1 hn) =
        (AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) (t : Time)).1 := by
      dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      rfl
    rw [hact]
    rwa [hnext] at hp
  · intro o ho
    exact candidate_canonical S epochOf rho hn v nd (.poll t) o ho

omit [DecidableEq V] in
/-- All duties preserve pool publication coverage; only polling needs queue provenance. -/
theorem duty_publicationInventory (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (hk : (nd.st.1 hn).envelope.self = rho.ownKey v)
    (hq : OwnAttQueue (nd.st.1 hn).envelope)
    (h : AttInventory (AttAvailable nd.seen (nd.st.1 hn)) (nd.st.1 hn).fg) :
    let next := (rho.dutyStep v nd d).1
    AttInventory (AttAvailable next.seen (next.st.1 hn)) (next.st.1 hn).fg := by
  cases d with
  | poll t =>
    by_cases hsel : rho.ownKey v ∈ rho.sel .poll
    · exact poll_attInventory S epochOf rho hn v nd t hsel hk hq h
    · unfold Model.Run.dutyStep
      rw (config := { transparency := .default }) [ite_eq_right hsel]
      exact h
  | act s k =>
    unfold Model.Run.dutyStep
    split
    · exact release_attInventory S epochOf rho hn _ _ _ h
        (candidate_canonical S epochOf rho hn v nd (.act s k))
    · exact h
  | propose s hs =>
    unfold Model.Run.dutyStep
    split
    · apply release_attInventory S epochOf rho hn
      · dsimp only [protoOf, compiled, compile, withMempool,
          Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
          Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        exact attInventory_propose nd.seen (nd.st.1 hn) _ _ s h
      · exact candidate_canonical S epochOf rho hn v nd (.propose s hs)
    · exact h
  | pollPropose t =>
    unfold Model.Run.dutyStep
    split
    · apply release_attInventory S epochOf rho hn
      · dsimp only [protoOf, compiled, compile, withMempool,
          Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
          Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        have hi := attInventory_nodeTick nd.seen (nd.st.1 hn)
          (S.sign (pubOf E)) (S.release (pubOf E)) h
        rw [attInventory_iff] at hi ⊢
        intro a ha
        have hav := (attAvailable_iff nd.seen
          (NodeAsChainShape.nodeTick (AsChainShape.adapter
            (S.sign (pubOf E)) (S.release (pubOf E))) (nd.st.1 hn)) (attObj a)).mp (hi a ha)
        rw (config := { transparency := .default }) [attAvailable_iff]
        exact hav
      · exact candidate_canonical S epochOf rho hn v nd (.pollPropose t)
    · exact h

omit [DecidableEq V] in
private theorem act_self
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st d).1.1
        hn).envelope.self =
      (st.1 hn).envelope.self := by
  cases d with
  | act s k => rfl
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact congrArg Prod.fst (propose_identity _ _ _ s)
  | pollPropose t =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact congrArg Prod.fst (nodeTick_identity _ _ _)
  | poll t =>
    dsimp only [protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact congrArg Prod.fst (pollBatch_identity _ _ (t : Time))

omit [DecidableEq V] in
theorem duties_self (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) ds :
    (((rho.runDuties v nd ds).1.st).1 hn).envelope.self = (nd.st.1 hn).envelope.self := by
  apply rho.runDuties_invariant (fun st => (st.1 hn).envelope.self = (nd.st.1 hn).envelope.self)
    v ds nd
  · intro st d _ hi
    exact (act_self S epochOf hn st d).trans hi
  · intro st o hs _ hi
    exact (congrArg Prod.fst (recordOwn_identity (st.1 hn) o hs)).trans hi
  · rfl

omit [DecidableEq V] in
/-- Publication coverage follows every actual duty prefix with its evolving seen log. -/
theorem duties_publicationInventory (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) ds
    (hk : (nd.st.1 hn).envelope.self = rho.ownKey v)
    (hq : OwnAttQueue (nd.st.1 hn).envelope)
    (h : AttInventory (AttAvailable nd.seen (nd.st.1 hn)) (nd.st.1 hn).fg) :
    let next := (rho.runDuties v nd ds).1
    AttInventory (AttAvailable next.seen (next.st.1 hn)) (next.st.1 hn).fg := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    rw [rho.runDuties_cons]
    apply ih
    · have he := duties_self S epochOf rho hn v nd [d]
      simpa only [rho.runDuties_cons, rho.runDuties_nil] using he.trans hk
    · have he := ownAttQueue_runDuties S epochOf rho hn v nd [d] hq
      simpa only [rho.runDuties_cons, rho.runDuties_nil] using he
    · exact duty_publicationInventory S epochOf rho hn v nd d hk hq h

omit [DecidableEq V] in
private theorem gossip_publicationInventory (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (h : AttInventory (AttAvailable nd.seen (nd.st.1 hn)) (nd.st.1 hn).fg) :
    let next := (Model.releaseAll _ rho.hash (rho.ownKey v) nd
      (Model.gossipCandidates _ nd.st t)).1
    AttInventory (AttAvailable next.seen (next.st.1 hn)) (next.st.1 hn).fg := by
  apply release_attInventory S epochOf rho hn _ nd _ h
  intro o ho
  obtain ⟨mc, _, rfl⟩ := Model.mem_gossipCandidates.mp ho
  rw (config := { transparency := .default }) [canonicalOwn_iff]
  intro k s hd cs he
  cases he

omit [DecidableEq V] in
theorem tick_publicationInventory (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (hk : (nd.st.1 hn).envelope.self = rho.ownKey v)
    (hq : OwnAttQueue (nd.st.1 hn).envelope)
    (h : AttInventory (AttAvailable nd.seen (nd.st.1 hn)) (nd.st.1 hn).fg) :
    let next := (rho.tick nd v t).1
    AttInventory (AttAvailable next.seen (next.st.1 hn)) (next.st.1 hn).fg := by
  let nd₁ : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock nd.st t
      (Model.mempool rho.inbox v t), nd.seen⟩
  have hi : AttInventory (AttAvailable nd₁.seen (nd₁.st.1 hn)) (nd₁.st.1 hn).fg := by
    apply attInventory_mono h
    intro w hw
    rw (config := { transparency := .default }) [attAvailable_iff] at hw ⊢
    exact hw
  have hq₁ : OwnAttQueue (nd₁.st.1 hn).envelope := by
    rw [ownAttQueue_iff] at hq ⊢
    exact hq
  unfold Model.Run.tick
  split
  · apply gossip_publicationInventory S epochOf rho hn v
    apply duties_publicationInventory S epochOf rho hn v nd₁ _ hk hq₁ hi
  · exact hi

omit [DecidableEq V] in
theorem deliver_publicationInventory (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) o t
    (hk : (nd.st.1 hn).envelope.self = rho.ownKey v)
    (hq : OwnAttQueue (nd.st.1 hn).envelope)
    (h : AttInventory (AttAvailable nd.seen (nd.st.1 hn)) (nd.st.1 hn).fg) :
    let next := (rho.deliver nd v o t).1
    AttInventory (AttAvailable next.seen (next.st.1 hn)) (next.st.1 hn).fg := by
  unfold Model.Run.deliver
  apply gossip_publicationInventory S epochOf rho hn v
  apply duties_publicationInventory S epochOf rho hn v
  · exact (congrArg Prod.fst (process_identity (nd.st.1 hn) o _)).trans hk
  · exact ownAttQueue_process (nd.st.1 hn) o _ hq
  · exact attInventory_process nd.seen (nd.st.1 hn) o _ h

/-- Every attestation in the actual dynasty pool is already published or still
pending in the node's publication queue, without validity or timing assumptions. -/
theorem engine_attInventory (v : V) (i : Nat) :
    AttInventory (AttAvailable (rho.stateBefore i v).seen (stateAt S epochOf rho hn v i))
      (stateAt S epochOf rho hn v i).fg := by
  induction i with
  | zero => exact attInventory_init _ _
  | succ i ih =>
    cases he : rho.events[i]? with
    | none =>
      simpa only [stateAt, Model.Run.stateBefore, List.take_add_one, he,
        Option.toList_none, List.append_nil] using ih
    | some ev =>
      change AttInventory (AttAvailable (rho.stateBefore (i + 1) v).seen
        ((rho.stateBefore (i + 1) v).st.1 hn)) ((rho.stateBefore (i + 1) v).st.1 hn).fg
      rw [rho.stateBefore_succ he]
      cases ev with
      | tick u t =>
        by_cases huv : u = v
        · subst u
          simpa only [Model.Run.step, Function.update_self] using
            tick_publicationInventory S epochOf rho hn v _ t
              (self_eq_ownKey S epochOf rho hn v i) (engine_ownAttQueue S epochOf rho hn v i) ih
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
      | deliver u o t =>
        by_cases huv : u = v
        · subst u
          simpa only [Model.Run.step, Function.update_self] using
            deliver_publicationInventory S epochOf rho hn v _ o t
              (self_eq_ownKey S epochOf rho hn v i) (engine_ownAttQueue S epochOf rho hn v i) ih
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
      | restart u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          exact attInventory_restore _ _ _ _ _ t ih
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih

end Consensus.Goldilocks.Dynasty.Simulation

end
