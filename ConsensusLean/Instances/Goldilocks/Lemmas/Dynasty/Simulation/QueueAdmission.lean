module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.PoolAdmission
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SourceRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedActions
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EngineQueue
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptTiming

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- AC emissions cannot introduce an attestation into the ordinary queue. -/
theorem apply_att_outbox_iff (st : AsChainShape.State sp R binding) origin r
    (a : FG.Att sp.n) :
    .att (encodeAtt a) ∈ (AsChainShape.apply st origin r).envelope.outbox ↔
      .att (encodeAtt a) ∈ st.envelope.outbox := by
  change _ ∈ st.envelope.outbox ++ emitted st.envelope.voteIO r.2 ↔ _
  rw [List.mem_append]
  have hn : Body.att (encodeAtt a) ∉ emitted st.envelope.voteIO r.2 := by
    simp only [emitted, List.mem_flatMap]
    rintro ⟨c, _, hc⟩
    cases c with
    | fg _ => cases hc
    | ac l =>
      obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hc
      cases ownToken st.envelope.voteIO e.msg <;> simp at he
  exact or_iff_left hn

/-- Recording an own publication never creates an ordinary queued row. -/
theorem recordOwn_att_outbox_iff (st : AsChainShape.State sp R binding) o hs
    (a : FG.Att sp.n) :
    .att (encodeAtt a) ∈ (AsChainShape.recordOwn st o hs).envelope.outbox ↔
      .att (encodeAtt a) ∈ st.envelope.outbox := by
  unfold AsChainShape.recordOwn
  split
  · rfl
  · unfold NodeAsChainShape.recordBlock
    split
    · exact apply_att_outbox_iff st none _ a
    · rfl
  · rfl

/-- A row left pending by a poll was pending before it or was actually
admitted by that poll. This tracks admission, not signing alone. -/
theorem pollBatch_pending_admission_origin (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) t (a : FG.Att sp.n)
    (ha : .att (encodeAtt a) ∈ (AsChainShape.pollBatch release st t).1.envelope.outbox) :
    .att (encodeAtt a) ∈ st.envelope.outbox ∨
      .fg (.attestation a) ∈ pollCuts release st := by
  rw [pollBatch_outbox] at ha
  exact pollPrepared_attestation_origin release st a (List.mem_of_mem_drop ha)

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- Own-recording folds cannot introduce ordinary queued rows. -/
theorem releaseAll_pending_origin (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) cs
    (a : FG.Att (Fintype.card V))
    (ha : .att (encodeAtt a) ∈ ((Model.releaseAll _ rho.hash (rho.ownKey v)
      nd cs).1.st.1 hn).envelope.outbox) :
    .att (encodeAtt a) ∈ (nd.st.1 hn).envelope.outbox := by
  by_contra hnmem
  have h := Model.releaseAll_invariant
    (fun st => .att (encodeAtt a) ∉ (st.1 hn).envelope.outbox)
    rho.hash (rho.ownKey v) nd cs (fun st o hs _ h => by
      exact fun ha => h ((recordOwn_att_outbox_iff (st.1 hn) o hs a).mp ha)) hnmem
  exact h ha

omit [DecidableEq V] in
/-- A protocol action introduces a pending row only through an actual
attestation admission cut in that action. -/
theorem act_pending_admission_origin
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State) d
    (a : FG.Att (Fintype.card V))
    (ha : .att (encodeAtt a) ∈
      (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st d).1.1
          hn).envelope.outbox) :
    .att (encodeAtt a) ∈ (st.1 hn).envelope.outbox ∨
      .fg (.attestation a) ∈ actCuts S epochOf hn st d := by
  cases d with
  | act s k => exact Or.inl ha
  | poll n =>
    rw [actCuts_poll]
    dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps] at ha
    rw [dite_eq_left hn] at ha
    dsimp only [AsChainShape.nodeOps] at ha
    exact pollBatch_pending_admission_origin (S.release (pubOf E)) (st.1 hn) _ a ha
  | propose s hs =>
    left
    dsimp only [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps] at ha
    rw [dite_eq_left hn] at ha
    dsimp only [AsChainShape.nodeOps] at ha
    unfold NodeAsChainShape.propose at ha
    dsimp only at ha
    split at ha <;> exact ha
  | pollPropose n =>
    left
    dsimp only [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps] at ha
    rw [dite_eq_left hn] at ha
    dsimp only [AsChainShape.nodeOps] at ha
    unfold NodeAsChainShape.nodeTick at ha
    split at ha
    · exact (apply_att_outbox_iff (st.1 hn) none _ a).mp ha
    · exact ha

omit [DecidableEq V] in
/-- Duty recording preserves the admission provenance of every queued row. -/
theorem dutyStep_pending_admission_origin (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) d
    (a : FG.Att (Fintype.card V))
    (ha : .att (encodeAtt a) ∈ ((rho.dutyStep v nd d).1.st.1 hn).envelope.outbox) :
    .att (encodeAtt a) ∈ (nd.st.1 hn).envelope.outbox ∨
      .fg (.attestation a) ∈ dutyCuts S epochOf rho hn v nd d := by
  rw (config := { transparency := .default }) [rho.dutyStep_eq] at ha
  split at ha
  · rename_i hsel
    have hp := releaseAll_pending_origin S epochOf rho hn v _ _ a ha
    rcases act_pending_admission_origin S epochOf hn nd.st d a hp with hp | hc
    · exact Or.inl hp
    · right
      rw [dutyCuts_eq, ite_eq_left hsel]
      exact List.mem_append_left _ hc
  · exact Or.inl ha

omit [DecidableEq V] in
/-- A duty fold's pending row was pending initially or has a real admission
somewhere in the fold, regardless of its eventual emission position. -/
theorem runDuties_pending_admission_origin (v : V) ds
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (a : FG.Att (Fintype.card V))
    (ha : .att (encodeAtt a) ∈ ((rho.runDuties v nd ds).1.st.1 hn).envelope.outbox) :
    .att (encodeAtt a) ∈ (nd.st.1 hn).envelope.outbox ∨
      .fg (.attestation a) ∈ dutiesCuts S epochOf rho hn v nd ds := by
  induction ds generalizing nd with
  | nil => exact Or.inl ha
  | cons d ds ih =>
    rw [rho.runDuties_cons] at ha
    rw [dutiesCuts_cons]
    rcases ih _ ha with hp | hc
    · rcases dutyStep_pending_admission_origin S epochOf rho hn v nd d a hp with hp | hc
      · exact Or.inl hp
      · exact Or.inr (List.mem_append_left _ hc)
    · exact Or.inr (List.mem_append_right _ hc)

omit [DecidableEq V] in
/-- A released row originates in a native poll; only that poll can emit
attestation bodies among the engine's duty candidates. -/
theorem dutyStep_attestation_poll_origin (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) d
    (a : FG.Att (Fintype.card V))
    (ha : attObj (binding := S.vote) a ∈ (rho.dutyStep v nd d).2) :
    ∃ n, d = .poll n ∧ rho.ownKey v ∈ rho.sel .poll ∧
      (.att (encodeAtt a), []) ∈
        (AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) (n : Time)).2 := by
  rw (config := { transparency := .default }) [rho.dutyStep_eq] at ha
  split at ha
  · rename_i hsel
    have hc := Model.releaseAll_subset _ _ _ _ _ ha
    obtain ⟨m, cs, hm, _, _, he⟩ := rho.mem_signedCandidate.mp hc
    have hmsg : m = .data (.att (encodeAtt a)) := (congrArg Model.Obj.msg he).symm
    have hcs : cs = [] := (congrArg Model.Obj.carried he).symm
    subst m cs
    cases d with
    | poll n =>
      refine ⟨n, rfl, hsel, ?_⟩
      dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps] at hm
      rw [dite_eq_left hn] at hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      cases b with
      | mk b cs =>
        have heq : b = .att (encodeAtt a) ∧ cs = [] := by
          simpa only [Prod.mk.injEq, Model.Msg.data.injEq] using he
        obtain ⟨rfl, rfl⟩ := heq
        exact hb
    | act s k => cases hm
    | propose s hs =>
      dsimp only
          [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps] at hm
      rw [dite_eq_left hn] at hm
      cases hp : ((AsChainShape.nodeOps (S.params (pubOf E) hn)
        (canonicalRegistry (Fintype.card V) epochOf) S.vote (S.sign (pubOf E))
        (S.release (pubOf E))).propose (nd.st.1 hn) s).2 with
      | none =>
        rw [hp] at hm
        cases hm
      | some b =>
        rw [hp] at hm
        have he := List.mem_singleton.mp hm
        cases congrArg Prod.fst he
    | pollPropose n =>
      dsimp only
          [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps,
        AsChainShape.nodeOps] at hm
      rw [dite_eq_left hn] at hm
      cases hm
  · cases ha

omit [DecidableEq V] in
/-- A released row either predates the duty or has an admission in it. -/
theorem dutyStep_attestation_admission_origin (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) d
    (a : FG.Att (Fintype.card V))
    (ha : attObj (binding := S.vote) a ∈ (rho.dutyStep v nd d).2) :
    .att (encodeAtt a) ∈ (nd.st.1 hn).envelope.outbox ∨
      .fg (.attestation a) ∈ dutyCuts S epochOf rho hn v nd d := by
  obtain ⟨n, hd, hsel, he⟩ := dutyStep_attestation_poll_origin S epochOf rho hn v nd d a ha
  rcases pollBatch_attestation_admission_origin (sp := S.params (pubOf E) hn)
      (R := canonicalRegistry (Fintype.card V) epochOf) (binding := S.vote)
      (S.release (pubOf E)) (nd.st.1 hn)
      (n : Time) a he with hp | hc
  · exact Or.inl hp
  · right
    subst d
    rw (config := { transparency := .default }) [dutyCuts_eq]
    rw (config := { transparency := .default }) [ite_eq_left hsel]
    dsimp only
    apply List.mem_append_left
    rw [actCuts_poll]
    exact hc

omit [DecidableEq V] in
/-- Every row published during a duty fold was pending before the fold or
has a genuine admission cut somewhere in the fold. -/
theorem runDuties_attestation_admission_origin (v : V) ds
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (a : FG.Att (Fintype.card V))
    (ha : attObj (binding := S.vote) a ∈ (rho.runDuties v nd ds).2) :
    .att (encodeAtt a) ∈ (nd.st.1 hn).envelope.outbox ∨
      .fg (.attestation a) ∈ dutiesCuts S epochOf rho hn v nd ds := by
  induction ds generalizing nd with
  | nil => cases ha
  | cons d ds ih =>
    rw [rho.runDuties_cons] at ha
    rw [dutiesCuts_cons]
    rcases List.mem_append.mp ha with ha | ha
    · rcases dutyStep_attestation_admission_origin S epochOf rho hn v nd d a ha with hp | hc
      · exact Or.inl hp
      · exact Or.inr (List.mem_append_left _ hc)
    · rcases ih _ ha with hp | hc
      · rcases dutyStep_pending_admission_origin S epochOf rho hn v nd d a hp with hp | hc
        · exact Or.inl hp
        · exact Or.inr (List.mem_append_left _ hc)
      · exact Or.inr (List.mem_append_right _ hc)

omit [DecidableEq V] in
/-- Final gossip is unsigned and cannot account for a signed row release. -/
theorem gossip_not_attestation (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (a : FG.Att (Fintype.card V)) :
    attObj (binding := S.vote) a ∉
      (Model.releaseAll _ rho.hash (rho.ownKey v) nd
        (Model.gossipCandidates _ nd.st t)).2 := by
  intro ha
  obtain ⟨mc, _, he⟩ := Model.mem_gossipCandidates.mp
    (Model.releaseAll_subset _ _ _ _ _ ha)
  cases congrArg Model.Obj.auth he

/-- Every signed row released by an actual tick is locally admitted during
that tick, including rows emitted by later duties than their signing duty. -/
theorem tick_released_attestation_admitted (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) {a : FG.Att (Fintype.card V)}
    (ha : attObj (binding := S.vote) a ∈ rho.releasesAt i) :
    ∃ k, nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey v) k a ∧
      (projectedTrace S epochOf rho hn).time k = t := by
  simp only [Model.Run.releasesAt, he] at ha
  rw (config := { transparency := .default })
    [rho.tick_of_awake _ v t (hv.tick_awake v t (List.mem_of_getElem? he))] at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases runDuties_attestation_admission_origin S epochOf rho hn v _ _ a ha with hp | hc
    · change .att (encodeAtt a) ∈ (stateAt S epochOf rho hn v i).envelope.outbox at hp
      rw [engine_outbox_empty S epochOf rho hn hv] at hp
      cases hp
    · apply timed_attestation_processAt S epochOf rho hn (v := v) he rfl
      rw [timedCutsAt_tick S epochOf rho hn v i t he]
      apply List.mem_map.mpr
      refine ⟨.fg (.attestation a), ?_, rfl⟩
      rw [engineTickCuts_eq, ite_eq_left (hv.tick_awake v t (List.mem_of_getElem? he)),
        dutiesGossipCuts_eq]
      exact List.mem_append_left _ hc
  · exact (gossip_not_attestation S epochOf rho v _ t a ha).elim

private theorem relay_att_outbox (st : Goldilocks.AsChainShape.State sp binding)
    (c : Prop) [Decidable c] o (a : FG.Att sp.n) :
    .att (encodeAtt a) ∈ (Goldilocks.AsChainShape.relayIf st c o).outbox ↔
      .att (encodeAtt a) ∈ st.outbox := by
  unfold Goldilocks.AsChainShape.relayIf
  split <;> rfl

private theorem processOne_att_outbox (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o (a : FG.Att sp.n) :
    .att (encodeAtt a) ∈ (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.outbox ↔
      .att (encodeAtt a) ∈ st.envelope.outbox := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [relay_att_outbox]
    exact apply_att_outbox_iff _ _ _ a
  · exact apply_att_outbox_iff _ _ _ a
  · dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [relay_att_outbox]
    exact apply_att_outbox_iff _ _ _ a
  · rfl

mutual
private theorem visit_att_outbox (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) (a : FG.Att sp.n) :
    .att (encodeAtt a) ∈ (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.outbox ↔
      .att (encodeAtt a) ∈ st.envelope.outbox := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_att_outbox io hs st _ a
    · exact (visitList_att_outbox io hs _ cs a).trans (processOne_att_outbox io hs st _ a)

private theorem visitList_att_outbox (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding)) (a : FG.Att sp.n) :
    .att (encodeAtt a) ∈ (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope.outbox ↔
      .att (encodeAtt a) ∈ st.envelope.outbox := by
  cases os with
  | nil => rfl
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact (visitList_att_outbox io hs _ os a).trans (visit_att_outbox io hs st o a)
end

/-- Recursive receipt processing does not manufacture ordinary queued rows. -/
theorem process_att_outbox_iff (st : AsChainShape.State sp R binding) o hs
    (a : FG.Att sp.n) :
    .att (encodeAtt a) ∈ (AsChainShape.process st o hs).envelope.outbox ↔
      .att (encodeAtt a) ∈ st.envelope.outbox :=
  visit_att_outbox st.envelope.voteIO hs st o a

/-- Delivery-triggered publications have actual local admission at the
receipt clock, rather than a fictitious second network receipt. -/
theorem delivery_released_attestation_admitted (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time} {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o t)) {a : FG.Att (Fintype.card V)}
    (ha : attObj (binding := S.vote) a ∈ rho.releasesAt i) :
    ∃ k, nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey v) k a ∧
      (projectedTrace S epochOf rho hn).time k = t := by
  simp only [Model.Run.releasesAt, he] at ha
  unfold Model.Run.deliver at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases runDuties_attestation_admission_origin S epochOf rho hn v _ _ a ha with hp | hc
    · change .att (encodeAtt a) ∈ (AsChainShape.process (stateAt S epochOf rho hn v i)
        o (Model.digests rho.hash o)).envelope.outbox at hp
      rw (config := { transparency := .default })
        [process_att_outbox_iff, engine_outbox_empty S epochOf rho hn hv] at hp
      cases hp
    · apply timed_attestation_processAt S epochOf rho hn (v := v) he rfl
      rw [timedCutsAt_deliver S epochOf rho hn v i t o he, receipt_clock_eq S epochOf rho hn hv he]
      apply List.mem_map.mpr
      refine ⟨.fg (.attestation a), List.mem_append_right _ ?_, rfl⟩
      rw [dutiesGossipCuts_eq]
      exact List.mem_append_left _ hc
  · exact (gossip_not_attestation S epochOf rho v _ t a ha).elim

end Consensus.Goldilocks.Dynasty.Simulation

end
