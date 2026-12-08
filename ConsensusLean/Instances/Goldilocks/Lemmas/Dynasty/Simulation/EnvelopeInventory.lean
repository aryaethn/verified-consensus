module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Outbox
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Envelope
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Clock
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.ClientStep

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Both delayed and immediately queued attestations belong to the envelope's key. -/
def OwnAttQueue (st : Goldilocks.AsChainShape.State sp binding) : Prop :=
  (∀ w, Body.att w ∈ st.outbox → ∃ a : FG.Att sp.n,
    w = encodeAtt a ∧ a.val = st.self) ∧
  ∀ a ∈ st.held, a.val = st.self

theorem ownAttQueue_iff (st : Goldilocks.AsChainShape.State sp binding) :
    OwnAttQueue st ↔
      (∀ w, Body.att w ∈ st.outbox → ∃ a : FG.Att sp.n,
        w = encodeAtt a ∧ a.val = st.self) ∧
      ∀ a ∈ st.held, a.val = st.self := by rfl

private theorem emitted_no_att (io : VoteAuth sp.n binding)
    (cs : List (Cut (goldilocksNode sp))) (a : WireAtt) :
    Body.att a ∉ emitted io cs := by
  simp only [emitted, List.mem_flatMap]
  rintro ⟨c, _, hc⟩
  cases c with
  | fg _ => exact List.not_mem_nil hc
  | ac l =>
    obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hc
    cases ownToken io e.msg <;> simp at he

/-- Native AC emissions contain votes only, so handler application preserves attestation keys. -/
theorem ownAttQueue_apply (st : AsChainShape.State sp R binding) origin r
    (h : OwnAttQueue st.envelope) :
    OwnAttQueue (AsChainShape.apply st origin r).envelope := by
  constructor
  · intro w hw
    change Body.att w ∈ st.envelope.outbox ++ emitted st.envelope.voteIO r.2 at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact h.1 w hw
    · exact False.elim (emitted_no_att _ _ _ hw)
  · exact h.2

theorem ownAttQueue_propose (st : AsChainShape.State sp R binding) sign release s
    (h : OwnAttQueue st.envelope) :
    OwnAttQueue (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st s).1.envelope := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> exact h

theorem ownAttQueue_nodeTick (st : AsChainShape.State sp R binding) sign release
    (h : OwnAttQueue st.envelope) :
    OwnAttQueue (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).envelope := by
  classical
  unfold NodeAsChainShape.nodeTick
  split
  · exact ownAttQueue_apply st none _ h
  · exact h

private theorem ownAttQueue_relay (st : Goldilocks.AsChainShape.State sp binding)
    (c : Prop) [Decidable c] (o : Wire sp.n binding) (h : OwnAttQueue st) :
    OwnAttQueue (Goldilocks.AsChainShape.relayIf st c o) := by
  unfold Goldilocks.AsChainShape.relayIf
  split <;> exact h

theorem ownAttQueue_processOne (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o (h : OwnAttQueue st.envelope) :
    OwnAttQueue (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  unfold NodeAsChainShape.processOne
  split <;> (try exact h)
  all_goals dsimp only [AsChainShape.adapter]
  all_goals first
    | exact ownAttQueue_apply _ _ _ h
    | exact ownAttQueue_relay _ _ _ (ownAttQueue_apply _ _ _ h)

mutual
theorem ownAttQueue_visit (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (h : OwnAttQueue st.envelope) :
    OwnAttQueue (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact ownAttQueue_processOne io hs st _ h
    · exact ownAttQueue_visitList io hs _ cs (ownAttQueue_processOne io hs st _ h)

theorem ownAttQueue_visitList (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding))
    (h : OwnAttQueue st.envelope) :
    OwnAttQueue (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact ownAttQueue_visitList io hs _ os (ownAttQueue_visit io hs st o h)
end

theorem ownAttQueue_process (st : AsChainShape.State sp R binding) o hs
    (h : OwnAttQueue st.envelope) :
    OwnAttQueue (AsChainShape.process st o hs).envelope :=
  ownAttQueue_visit _ hs st o h

theorem ownAttQueue_recordOwn (st : AsChainShape.State sp R binding) o hs
    (h : OwnAttQueue st.envelope) :
    OwnAttQueue (AsChainShape.recordOwn st o hs).envelope := by
  classical
  unfold AsChainShape.recordOwn
  split
  · exact h
  · unfold NodeAsChainShape.recordBlock
    split
    · exact ownAttQueue_apply _ _ _ h
    · exact h
  · exact h

/-- Restart cannot change the queued signer when it reinstalls the same engine key. -/
theorem ownAttQueue_restore (st : AsChainShape.State sp R binding) sign release k t
    (hk : k = st.envelope.self) (h : OwnAttQueue st.envelope) :
    OwnAttQueue (NodeAsChainShape.restore (AsChainShape.adapter sign release) k st t).envelope := by
  subst k
  unfold NodeAsChainShape.restore
  dsimp only [AsChainShape.adapter]
  exact ownAttQueue_apply _ none _ h

/-- FG signing preserves the queued signer invariant on either release-schedule branch. -/
theorem ownAttQueue_fgUpdate (st : AsChainShape.State sp R binding) sign release
    (h : OwnAttQueue st.envelope) :
    OwnAttQueue (NodeAsChainShape.fgUpdate
      (AsChainShape.adapter sign release) st).envelope := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · exact h
  · split
    · exact h
    · rename_i b a record hatt
      have hv : a.val = st.envelope.self :=
        (FG.Record.createAtt_some (by
          simpa only [Goldilocks.Store.attest, AsChainShape.adapter] using hatt)).1
      dsimp only [AsChainShape.adapter]
      split
      · constructor
        · intro w hw
          rcases List.mem_append.mp hw with hw | hw
          · exact h.1 w hw
          · have he := Body.att.inj (List.mem_singleton.mp hw)
            exact ⟨a, he, hv⟩
        · exact h.2
      · constructor
        · exact h.1
        · intro a' ha
          rcases List.mem_append.mp ha with ha | ha
          · exact h.2 a' ha
          · exact (List.mem_singleton.mp ha) ▸ hv

/-- Flushing delayed attestations changes neither the signer nor the ordinary queue. -/
theorem ownAttQueue_pollAdmitted (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (h : OwnAttQueue st.envelope) :
    OwnAttQueue (pollAdmitted release st).envelope := by
  rw [pollAdmitted_eq]
  split
  · exact ⟨h.1, fun _ ha => False.elim (List.not_mem_nil ha)⟩
  · exact h

theorem ownAttQueue_pollPrepared (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (h : OwnAttQueue st.envelope) :
    OwnAttQueue (pollPrepared release st).envelope := by
  rw [pollPrepared_eq]
  dsimp only
  split
  · exact ownAttQueue_fgUpdate _ _ _ (ownAttQueue_pollAdmitted release st h)
  · exact ownAttQueue_pollAdmitted release st h

/-- Draining a native batch cannot introduce an attestation from another signer. -/
theorem ownAttQueue_pollBatch (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) t (h : OwnAttQueue st.envelope) :
    OwnAttQueue (AsChainShape.pollBatch release st t).1.envelope := by
  have hp := ownAttQueue_pollPrepared release st h
  have hk : (AsChainShape.pollBatch release st t).1.envelope.self =
      (pollPrepared release st).envelope.self := by
    rw [pollPrepared_eq, pollAdmitted_eq]
    rfl
  have hh : (AsChainShape.pollBatch release st t).1.envelope.held =
      (pollPrepared release st).envelope.held := by
    rw [pollPrepared_eq, pollAdmitted_eq]
    rfl
  rw [ownAttQueue_iff, hk, hh]
  exact ⟨fun w hw => hp.1 w (List.mem_of_mem_drop (pollBatch_outbox release st t ▸ hw)), hp.2⟩

/-- Every attestation emitted by a native batch has the envelope's own signer,
including the delayed attestations appended after ordinary and forwarding bodies. -/
theorem pollBatch_att_val (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) t (h : OwnAttQueue st.envelope)
    (a : FG.Att sp.n) (cs : List (Wire sp.n binding))
    (he : (.att (encodeAtt a), cs) ∈ (AsChainShape.pollBatch release st t).2) :
    a.val = st.envelope.self ∧ cs = [] := by
  have hp := ownAttQueue_pollPrepared release st h
  have hk : (pollPrepared release st).envelope.self = st.envelope.self := by
    rw [pollPrepared_eq]
    dsimp only
    split
    · exact (congrArg Prod.fst (fgUpdate_identity _ _ _)).trans (by
        rw [pollAdmitted_eq]; split <;> rfl)
    · rw [pollAdmitted_eq]; split <;> rfl
  have heq : (AsChainShape.pollBatch release st t).2 =
      ((pollPrepared release st).envelope.outbox.head?.map (fun b => (b, []))).toList ++
      (st.envelope.forwards.map fun p => (.forward p.1, p.2)) ++
      (st.envelope.voteForwards.map fun p => (.voteForward p.1 (encodeVote p.2.1), [p.2.2])) ++
      (if release st.envelope.self st.envelope.now && st.envelope.ticked then
        st.envelope.held.map fun a => (.att (encodeAtt a), []) else []) := by
    rw [pollPrepared_eq, pollAdmitted_eq]
    rfl
  rw [heq] at he
  simp only [List.mem_append] at he
  rcases he with ((he | he) | he) | he
  · obtain ⟨body, hb, he⟩ := Option.mem_toList.mp he |> Option.mem_map.mp
    have he' := Prod.mk.inj he
    obtain ⟨b, hb', hv⟩ := hp.1 _ (he'.1 ▸ List.mem_of_head? hb)
    have hab : a = b := by
      have hd := congrArg (decodeAtt sp.n) hb'
      simpa only [Goldilocks.Simulation.decodeAtt_encodeAtt, Option.some.injEq] using hd
    exact ⟨hab ▸ hv.trans hk, he'.2.symm⟩
  · obtain ⟨p, _, he⟩ := List.mem_map.mp he
    cases he
  · obtain ⟨p, _, he⟩ := List.mem_map.mp he
    cases he
  · split at he
    · obtain ⟨b, hb, he⟩ := List.mem_map.mp he
      have he' := Prod.mk.inj he
      have hab : b = a := by
        have hd := congrArg (decodeAtt sp.n) (Body.att.inj he'.1)
        simpa only [Goldilocks.Simulation.decodeAtt_encodeAtt, Option.some.injEq] using hd
      exact ⟨hab ▸ h.2 b hb, he'.2.symm⟩
    · exact False.elim (List.not_mem_nil he)

open Shape
open Consensus.Model (pubOf protoOf)

private theorem pollBatch_candidates (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) t :
    (AsChainShape.pollBatch release st t).2 =
      ((pollPrepared release st).envelope.outbox.head?.map (fun b => (b, []))).toList ++
      (st.envelope.forwards.map fun p => (.forward p.1, p.2)) ++
      (st.envelope.voteForwards.map fun p => (.voteForward p.1 (encodeVote p.2.1), [p.2.2])) ++
      (if release st.envelope.self st.envelope.now && st.envelope.ticked then
        st.envelope.held.map fun a => (.att (encodeAtt a), []) else []) := by
  rw [pollPrepared_eq, pollAdmitted_eq]
  rfl

theorem pollBatch_att_of_head (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) t (a : FG.Att sp.n)
    (ha : (pollPrepared release st).envelope.outbox.head? = some (.att (encodeAtt a))) :
    (.att (encodeAtt a), []) ∈ (AsChainShape.pollBatch release st t).2 := by
  rw [pollBatch_candidates]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  simp only [ha, Option.map_some, Option.toList_some, List.mem_singleton]

theorem pollBatch_att_of_held (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) t
    (hf : release st.envelope.self st.envelope.now && st.envelope.ticked = true)
    (a : FG.Att sp.n) (ha : a ∈ st.envelope.held) :
    (.att (encodeAtt a), []) ∈ (AsChainShape.pollBatch release st t).2 := by
  rw [pollBatch_candidates]
  apply List.mem_append_right
  have hf' : (release st.envelope.self st.envelope.now && st.envelope.ticked) = true := by
    simpa using hf
  simp only [hf', ite_true]
  exact List.mem_map.mpr ⟨a, ha, rfl⟩

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
theorem ownAttQueue_act
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : OwnAttQueue (st.1 hn).envelope) :
    OwnAttQueue
      (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st d).1.1
          hn).envelope := by
  cases d with
  | act s k => exact h
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact ownAttQueue_propose _ _ _ s h
  | pollPropose t =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact ownAttQueue_nodeTick _ _ _ h
  | poll t =>
    dsimp only [protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact ownAttQueue_pollBatch _ _ (t : Time) h

omit [DecidableEq V] in
/-- The envelope invariant follows the actual engine duty fold, including released own blocks. -/
theorem ownAttQueue_runDuties (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (h : OwnAttQueue (nd.st.1 hn).envelope) :
    OwnAttQueue (((rho.runDuties v nd ds).1.st).1 hn).envelope := by
  apply rho.runDuties_invariant (fun st => OwnAttQueue (st.1 hn).envelope) v ds nd
  · intro st d _ hi
    exact ownAttQueue_act S epochOf hn st d hi
  · intro st o hs _ hi
    exact ownAttQueue_recordOwn (st.1 hn) o hs hi
  · exact h

omit [DecidableEq V] in
theorem ownAttQueue_tick (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (h : OwnAttQueue (nd.st.1 hn).envelope) :
    OwnAttQueue ((rho.tick nd v t).1.st.1 hn).envelope := by
  apply rho.tick_invariant (fun st => OwnAttQueue (st.1 hn).envelope) nd v t
  · intro st d _ hi
    exact ownAttQueue_act S epochOf hn st d hi
  · intro st o hs _ hi
    exact ownAttQueue_recordOwn (st.1 hn) o hs hi
  · exact h

omit [DecidableEq V] in
theorem ownAttQueue_deliver (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) o t
    (h : OwnAttQueue (nd.st.1 hn).envelope) :
    OwnAttQueue ((rho.deliver nd v o t).1.st.1 hn).envelope := by
  apply rho.deliver_invariant (fun st => OwnAttQueue (st.1 hn).envelope) nd v o t
  · intro st d _ hi
    exact ownAttQueue_act S epochOf hn st d hi
  · intro st o hs _ hi
    exact ownAttQueue_recordOwn (st.1 hn) o hs hi
  · exact ownAttQueue_process (nd.st.1 hn) o _ h

/-- Envelope-only history: every pending attestation at an actual engine boundary
belongs to that node. Native state reconstruction remains in the timed history. -/
theorem engine_ownAttQueue (v : V) (i : Nat) :
    OwnAttQueue (stateAt S epochOf rho hn v i).envelope := by
  induction i with
  | zero => exact ⟨fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | succ i ih =>
    cases he : rho.events[i]? with
    | none =>
      simpa only [stateAt, Model.Run.stateBefore, List.take_add_one, he,
        Option.toList_none, List.append_nil] using ih
    | some ev =>
      rw [show stateAt S epochOf rho hn v (i + 1) = (rho.step (rho.stateBefore i) ev v).st.1 hn
        from congrArg (fun w => (w v).st.1 hn) (rho.stateBefore_succ he)]
      cases ev with
      | tick u t =>
        by_cases huv : u = v
        · subst u
          simpa only [Model.Run.step, Function.update_self] using
            ownAttQueue_tick S epochOf rho hn v _ t ih
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
      | deliver u o t =>
        by_cases huv : u = v
        · subst u
          simpa only [Model.Run.step, Function.update_self] using
            ownAttQueue_deliver S epochOf rho hn v _ o t ih
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
      | restart u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          exact ownAttQueue_restore _ _ _ _ t (self_eq_ownKey S epochOf rho hn v i).symm ih
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih

omit [DecidableEq V] in
/-- The native queue invariant discharges a poll's emitted-attestation signer premise. -/
theorem poll_att_seen_of_queue (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        (t : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hk : (nd.st.1 hn).envelope.self = rho.ownKey v)
    (hq : OwnAttQueue (nd.st.1 hn).envelope) (a : FG.Att (Fintype.card V))
    (he : (.att (encodeAtt a), []) ∈
      (AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) (t : Time)).2) :
    attObj a ∈ Model.closure (rho.dutyStep v nd (.poll t)).1.seen := by
  exact poll_att_seen S epochOf rho hn v nd t hsel a
    ((pollBatch_att_val _ _ _ hq a [] he).1.trans hk) he

end Consensus.Goldilocks.Dynasty.Simulation

end
