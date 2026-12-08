module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.AttestationReceipt
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SourceRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSignSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedActions
import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.GenericPremises
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.ClientStep

public section

/-! # Local signed-row admission

Immediate signing and delayed held-row flushing both produce real admission
cuts. The indexed bridge retains the admission clock for deadline transport.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Pool growth through the selected FG law is a real row-processing call:
either direct attestation processing or accepted payload membership. -/
theorem fgStep_new_attestation_origin {p : Params} {ACP : Type}
    {law : OnBlockLaw p ACP} {self : Fin p.n} {st next : FGState p ACP}
    {l : FGLabel p ACP} {a : FG.Att p.n}
    (hs : FGLabel.StepWith law self st l next)
    (hpre : a ∉ st.1.atts) (hpost : a ∈ next.1.atts) :
    l = .attestation a ∨ ∃ B, l = .block B true ∧ a ∈ B.fgPayload := by
  cases l with
  | attestation b =>
    rw [hs] at hpost
    rcases (Goldilocks.Store.onAttestation_fields st.1 b).2.2 a hpost with ha | ha
    · exact (hpre ha).elim
    · subst b; exact Or.inl rfl
  | attest B signed => exact (hpre (hs.1 ▸ hpost)).elim
  | block B accepted =>
    rcases hs with ⟨rfl, hb, _⟩ | ⟨rfl, _, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, _, ha⟩ := Goldilocks.Store.onBlock_fieldsWith hb
      rcases ha a hpost with ha | ha
      · exact (hpre ha).elim
      · exact Or.inr ⟨B, rfl, ha⟩
    · exact (hpre hpost).elim

/-- A released fresh signature is locally admitted by the same update. -/
theorem updateAdmissions_signed (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) {B : Blk sp} {a : FG.Att sp.n}
    {record : FG.Record}
    (htarget : ((goldilocksNode sp).toFG st.node.ac st.node.fg.toStore.toFrame
      st.envelope.now).2 = some B)
    (hsign : st.node.fg.toStore.attest st.node.record st.envelope.self B =
      some (a, record))
    (hrelease : release st.envelope.self st.envelope.now = true) :
    .fg (.attestation a) ∈ updateAdmissions release st := by
  rw [updateAdmissions_eq]
  dsimp only
  change (AC.acToFG sp st.node.ac st.node.fg.toStore.toFrame st.envelope.now).2 =
    some B at htarget
  simp only [htarget, hsign, hrelease, ↓reduceIte, List.mem_singleton]

/-- When release is enabled, every successful signing poll also admits its
row locally. This is independent of when the ordinary queue emits it. -/
theorem pollCuts_signed_admitted (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) {B : Blk sp} {a : FG.Att sp.n}
    (hc : .fg (.attest B (some a)) ∈ pollCuts release st)
    (hr : release st.envelope.self st.envelope.now = true) :
    .fg (.attestation a) ∈ pollCuts release st := by
  obtain ⟨hdue, hsign⟩ := pollCuts_signed_origin release st hc
  obtain ⟨htarget, record, hsig⟩ := updateCuts_signed_origin _ hsign
  rw [pollCuts_eq]
  apply List.mem_append_right
  rw [ite_eq_left hdue]
  apply List.mem_append_right
  apply updateAdmissions_signed release _ htarget hsig
  have hi := afterFlush_identity release st
  have hs := congrArg Prod.fst hi
  have ht := congrArg Prod.snd hi
  dsimp only at hs ht
  rw [hs, ht]
  exact hr

/-- Successful poll signatures belong to the poll state's own key. -/
theorem pollCuts_signed_val (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) {B : Blk sp} {a : FG.Att sp.n}
    (hc : .fg (.attest B (some a)) ∈ pollCuts release st) :
    a.val = st.envelope.self := by
  obtain ⟨_, hsign⟩ := pollCuts_signed_origin release st hc
  obtain ⟨_, record, hsig⟩ := updateCuts_signed_origin _ hsign
  have hv := (FG.Record.createAtt_some (by
    simpa only [Goldilocks.Store.attest] using hsig)).1
  have hi := congrArg Prod.fst (afterFlush_identity release st)
  exact hv.trans hi

/-- Delayed rows are admitted when a ticked poll flushes the held queue. -/
theorem pollCuts_held_attestation (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) {a : FG.Att sp.n}
    (ha : a ∈ st.envelope.held)
    (hrelease : release st.envelope.self st.envelope.now = true)
    (hticked : st.envelope.ticked = true) :
    .fg (.attestation a) ∈ pollCuts release st := by
  simp only [pollCuts_eq, hrelease, hticked, Bool.and_self, ↓reduceIte]
  apply List.mem_append_left
  have mem_admission (as : List (FG.Att sp.n)) (ha : a ∈ as) :
      Cut.fg (A := goldilocksNode sp) (.attestation a) ∈ admissionCuts as := by
    induction as with
    | nil => cases ha
    | cons b as ih =>
      rw [admissionCuts_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih ha)
  exact mem_admission _ ha

/-- An attestation in the prepared queue is either an older pending row or
is locally admitted by this poll's source update. -/
theorem pollPrepared_attestation_origin (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (a : FG.Att sp.n)
    (hm : .att (encodeAtt a) ∈ (pollPrepared release st).envelope.outbox) :
    .att (encodeAtt a) ∈ st.envelope.outbox ∨
      .fg (.attestation a) ∈ pollCuts release st := by
  by_cases hold : .att (encodeAtt a) ∈ st.envelope.outbox
  · exact Or.inl hold
  · apply Or.inr
    rw [pollPrepared_eq] at hm
    dsimp only at hm
    by_cases hd : (pollAdmitted release st).envelope.fgDue = true
    · rw [ite_eq_left hd] at hm
      obtain ⟨B, record, htarget, hsign, hrelease⟩ :=
        fgUpdate_att_outbox_origin release _ (by rwa [pollAdmitted_outbox]) hm
      have heq : afterFlush release st = pollAdmitted release st := by
        rw [afterFlush_eq, pollAdmitted_eq]
      rw [pollCuts_eq]
      apply List.mem_append_right
      rw [heq, ite_eq_left hd]
      exact List.mem_append_right _ (updateAdmissions_signed release _ htarget hsign hrelease)
    · rw [ite_eq_right hd, pollAdmitted_outbox] at hm
      exact (hold hm).elim

/-- A poll's emitted row is either an older pending row or is locally
admitted now. An older publication is not falsely assigned a new admission. -/
theorem pollBatch_attestation_admission_origin (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (t : Time) (a : FG.Att sp.n)
    (hemit : (.att (encodeAtt a), []) ∈ (AsChainShape.pollBatch release st t).2) :
    .att (encodeAtt a) ∈ st.envelope.outbox ∨
      .fg (.attestation a) ∈ pollCuts release st := by
  rcases pollBatch_att_origin release st t a hemit with hhead | ⟨hflush, hheld⟩
  · exact pollPrepared_attestation_origin release st a (List.mem_of_head? hhead)
  · have h : release st.envelope.self st.envelope.now = true ∧
        st.envelope.ticked = true := by simpa only [Bool.and_eq_true] using hflush
    exact Or.inr (pollCuts_held_attestation release st hheld h.1 h.2)

/-- With an empty incoming ordinary queue, every emitted row is admitted
by that poll: either it is flushed from held or freshly signed there. -/
theorem pollCuts_of_emitted_attestation (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (t : Time) (a : FG.Att sp.n)
    (hqueue : st.envelope.outbox = [])
    (hemit : (.att (encodeAtt a), []) ∈ (AsChainShape.pollBatch release st t).2) :
    .fg (.attestation a) ∈ pollCuts release st := by
  rcases pollBatch_attestation_admission_origin release st t a hemit with hold | hadmit
  · rw [hqueue] at hold
    cases hold
  · exact hadmit

/-- An attestation emitted by either poll of the native two-poll prefix
has a real admission in that prefix when no older row was pending. -/
theorem two_polls_attestation_admitted (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (t t' : Time) (a : FG.Att sp.n)
    (hqueue : st.envelope.outbox = [])
    (hemit : (.att (encodeAtt a), []) ∈ (AsChainShape.pollBatch release st t).2 ∨
      (.att (encodeAtt a), []) ∈
        (AsChainShape.pollBatch release (AsChainShape.pollBatch release st t).1 t').2) :
    .fg (.attestation a) ∈ pollCuts release st ∨
      .fg (.attestation a) ∈ pollCuts release (AsChainShape.pollBatch release st t).1 := by
  rcases hemit with hfirst | hsecond
  · exact Or.inl (pollCuts_of_emitted_attestation release st t a hqueue hfirst)
  · rcases pollBatch_attestation_admission_origin release _ t' a hsecond with hold | hadmit
    · rw [pollBatch_outbox] at hold
      rcases pollPrepared_attestation_origin release st a (List.mem_of_mem_drop hold) with
        hold | hadmit
      · rw [hqueue] at hold
        cases hold
      · exact Or.inl hadmit
    · exact Or.inr hadmit

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- Every scheduled duty prefix retains the exact signer and handler clock. -/
theorem runDuties_identity (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) ds :
    let post := (rho.runDuties v nd ds).1.st.1 hn
    (post.envelope.self, post.envelope.now) =
      ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now) := by
  apply rho.runDuties_invariant (fun st =>
    ((st.1 hn).envelope.self, (st.1 hn).envelope.now) =
      ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now))
  · intro st d _ hi
    cases d with
    | act s k => exact hi
    | propose s hs =>
      dsimp only
          [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      exact (propose_identity _ _ _ s).trans hi
    | pollPropose n =>
      dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      exact (nodeTick_identity _ _ _).trans hi
    | poll n =>
      dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      exact (pollBatch_identity _ _ (n : Time)).trans hi
  · intro st o hd _ hi
    exact (recordOwn_identity (st.1 hn) o hd).trans hi
  · rfl

/-- An arbitrary projected signing witness identifies the actual engine
tick and the precise scheduled poll prefix which produced the signature. -/
theorem projectedTrace_sign_poll_origin (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).SignAt y k a) :
    ∃ i t pre post n B,
      rho.events[i]? = some (.tick (rho.key y) t) ∧
      (projectedTrace S epochOf rho hn).time k = t ∧
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t =
        pre ++ .poll n :: post ∧
      y ∈ rho.sel .poll ∧
      .fg (.attest B (some a)) ∈ pollCuts (S.release (pubOf E))
        ((rho.runDuties (rho.key y)
          ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
            (rho.stateBefore i (rho.key y)).st t (Model.mempool rho.inbox (rho.key y) t),
            (rho.stateBefore i (rho.key y)).seen⟩ pre).1.st.1 hn) := by
  obtain ⟨B, hc⟩ := hc
  obtain ⟨i, t, he, ht, hm⟩ := nativeTrace_sign_tick S epochOf rho hn hv
    ((projectedTrace_callAt S epochOf rho hn _ _ _).mp hc)
  obtain ⟨pre, post, n, hds, hsel, hpoll⟩ := tick_signed_poll_origin S epochOf rho hn he hm
  refine ⟨i, t, pre, post, n, B, he, ?_, hds, ?_, hpoll⟩
  · rw [projectedTrace_time]; exact ht
  · change rho.key.symm (rho.key y) ∈ rho.sel .poll at hsel
    simpa only [rho.key.symm_apply_apply] using hsel

/-- Pool growth at an arbitrary actual projected FG cut has the same
processing provenance as explicit receipt or accepted payload processing. -/
theorem projectedTrace_admission_processAt
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    {l : FGLabel (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    (hc : (projectedTrace S epochOf rho hn).CallAt y k (.fg l))
    (hpre : a ∉ ((projectedTrace S epochOf rho hn).state y k).fg.atts)
    (hpost : a ∈ ((projectedTrace S epochOf rho hn).post k).fg.atts) :
    (projectedTrace S epochOf rho hn).ProcessAttAt y k a := by
  have hcall := (nativeFGTrace_callAt S epochOf rho hn y k l).mpr
    ((projectedTrace_callAt S epochOf rho hn _ _ _).mp hc)
  have hs := nativeFGTrace_exec S epochOf rho hn hcall.2
  rw [hcall.1] at hs
  have hpre' : a ∉ ((nativeFGTrace S epochOf rho hn).state y k).1.atts := by
    rw [nativeFGTrace_state]
    rw [projectedTrace_state, project_eq] at hpre
    exact hpre
  have hpost' : a ∈ ((nativeFGTrace S epochOf rho hn).post k).1.atts := by
    rw [nativeFGTrace_post]
    rw [projectedTrace_post, project_eq] at hpost
    exact hpost
  rcases fgStep_new_attestation_origin hs hpre' hpost' with rfl | ⟨B, rfl, ha⟩
  · exact Or.inl hc
  · exact Or.inr ⟨B, hc, ha⟩

/-- The arbitrary send-or-admit predicate has no extra pool-growth cases:
it is actual signing or actual attestation processing at the same cut. -/
theorem projectedTrace_sendOrAdmitAtt_origin
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).SendOrAdmitAttAt y k a) :
    (projectedTrace S epochOf rho hn).SignAt y k a ∨
      (projectedTrace S epochOf rho hn).ProcessAttAt y k a := by
  rcases hc with hsign | ⟨l, hcall, hpre, hpost⟩
  · exact Or.inl hsign
  · exact Or.inr (projectedTrace_admission_processAt S epochOf rho hn hcall hpre hpost)

/-- Local admission supplies the same indexed processing contract as receipt.
It does not replace a self-release by a fictitious network delivery. -/
theorem timed_attestation_processAt {v : V} {i : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) (hv : e.node = v)
    {a : FG.Att (Fintype.card V)} {t : Time}
    (hm : (t, .fg (.attestation a)) ∈ timedCutsAt S epochOf rho hn v i) :
    ∃ k, nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey v) k a ∧
      (projectedTrace S epochOf rho hn).time k = t := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  subst v
  have ht := nativeTrace_at S epochOf rho hn he hj
  refine ⟨nativeCutMap S epochOf rho hn i + j, Nat.le_add_right _ _, ?_, ?_, ?_⟩
  · rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he]
    have := (List.getElem?_eq_some_iff.mp hj).1
    omega
  · exact Or.inl ((projectedTrace_callAt S epochOf rho hn _ _ _).mpr
      ⟨ht.1, ht.2.2.2.2.1⟩)
  · rw [projectedTrace_time]
    exact ht.2.1

/-- Admission inside a strictly earlier engine event meets the reader's
indexed service contract when its own clock meets the strict source budget. -/
theorem timed_attestation_deliveredBy {v : V} {i r : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) (hv : e.node = v)
    {a : FG.Att (Fintype.card V)} {t τ ΔF : Time}
    (hm : (t, .fg (.attestation a)) ∈ timedCutsAt S epochOf rho hn v i)
    (hir : i < r) (ht : t < τ + ΔF) :
    (projectedTrace S epochOf rho hn).AttDeliveredBy (rho.ownKey v)
      (nativeCutMap S epochOf rho hn r) τ ΔF a := by
  obtain ⟨k, _, hk, ha, htime⟩ := timed_attestation_processAt S epochOf rho hn he hv hm
  refine ⟨k, (hk.trans_le (nativeCutMap_mono S epochOf rho hn hir)).le, ha, ?_⟩
  exact (htime ▸ ht).trans_le (RunTrace.self_add_le_deadline _ _ _ _ _)

omit [DecidableEq V] in
/-- A cut at a scheduled duty prefix is a cut of the full duty fold. -/
theorem dutiesCuts_mem_at_prefix (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (pre post : List
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hc : c ∈ dutyCuts S epochOf rho hn v (rho.runDuties v nd pre).1 d) :
    c ∈ dutiesCuts S epochOf rho hn v nd (pre ++ d :: post) := by
  induction pre generalizing nd with
  | nil =>
    rw [List.nil_append, rho.runDuties_nil] at *
    rw [dutiesCuts_cons]
    exact List.mem_append_left _ hc
  | cons a pre ih =>
    rw [List.cons_append, dutiesCuts_cons]
    apply List.mem_append_right
    apply ih
    simpa only [rho.runDuties_cons] using hc

/-- A native poll's local admission is present in the actual tick history,
not just in an isolated handler's cut list. -/
theorem tick_poll_attestation_processAt (hvalid : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) (n : Nat)
    (pre post : List
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (hschedule :
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t =
      pre ++ .poll n :: post)
    (hsel : rho.ownKey v ∈ rho.sel .poll) {a : FG.Att (Fintype.card V)}
    (hadmit : let nd := (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1
      .fg (.attestation a) ∈ pollCuts (S.release (pubOf E)) (nd.st.1 hn)) :
    ∃ k, nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey v) k a ∧
      (projectedTrace S epochOf rho hn).time k = t := by
  apply timed_attestation_processAt S epochOf rho hn (v := v) he rfl
  rw [timedCutsAt_tick S epochOf rho hn v i t he]
  apply List.mem_map.mpr
  refine ⟨.fg (.attestation a), ?_, rfl⟩
  rw [engineTickCuts_eq, ite_eq_left
    (hvalid.tick_awake v t (List.mem_of_getElem? he)), dutiesGossipCuts_eq]
  apply List.mem_append_left
  rw [hschedule]
  apply dutiesCuts_mem_at_prefix
  rw (config := { transparency := .default }) [dutyCuts_eq, ite_eq_left hsel]
  apply List.mem_append_left
  rw [actCuts_poll]
  exact hadmit

/-- An arbitrary successful native signature with enabled release has a real
local processing cut at the very same engine time. No receipt is invented. -/
theorem projectedTrace_sign_admitted (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).SignAt y k a)
    (hr : S.release (pubOf E) y ((projectedTrace S epochOf rho hn).time k) = true) :
    ∃ j, (projectedTrace S epochOf rho hn).ProcessAttAt y j a ∧
      (projectedTrace S epochOf rho hn).time j = (projectedTrace S epochOf rho hn).time k := by
  obtain ⟨i, t, pre, post, n, B, he, ht, hds, hsel, hpoll⟩ :=
    projectedTrace_sign_poll_origin S epochOf rho hn hv hc
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
      (rho.stateBefore i (rho.key y)).st t (Model.mempool rho.inbox (rho.key y) t),
      (rho.stateBefore i (rho.key y)).seen⟩
  have hi := runDuties_identity S epochOf rho hn (rho.key y) clk pre
  have hs : ((rho.runDuties (rho.key y) clk pre).1.st.1 hn).envelope.self = y := by
    have hs := congrArg Prod.fst hi
    dsimp only at hs
    exact hs.trans ((self_eq_ownKey S epochOf rho hn (rho.key y) i).trans
      (rho.key.symm_apply_apply y))
  have htime : ((rho.runDuties (rho.key y) clk pre).1.st.1 hn).envelope.now = t := by
    exact congrArg Prod.snd hi
  have hadmit := pollCuts_signed_admitted (S.release (pubOf E)) _ hpoll (by
    rw [hs, htime, ← ht]
    exact hr)
  obtain ⟨j, _, _, hp, hjt⟩ := tick_poll_attestation_processAt S epochOf rho hn hv he n
    pre post hds (by simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hsel)
    hadmit
  refine ⟨j, ?_, hjt.trans ht.symm⟩
  simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hp

/-- Delivery's trailing poll admits its own rows at the real receipt clock,
independently of whether the received object itself was an attestation. -/
theorem delivery_poll_attestation_processAt (hvalid : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time} {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o t))
    (hsel : rho.ownKey v ∈ rho.sel .poll) {a : FG.Att (Fintype.card V)}
    (hadmit : let nd : Model.Node
                    (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) :=
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process
          (rho.stateBefore i v).st o (Model.digests rho.hash o),
          List.append (α := Wire (Fintype.card V) S.vote) (rho.stateBefore i v).seen [o]⟩
      .fg (.attestation a) ∈ pollCuts (S.release (pubOf E)) (nd.st.1 hn)) :
    ∃ k, nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey v) k a ∧
      (projectedTrace S epochOf rho hn).time k = t := by
  apply timed_attestation_processAt S epochOf rho hn (v := v) he rfl
  rw [timedCutsAt_deliver S epochOf rho hn v i t o he,
    receipt_clock_eq S epochOf rho hn hvalid he]
  apply List.mem_map.mpr
  refine ⟨.fg (.attestation a), List.mem_append_right _ ?_, rfl⟩
  rw [dutiesGossipCuts_eq]
  apply List.mem_append_left
  rw (config := { transparency := .default })
    [show
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).deliverDuties t =
      [.poll t.toNat] from Goldilocks.Simulation.deliverDuties_eq S t
        (hvalid.in_horizon _ (List.mem_of_getElem? he)).1, dutiesCuts_cons]
  apply List.mem_append_left
  rw (config := { transparency := .default }) [dutyCuts_eq, ite_eq_left hsel]
  apply List.mem_append_left
  rw [actCuts_poll]
  exact hadmit

/-- A locally admitted row reaches any later actual reader without inventing
a receipt. Its own processing cut satisfies the strict deadline. -/
theorem timed_attestation_before_reader (hv : rho.ExecutionValid)
    {v : V} {i j : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) (hnode : e.node = v)
    {a : FG.Att (Fintype.card V)} {t τ ΔF : Time}
    (hm : (t, .fg (.attestation a)) ∈ timedCutsAt S epochOf rho hn v i)
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hreader : (projectedTrace S epochOf rho hn).CallAt (rho.ownKey v) j c)
    (hevent : e.time < (projectedTrace S epochOf rho hn).time j)
    (hbudget : t < τ + ΔF) :
    (projectedTrace S epochOf rho hn).AttDeliveredBy (rho.ownKey v) j τ ΔF a := by
  have hr := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hreader
  obtain ⟨r, q, f, her, hj, hjt, _, _⟩ := nativeTrace_time_event S epochOf rho hn hv hr.2
  have hir : i < r := event_before_of_time_lt S epochOf rho hv he her (by
    simpa only [projectedTrace_time, hjt] using hevent)
  obtain ⟨k, _, hk, hp, ht⟩ := timed_attestation_processAt S epochOf rho hn he hnode hm
  refine ⟨k, (hk.trans_le (nativeCutMap_mono S epochOf rho hn hir)).le.trans
    (hj ▸ Nat.le_add_right _ _), hp, ?_⟩
  exact (ht ▸ hbudget).trans_le (RunTrace.self_add_le_deadline _ _ _ _ _)

end Consensus.Goldilocks.Dynasty.Simulation
