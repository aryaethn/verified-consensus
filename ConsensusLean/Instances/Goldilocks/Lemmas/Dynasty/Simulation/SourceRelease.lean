module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroProposer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Outbox
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierInventory
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptCarrier
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockInput
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EngineQueue
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.PublicationInventory
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSignSources
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.DutyFold
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule

public section

/-! # Ordered publication sources

Honest signatures observed at a native cut have real sending events no later
than that cut's clock. This is signature provenance, not local admission by
the observer and not a claim that the observer forwarded the object.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- A successful signing cut in the source update identifies the exact
target and the successful store signature, not just an earlier AC source. -/
theorem updateCuts_signed_origin (st : AsChainShape.State sp R binding)
    {B : Blk sp} {a : FG.Att sp.n}
    (hc : .fg (.attest B (some a)) ∈ updateCuts st) :
    ((goldilocksNode sp).toFG st.node.ac st.node.fg.toStore.toFrame
      st.envelope.now).2 = some B ∧
      ∃ record, st.node.fg.toStore.attest st.node.record st.envelope.self B =
        some (a, record) := by
  rw [updateCuts_eq] at hc
  dsimp only at hc
  simp only [List.mem_append, List.mem_singleton, reduceCtorEq, false_or] at hc
  split at hc
  · cases hc
  · rename_i C htarget
    unfold Node.attest at hc
    split at hc
    · simp at hc
    · rename_i b record hsign
      have he : C = B ∧ b = a := by
        simpa only [List.mem_singleton, Cut.fg.injEq, FGLabel.attest.injEq,
          Option.some.injEq] using (List.mem_singleton.mp hc).symm
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨htarget, record, hsign⟩

/-- Every successful signing cut of a poll belongs to its one due source
update after the held flush. Held admissions themselves never sign. -/
theorem pollCuts_signed_origin (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) {B : Blk sp} {a : FG.Att sp.n}
    (hc : .fg (.attest B (some a)) ∈ pollCuts release st) :
    (afterFlush release st).envelope.fgDue = true ∧
      .fg (.attest B (some a)) ∈ updateCuts (afterFlush release st) := by
  have hno (as : List (FG.Att sp.n)) :
      Cut.fg (A := goldilocksNode sp) (.attest B (some a)) ∉ admissionCuts as := by
    induction as with
    | nil => rw [admissionCuts_nil]; simp
    | cons b bs ih => rw [admissionCuts_cons]; simp only [List.mem_cons, Cut.fg.injEq,
        reduceCtorEq, false_or]; exact ih
  rw [pollCuts_eq] at hc
  rcases List.mem_append.mp hc with hc | hc
  · split at hc
    · exact (hno _ hc).elim
    · cases hc
  · dsimp only at hc
    split at hc
    · rename_i hd
      refine ⟨hd, ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · exact hc
      · rw [updateAdmissions_eq] at hc
        dsimp only at hc
        split at hc
        · cases hc
        · split at hc
          · cases hc
          · split at hc <;> simp at hc
    · cases hc

/-- A released successful signature appends exactly its own wire body. -/
theorem fgUpdate_signed_outbox (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) {B : Blk sp} {a : FG.Att sp.n}
    {record : FG.Record}
    (htarget : ((goldilocksNode sp).toFG st.node.ac st.node.fg.toStore.toFrame
      st.envelope.now).2 = some B)
    (hsign : st.node.fg.toStore.attest st.node.record st.envelope.self B =
      some (a, record))
    (hrelease : release st.envelope.self st.envelope.now = true) :
    (NodeAsChainShape.fgUpdate (AsChainShape.adapter (fun _ _ => true) release)
      st).envelope.outbox = st.envelope.outbox ++ [.att (encodeAtt a)] := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only [AsChainShape.adapter]
  change (AC.acToFG sp st.node.ac st.node.fg.toStore.toFrame st.envelope.now).2 =
    some B at htarget
  simp only [htarget, hsign]
  dsimp only [AsChainShape.State.setNode]
  rw (config := { transparency := .default }) [ite_eq_left hrelease]

/-- A signature whose release is postponed is retained in the held queue.
It is not falsely treated as a publication or as a local pool admission. -/
theorem fgUpdate_signed_held (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) {B : Blk sp} {a : FG.Att sp.n}
    {record : FG.Record}
    (htarget : ((goldilocksNode sp).toFG st.node.ac st.node.fg.toStore.toFrame
      st.envelope.now).2 = some B)
    (hsign : st.node.fg.toStore.attest st.node.record st.envelope.self B =
      some (a, record))
    (hrelease : release st.envelope.self st.envelope.now = false) :
    (NodeAsChainShape.fgUpdate (AsChainShape.adapter (fun _ _ => true) release)
      st).envelope.held = st.envelope.held ++ [a] := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only [AsChainShape.adapter]
  change (AC.acToFG sp st.node.ac st.node.fg.toStore.toFrame st.envelope.now).2 =
    some B at htarget
  simp only [htarget, hsign]
  dsimp only [AsChainShape.State.setNode]
  rw (config := { transparency := .default })
    [ite_eq_right (show ¬ release st.envelope.self st.envelope.now = true by
      rw [hrelease]; decide)]

/-- A newly queued attestation body comes from the successful released
signature, not an unrelated source update or an older pending body. -/
theorem fgUpdate_att_outbox_origin (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) {a : FG.Att sp.n}
    (hnew : .att (encodeAtt a) ∉ st.envelope.outbox)
    (ha : .att (encodeAtt a) ∈
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter (fun _ _ => true) release)
        st).envelope.outbox) :
    ∃ B record,
      ((goldilocksNode sp).toFG st.node.ac st.node.fg.toStore.toFrame
        st.envelope.now).2 = some B ∧
      st.node.fg.toStore.attest st.node.record st.envelope.self B = some (a, record) ∧
      release st.envelope.self st.envelope.now = true := by
  unfold NodeAsChainShape.fgUpdate at ha
  dsimp only at ha
  split at ha
  · exact (hnew ha).elim
  · rename_i B htarget
    split at ha
    · exact (hnew ha).elim
    · rename_i b record hsign
      dsimp only [AsChainShape.adapter] at ha
      split at ha
      · rename_i hrelease
        have hm : .att (encodeAtt a) ∈ st.envelope.outbox ++ [.att (encodeAtt b)] := ha
        rcases List.mem_append.mp hm with hm | hm
        · exact (hnew hm).elim
        · have hab : a = b := by
            have he := congrArg (decodeAtt sp.n) (Body.att.inj (List.mem_singleton.mp hm))
            simpa only [Goldilocks.Simulation.decodeAtt_encodeAtt, Option.some.injEq] using he
          subst b
          exact ⟨B, record, htarget, hsign, hrelease⟩
      · exact (hnew ha).elim

/-- With no old ordinary publication, a fresh released signature is emitted
by the signing poll itself, not merely queued for an unspecified later poll. -/
theorem pollBatch_signed_emitted (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (t : Time)
    (hdue : st.envelope.fgDue = true) (hqueue : st.envelope.outbox = [])
    {B : Blk sp} {a : FG.Att sp.n} {record : FG.Record}
    (htarget : ((goldilocksNode sp).toFG (pollAdmitted release st).node.ac
      (pollAdmitted release st).node.fg.toStore.toFrame
      (pollAdmitted release st).envelope.now).2 = some B)
    (hsign : (pollAdmitted release st).node.fg.toStore.attest
      (pollAdmitted release st).node.record (pollAdmitted release st).envelope.self B =
      some (a, record))
    (hrelease : release (pollAdmitted release st).envelope.self
      (pollAdmitted release st).envelope.now = true) :
    (.att (encodeAtt a), []) ∈ (AsChainShape.pollBatch release st t).2 := by
  apply pollBatch_att_of_head
  rw [pollPrepared_eq]
  dsimp only
  rw [pollAdmitted_due, hdue]
  simp only [↓reduceIte]
  rw [fgUpdate_signed_outbox release _ htarget hsign hrelease,
    pollAdmitted_outbox, hqueue]
  rfl

/-- A row in the prepared queue is emitted within two polls when that queue
has at most two bodies. The second poll cannot run another source update. -/
theorem pollBatch_att_within_two (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (t t' : Time) (a : FG.Att sp.n)
    (hlen : (pollPrepared release st).envelope.outbox.length ≤ 2)
    (ha : .att (encodeAtt a) ∈ (pollPrepared release st).envelope.outbox) :
    (.att (encodeAtt a), []) ∈ (AsChainShape.pollBatch release st t).2 ∨
      (.att (encodeAtt a), []) ∈
        (AsChainShape.pollBatch release (AsChainShape.pollBatch release st t).1 t').2 := by
  cases hq : (pollPrepared release st).envelope.outbox with
  | nil => simp only [hq, List.not_mem_nil] at ha
  | cons b bs =>
    rw [hq, List.mem_cons] at ha
    rcases ha with h | ha
    · apply Or.inl
      apply pollBatch_att_of_head
      rw [hq, h]
      rfl
    · cases bs with
      | nil => cases ha
      | cons c cs =>
        have hcs : cs = [] := by
          rw [hq] at hlen
          simp only [List.length_cons] at hlen
          cases cs with
          | nil => rfl
          | cons d ds => simp only [List.length_cons] at hlen; omega
        subst cs
        have hc := List.mem_singleton.mp ha
        apply Or.inr
        apply pollBatch_att_of_head
        rw [pollPrepared_outbox_of_not_due _ _ (pollBatch_due _ _ _),
          pollBatch_outbox, hq]
        simp only [List.drop_succ_cons, List.drop_zero, hc]
        rfl

/-- A released fresh signature is emitted within the two-poll prefix even
when one older ordinary publication occupies the head of the queue. -/
theorem pollBatch_signed_within_two (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (t t' : Time)
    (hdue : st.envelope.fgDue = true) (hqueue : st.envelope.outbox.length ≤ 1)
    {B : Blk sp} {a : FG.Att sp.n} {record : FG.Record}
    (htarget : ((goldilocksNode sp).toFG (pollAdmitted release st).node.ac
      (pollAdmitted release st).node.fg.toStore.toFrame
      (pollAdmitted release st).envelope.now).2 = some B)
    (hsign : (pollAdmitted release st).node.fg.toStore.attest
      (pollAdmitted release st).node.record (pollAdmitted release st).envelope.self B =
      some (a, record))
    (hrelease : release (pollAdmitted release st).envelope.self
      (pollAdmitted release st).envelope.now = true) :
    (.att (encodeAtt a), []) ∈ (AsChainShape.pollBatch release st t).2 ∨
      (.att (encodeAtt a), []) ∈
        (AsChainShape.pollBatch release (AsChainShape.pollBatch release st t).1 t').2 := by
  have hprepared : (pollPrepared release st).envelope.outbox =
      st.envelope.outbox ++ [.att (encodeAtt a)] := by
    rw [pollPrepared_eq]
    dsimp only
    rw [pollAdmitted_due, hdue]
    simp only [↓reduceIte]
    rw [fgUpdate_signed_outbox release _ htarget hsign hrelease, pollAdmitted_outbox]
  apply pollBatch_att_within_two
  · rw [hprepared, List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega
  · rw [hprepared]
    exact List.mem_append_right _ List.mem_cons_self

/-- An arbitrary successful signing cut in a poll is published within its
two-poll prefix when release is enabled. No target/signature premises remain. -/
theorem pollCuts_signed_emitted_within_two (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (t t' : Time)
    (hqueue : st.envelope.outbox.length ≤ 1) {B : Blk sp} {a : FG.Att sp.n}
    (hc : .fg (.attest B (some a)) ∈ pollCuts release st)
    (hrelease : release st.envelope.self st.envelope.now = true) :
    (.att (encodeAtt a), []) ∈ (AsChainShape.pollBatch release st t).2 ∨
      (.att (encodeAtt a), []) ∈
        (AsChainShape.pollBatch release (AsChainShape.pollBatch release st t).1 t').2 := by
  obtain ⟨hdue, hsign⟩ := pollCuts_signed_origin release st hc
  obtain ⟨htarget, record, hsig⟩ := updateCuts_signed_origin _ hsign
  have heq : afterFlush release st = pollAdmitted release st := by
    rw [afterFlush_eq, pollAdmitted_eq]
  rw [heq] at hdue htarget hsig
  apply pollBatch_signed_within_two release st t t' (by rwa [pollAdmitted_due] at hdue)
    hqueue htarget hsig
  have hid := afterFlush_identity release st
  rw [heq] at hid
  have hself := congrArg Prod.fst hid
  have hnow := congrArg Prod.snd hid
  dsimp only at hself hnow
  rw [hself, hnow]
  exact hrelease

/-- When release is disabled, an arbitrary successful poll signature is
retained for a later flush instead of being assigned a fictitious send. -/
theorem pollCuts_signed_held (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (t : Time)
    {B : Blk sp} {a : FG.Att sp.n}
    (hc : .fg (.attest B (some a)) ∈ pollCuts release st)
    (hrelease : release st.envelope.self st.envelope.now = false) :
    a ∈ (AsChainShape.pollBatch release st t).1.envelope.held := by
  obtain ⟨hdue, hsign⟩ := pollCuts_signed_origin release st hc
  obtain ⟨htarget, record, hsig⟩ := updateCuts_signed_origin _ hsign
  have heq : afterFlush release st = pollAdmitted release st := by
    rw [afterFlush_eq, pollAdmitted_eq]
  rw [heq] at hdue htarget hsig
  have hid := afterFlush_identity release st
  rw [heq] at hid
  have hself := congrArg Prod.fst hid
  have hnow := congrArg Prod.snd hid
  dsimp only at hself hnow
  have hr : release (pollAdmitted release st).envelope.self
      (pollAdmitted release st).envelope.now = false := by rw [hself, hnow]; exact hrelease
  rw [show (AsChainShape.pollBatch release st t).1.envelope.held =
    (pollPrepared release st).envelope.held by rw [pollPrepared_eq, pollAdmitted_eq]; rfl]
  rw [pollPrepared_eq]
  dsimp only
  rw [ite_eq_left hdue, fgUpdate_signed_held release _ htarget hsig hr]
  exact List.mem_append_right _ List.mem_cons_self

/-- A poll emits an attestation only from its ordinary head or its held
flush; forwarding carriers cannot masquerade as a signed-row emission. -/
theorem pollBatch_att_origin (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (t : Time) (a : FG.Att sp.n)
    (ha : (.att (encodeAtt a), []) ∈ (AsChainShape.pollBatch release st t).2) :
    (pollPrepared release st).envelope.outbox.head? = some (.att (encodeAtt a)) ∨
      ((release st.envelope.self st.envelope.now && st.envelope.ticked) = true ∧
        a ∈ st.envelope.held) := by
  have heq : (AsChainShape.pollBatch release st t).2 =
      ((pollPrepared release st).envelope.outbox.head?.map (fun b => (b, []))).toList ++
      (st.envelope.forwards.map fun p => (.forward p.1, p.2)) ++
      (st.envelope.voteForwards.map fun p => (.voteForward p.1 (encodeVote p.2.1), [p.2.2])) ++
      (if release st.envelope.self st.envelope.now && st.envelope.ticked then
        st.envelope.held.map fun a => (.att (encodeAtt a), []) else []) := by
    rw [pollPrepared_eq, pollAdmitted_eq]
    rfl
  rw [heq] at ha
  simp only [List.mem_append] at ha
  rcases ha with ((ha | ha) | ha) | ha
  · obtain ⟨b, hb, he⟩ := Option.mem_map.mp (Option.mem_toList.mp ha)
    exact Or.inl (Prod.mk.inj he |>.1 ▸ hb)
  · obtain ⟨b, _, he⟩ := List.mem_map.mp ha
    cases he
  · obtain ⟨b, _, he⟩ := List.mem_map.mp ha
    cases he
  · split at ha
    · rename_i hflush
      obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
      have hab : b = a := by
        have he := congrArg (decodeAtt sp.n) (Body.att.inj (Prod.mk.inj he).1)
        simpa only [Goldilocks.Simulation.decodeAtt_encodeAtt, Option.some.injEq] using he
      exact Or.inr ⟨hflush, hab ▸ hb⟩
    · cases ha

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A delivery cannot sign: the engine boundary cleared the FG duty and
recursive receipt processing does not rearm it. -/
theorem delivery_no_sign (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t τ : Time} {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o t))
    (B : Blk (S.params (pubOf E) hn)) (a : FG.Att (Fintype.card V)) :
    (τ, Cut.fg (.attest B (some a))) ∉ timedCutsAt S epochOf rho hn v i := by
  intro hc
  obtain ⟨_, hpoll⟩ := delivery_signed_poll_origin S epochOf rho hn hv he hc
  have hdue := (pollCuts_signed_origin _ _ hpoll).1
  rw [afterFlush_eq] at hdue
  split at hdue <;>
    change (AsChainShape.process (stateAt S epochOf rho hn v i) o
      (Model.digests rho.hash o)).envelope.fgDue = true at hdue <;>
    rw (config := { transparency := .default })
      [process_due, (engine_outbox_due S epochOf rho hn hv v i).2] at hdue <;>
    cases hdue

/-- Every successful signing cut in the flattened native run belongs to
an actual tick, at that tick's exact clock and with the same engine key. -/
theorem nativeTrace_sign_tick (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    {B : Blk (S.params (pubOf E) hn)} {a : FG.Att (Fintype.card V)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.attest B (some a)))) :
    ∃ i t, rho.events[i]? = some (.tick (rho.key y) t) ∧
      (nativeTrace S epochOf rho hn).time k = t ∧
      (t, .fg (.attest B (some a))) ∈ timedCutsAt S epochOf rho hn (rho.key y) i := by
  obtain ⟨i, q, e, he, hg, _, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
  have hm := List.mem_of_getElem? hg
  have hkey : rho.key y = e.node := by
    rw [← hc.1, hnode]
    exact rho.key.apply_symm_apply _
  have hclock := timedCutsAt_clock S epochOf rho hn hv he rfl hm
  cases e <;> simp only [Model.Event.node, Model.Event.time] at hm hkey hclock
  case tick v t =>
    refine ⟨i, t, ?_, hclock, ?_⟩
    · simpa only [hkey] using he
    · simpa only [hkey, hclock] using hm
  case deliver v o t => exact (delivery_no_sign S epochOf rho hn hv he B a hm).elim
  case restart v t =>
    rw [timedCutsAt_restart S epochOf rho hn v i t he] at hm
    obtain ⟨c, hm, heq⟩ := List.mem_map.mp hm
    cases (Prod.mk.inj heq).2
    rw [restartCuts_eq] at hm
    simp [Node.restart, Node.acCall] at hm

/-- Source release is ordered before the observation cut, including its
clock. An arbitrary signed object can be a proposal, vote or signed row. -/
theorem signed_view_released_before (hv : rho.ExecutionValid)
    {v u : V} {i : Nat} {o : Wire (Fintype.card V) S.vote}
    (hi : i ≤ rho.events.length) (ho : o ∈ rho.ViewIdx v i)
    (hu : u ∉ rho.faultyAt (rho.cutTime i)) (hs : rho.signerOf o = some u) :
    ∃ j < i, ∃ t ≤ rho.cutTime i,
      rho.SendsAt u j t ∧ o ∈ rho.releasesAt j := by
  obtain ⟨j, hj, t, he, hr⟩ :=
    rho.signed_seen_released hv hi (rho.viewIdx_closure ho) hu hs
  have htime : t ≤ rho.cutTime i := by
    cases i with
    | zero => omega
    | succ r =>
      have hlen : r < rho.events.length := by omega
      let e := rho.events[r]
      have he' : rho.events[r]? = some e := List.getElem?_eq_getElem hlen
      have hcut : rho.cutTime (r + 1) = e.time := by
        simp only [Model.Run.cutTime, he']
      rw [hcut]
      have before {f} (hf : rho.events[j]? = some f) (ht : f.time = t) :
          t ≤ e.time := by
        by_cases h : j = r
        · subst j
          rw [he'] at hf
          cases hf
          exact ht.symm.le
        · have hord := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt
            rho hv hf he' (show j < r by omega)
          rw [← ht]
          exact hord.elim le_of_lt (fun h => h.1.le)
      rcases he with he | ⟨q, he⟩ <;> exact before he rfl
  exact ⟨j, hj, t, htime, he, hr⟩

/-- At an engine boundary every admitted row is already published in the
reader's view: the ordinary publication queue has been drained. -/
theorem pooled_attestation_in_view (hv : rho.ExecutionValid) (v : V) (i : Nat)
    {a : FG.Att (Fintype.card V)} (ha : a ∈ (stateAt S epochOf rho hn v i).fg.atts) :
    attObj (binding := S.vote) a ∈ rho.ViewIdx v i := by
  have hi := (attInventory_iff _ _).mp (engine_attInventory S epochOf rho hn v i) a ha
  rw (config := { transparency := .default }) [attAvailable_iff] at hi
  rcases hi with hi | ⟨b, _, hb⟩
  · exact hi
  · rw [(engine_outbox_due S epochOf rho hn hv v i).1] at hb
    cases hb

/-- An honestly signed pooled row has a real source release strictly before
the boundary that holds it, with the corresponding clock upper bound. -/
theorem pooled_attestation_released_before (hv : rho.ExecutionValid)
    (v : V) {i : Nat} (hi : i ≤ rho.events.length)
    {a : FG.Att (Fintype.card V)} (ha : a ∈ (stateAt S epochOf rho hn v i).fg.atts)
    (hh : rho.key a.val ∉ rho.faultyAt (rho.cutTime i)) :
    ∃ j < i, ∃ t ≤ rho.cutTime i, rho.SendsAt (rho.key a.val) j t ∧
      attObj (binding := S.vote) a ∈ rho.releasesAt j := by
  apply signed_view_released_before S epochOf rho hv hi
    (pooled_attestation_in_view S epochOf rho hn hv v i ha) hh
  simp only [Model.Run.signerOf, attObj, Model.Obj.signer?, Model.Obj.auth,
    Option.map_some]

/-- Any native acceptance of an honestly signed block has a real proposer
publication at or before its acceptance clock. No collision premise is used. -/
theorem nativeTrace_block_released_before (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true)))
    (hh : rho.key B.proposer ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k)) :
    ∃ j t, t ≤ (nativeTrace S epochOf rho hn).time k ∧
      rho.SendsAt (rho.key B.proposer) j t ∧
      blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt j := by
  obtain ⟨v, i, hi, ht, ho⟩ := nativeTrace_block_in_view S epochOf rho hn hv hc
  have hs : rho.signerOf (blockObj (S.params (pubOf E) hn) B) =
      some (rho.key B.proposer) := by
    simp only [Model.Run.signerOf, blockObj_eq, Model.Obj.signer?, Model.Obj.auth,
      Option.map_some]
  obtain ⟨j, _, t, htime, he, hr⟩ :=
    signed_view_released_before S epochOf rho hv hi ho (ht.symm ▸ hh) hs
  exact ⟨j, t, ht ▸ htime, he, hr⟩

/-- A signed row emitted at an actual scheduled poll is released by that
tick, rather than merely appearing among its abstract candidates. -/
theorem tick_poll_attestation_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) (n : Nat)
    (pre post : List
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (hschedule :
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t =
      pre ++ .poll n :: post)
    (a : FG.Att (Fintype.card V)) (ha : a.val = rho.ownKey v)
    (hemit : let nd := (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1
      (.att (encodeAtt a), []) ∈
        (AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) (n : Time)).2) :
    attObj (binding := S.vote) a ∈ rho.releasesAt i := by
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  have hrel := poll_att_released S epochOf rho hn v (rho.runDuties v clk pre).1 n
    (engine_poll_selected S epochOf rho hv v) a ha hemit
  simp only [Model.Run.releasesAt, he]
  rw (config := { transparency := .default })
    [rho.tick_of_awake _ v t (hv.tick_awake v t (List.mem_of_getElem? he))]
  change _ ∈ (rho.runDuties v clk _).2 ++ _
  apply List.mem_append_left
  rw [hschedule, rho.runDuties_append]
  apply List.mem_append_right
  rw (config := { transparency := .default }) [rho.runDuties_cons]
  exact List.mem_append_left _ hrel

/-- Delivery's trailing poll also publishes its own emitted row. Receipt
processing may queue it, but the release witness is the delivery event itself. -/
theorem delivery_poll_attestation_released (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time} {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o t))
    (a : FG.Att (Fintype.card V)) (ha : a.val = rho.ownKey v)
    (hemit : let nd : Model.Node
                   (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) :=
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process
          (rho.stateBefore i v).st o (Model.digests rho.hash o),
          List.append (α := Wire (Fintype.card V) S.vote) (rho.stateBefore i v).seen [o]⟩
      (.att (encodeAtt a), []) ∈
        (AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) (t.toNat : Time)).2) :
    attObj (binding := S.vote) a ∈ rho.releasesAt i := by
  let nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process
      (rho.stateBefore i v).st o (Model.digests rho.hash o),
      List.append (α := Wire (Fintype.card V) S.vote) (rho.stateBefore i v).seen [o]⟩
  have hrel := poll_att_released S epochOf rho hn v nd t.toNat
    (engine_poll_selected S epochOf rho hv v) a ha hemit
  simp only [Model.Run.releasesAt, he]
  unfold Model.Run.deliver
  rw (config := { transparency := .default })
    [show
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).deliverDuties t =
      [.poll t.toNat] from Goldilocks.Simulation.deliverDuties_eq S t
        (hv.in_horizon _ (List.mem_of_getElem? he)).1]
  apply List.mem_append_left
  rw (config := { transparency := .default })
    [rho.runDuties_cons, rho.runDuties_nil, List.append_nil]
  exact hrel

/-- Every actual acceptance publishes its canonical proposal or a forwarding
carrier in that same engine event. A forwarding carrier retains its post-event
source universe and exact decoding for subsequent timed service. -/
theorem nativeTrace_acceptance_carrier_or_proposal (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true))) :
    ∃ i t, rho.SendsAt (rho.key y) i t ∧
      (nativeTrace S epochOf rho hn).time k = t ∧
      (blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt i ∨
        ∃ p : Option (Wire (Fintype.card V) S.vote),
          let c := forwardObj (S.params (pubOf E) hn) y t p B
          c ∈ rho.releasesAt i ∧
          CarrierBlocks (stateAt S epochOf rho hn (rho.key y) (i + 1)).fg.tree c ∧
          decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash c) c =
            some (y, t, p, B)) := by
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
  have ht := nativeTrace_at S epochOf rho hn he hg
  have htime : (nativeTrace S epochOf rho hn).time k = e.time := by
    rw [hk, ht.2.1]
    exact timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hg)
  have hy : rho.key y = e.node := by
    rw [← hc.1, hnode]
    exact rho.key.apply_symm_apply _
  have hkey : rho.ownKey e.node = y := by rw [← hy]; exact rho.key.symm_apply_apply _
  obtain ⟨_, _, hs⟩ := timedCutsAt_block_source S epochOf rho hn he B hg
  refine ⟨i, e.time, ?_, htime, ?_⟩
  · rw [hy]
    rcases hs with hs | ⟨o, ho, _⟩
    · exact hs.1
    · exact Or.inr ⟨o, ho ▸ he⟩
  · rcases hs with hs | ⟨o, ho, _⟩
    · exact Or.inl hs.2
    · have he' : rho.events[i]? = some (.deliver e.node o e.time) := ho ▸ he
      have hm := List.mem_of_getElem? hg
      rw [timedCutsAt_deliver S epochOf rho hn e.node i e.time o he'] at hm
      obtain ⟨c, hm, heq⟩ := List.mem_map.mp hm
      cases Prod.mk.inj heq |>.2
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨p, hp⟩ := receipt_acceptance_carrier S epochOf rho hn hv e.node i o e.time he' B hm
        rw [receipt_clock_eq S epochOf rho hn hv he', hkey] at hp
        exact Or.inr ⟨p, hy ▸ hp⟩
      · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hm
        obtain ⟨fg, _, _, hnext⟩ := Node.blockLaws_accept_next _ _ _ _ _
          (blockLaws_dutiesGossipCuts S epochOf rho hn e.node e.time _ _) q B hq
        exact (dutiesGossipCuts_nonproposal_no_block S epochOf rho hn e.node e.time _ _
          (by
            intro s hs hm
            rw (config := { transparency := .default })
              [show
                  (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
                  E).deliverDuties
                e.time = [.poll e.time.toNat] from Goldilocks.Simulation.deliverDuties_eq
                  S e.time (hv.in_horizon _ (List.mem_of_getElem? he)).1] at hm
            cases List.mem_singleton.mp hm)
          _ (List.mem_of_getElem? hnext) B rfl).elim

/-- Every actual acceptance publishes either its own canonical proposal or
a forwarding wrapper in that same engine event. The accepting node, not an
honest proposer assumption, supplies this publication witness. -/
theorem nativeTrace_acceptance_released (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true))) :
    ∃ i t, rho.SendsAt (rho.key y) i t ∧
      (nativeTrace S epochOf rho hn).time k = t ∧
      (blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt i ∨
        ∃ p : Option (Wire (Fintype.card V) S.vote),
          forwardObj (S.params (pubOf E) hn) y t p B ∈ rho.releasesAt i) := by
  obtain ⟨i, t, hs, ht, h⟩ := nativeTrace_acceptance_carrier_or_proposal S epochOf rho hn hv hc
  refine ⟨i, t, hs, ht, ?_⟩
  rcases h with h | ⟨p, hp, _, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, hp⟩

end Consensus.Goldilocks.Dynasty.Simulation
