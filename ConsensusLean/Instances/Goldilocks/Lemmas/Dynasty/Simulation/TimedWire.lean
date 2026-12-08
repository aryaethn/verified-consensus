module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedOwnBlock
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRetention
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedPayload
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierBlockDecode
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedAttestationOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedGroupCredentials

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem processOneCuts_att_checks {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) (a : FG.Att sp.n)
    (hc : .fg (.attestation a) ∈ processOneCuts io hs st o) : a.WellFormed := by
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => rw [processOneCuts_none io hs st o he] at hc; cases hc
  | some e =>
    cases e with
    | tick x due => rw [processOneCuts_tick io hs st o x due he] at hc; cases hc
    | restart => rw [processOneCuts_restart io hs st o he] at hc; cases hc
    | block b =>
      rw [processOneCuts_block io hs st o b he] at hc
      rcases Node.onBlock_cuts_cases AsChainShape.encodeAC st.envelope.self
          st.envelope.now st.node b with h | h | ⟨fg, _, _, h⟩ <;>
        rw [h] at hc <;> simp [Node.acCall] at hc
    | message m =>
      rw [processOneCuts_message io hs st o m he] at hc
      simp [Node.onMessage, Node.acCall] at hc
    | attestation b =>
      rw [processOneCuts_attestation io hs st o b he] at hc
      have hab : a = b := by simpa [Node.onAttestation] using hc
      subst b
      have hd : decodeAttObj sp o = some a := by
        unfold Goldilocks.NodeAsChainShape.canonEvent at he
        split at he <;> cases he
        assumption
      exact Goldilocks.Simulation.wellFormed_of_decodeAttObj hd

mutual
private theorem visitCuts_att_checks {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) (a : FG.Att sp.n)
    (hc : .fg (.attestation a) ∈ visitCuts io hs st o) : a.WellFormed := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [visitCuts_mk] at hc
    dsimp only at hc
    split at hc
    · exact processOneCuts_att_checks io hs st _ a hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact processOneCuts_att_checks io hs st _ a hc
      · exact visitListCuts_att_checks io hs _ cs a hc

private theorem visitListCuts_att_checks {sp : AC.ACParams} {R : Registry sp.n}
    {binding : VoteBinding} (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding)) (a : FG.Att sp.n)
    (hc : .fg (.attestation a) ∈ visitListCuts io hs st os) : a.WellFormed := by
  cases os with
  | nil => rw [visitListCuts_nil] at hc; cases hc
  | cons o os =>
    rw [visitListCuts_cons] at hc
    exact (List.mem_append.mp hc).elim (visitCuts_att_checks io hs st o a)
      (visitListCuts_att_checks io hs _ os a)
end

/-- Every successful native signing call emits a well-formed attestation;
no honesty or final-query restriction is needed. -/
theorem projectedTrace_sign_wellFormed
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (ha : (projectedTrace S epochOf rho hn).SignAt y k a) : a.WellFormed := by
  obtain ⟨C, hc⟩ := ha
  have hl := (projectedTrace_cutStepWith S epochOf rho hn hc).1
  rw [projectedTrace_state, project_eq] at hl
  exact native_attest_wellFormed (nativeTrace_store_reachable S epochOf rho hn y k) hl

/-- Standalone native admissions are well-formed even when their signer is
faulty: received rows are decoded, and local flushes have actual signing cuts. -/
theorem projectedTrace_attCall_wellFormed
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).AttCallAt y k a) : a.WellFormed := by
  have hncall := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc
  obtain ⟨i, q, e, he, hq, _, _⟩ := nativeTrace_origin S epochOf rho hn hncall.2
  cases e with
  | tick v t =>
    change (timedCutsAt S epochOf rho hn v i)[q]? = _ at hq
    rw [timedCutsAt_tick S epochOf rho hn v i t he, List.getElem?_map] at hq
    obtain ⟨c, hc, heq⟩ := Option.map_eq_some_iff.mp hq
    cases (Prod.mk.inj heq).2
    rw [engineTickCuts_eq] at hc
    split at hc
    · rename_i hw
      obtain ⟨p, n, r, hp, hsel, hpol, _⟩ :=
        dutiesGossipCuts_attestation_origin S epochOf rho hn v t _ _ hc
      have hcut : Guard.EngineDutyCut S epochOf rho v i p _ :=
        .tick he hw (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hp).1)
      obtain ⟨j, _, hs⟩ := engine_poll_att_native_unforgeable S epochOf rho hn hcut
        (Or.inl ⟨t, he, hp⟩) hsel hpol
      exact projectedTrace_sign_wellFormed S epochOf rho hn hs
    · simp at hc
  | deliver v o t =>
    change (timedCutsAt S epochOf rho hn v i)[q]? = _ at hq
    rw [timedCutsAt_deliver S epochOf rho hn v i t o he, List.getElem?_map] at hq
    obtain ⟨c, hc, heq⟩ := Option.map_eq_some_iff.mp hq
    cases (Prod.mk.inj heq).2
    by_cases hlt : q < (visitCuts (stateAt S epochOf rho hn v i).envelope.voteIO
        (Model.digests rho.hash o) (stateAt S epochOf rho hn v i) o).length
    · rw [List.getElem?_append_left hlt] at hc
      exact visitCuts_att_checks (stateAt S epochOf rho hn v i).envelope.voteIO
        (Model.digests rho.hash o) (stateAt S epochOf rho hn v i) o a
        (List.mem_of_getElem? hc)
    · rw [List.getElem?_append_right (by omega)] at hc
      obtain ⟨p, n, r, hp, hsel, hpol, _⟩ :=
        dutiesGossipCuts_attestation_origin S epochOf rho hn v t _ _ hc
      have hcut : Guard.EngineDutyCut S epochOf rho v i p _ :=
        .deliver he (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hp).1)
      obtain ⟨j, _, hs⟩ := engine_poll_att_native_unforgeable S epochOf rho hn hcut
        (Or.inr ⟨t, o, he, hp⟩) hsel hpol
      exact projectedTrace_sign_wellFormed S epochOf rho hn hs
  | restart v t =>
    change (timedCutsAt S epochOf rho hn v i)[q]? = _ at hq
    rw [timedCutsAt_restart S epochOf rho hn v i t he, List.getElem?_map] at hq
    obtain ⟨c, hc, heq⟩ := Option.map_eq_some_iff.mp hq
    cases (Prod.mk.inj heq).2
    rw [restartCuts_eq] at hc
    cases q <;> simp [Node.restart, Node.acCall] at hc

private theorem own_block_checks (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    {acc : Bool}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B acc)))
    (hy : rho.key y ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k))
    (hh : rho.key B.proposer ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k)) :
    (∀ a ∈ B.fgPayload, a.WellFormed) ∧
      (goldilocksNode (S.params (pubOf E) hn)).validPayload B := by
  obtain ⟨q, hown, _, _⟩ := projectedTrace_block_call_ownProposalAt S epochOf rho hn hv hcol
    ⟨acc, (projectedTrace_callAt S epochOf rho hn _ _ _).mpr hc⟩
    (by simpa only [projectedTrace_time] using hy)
    (by simpa only [projectedTrace_time] using hh)
  obtain ⟨_, _, _, _, _, hac, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp hown
  have hacn := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hac
  obtain ⟨l, hl, hblock⟩ := nativeTrace_accept_next S epochOf rho hn hacn
  exact ⟨held_payload_wellFormed (nativeTrace_reachable S epochOf rho hn _ _)
    (nativeTrace_accept_mem S epochOf rho hn hacn), nativeACTrace_block_payload_valid S epochOf rho
        hn hv
      ((nativeACTrace_callAt S epochOf rho hn _ _ _).mpr hl) B hblock⟩

private theorem released_block_checks (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    {acc : Bool}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B acc)))
    {i : Nat} {v : V} {t : Time} (hs : rho.SendsAt v i t)
    (hr : blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt i)
    (ht : (nativeTrace S epochOf rho hn).time k = t)
    (hy : rho.key y ∉ rho.faultyAt t) :
    (∀ a ∈ B.fgPayload, a.WellFormed) ∧
      (goldilocksNode (S.params (pubOf E) hn)).validPayload B := by
  obtain ⟨he, _, _, _⟩ := released_proposal_tick S epochOf rho hn hv hs hr
    (hd := headerOf (S.params (pubOf E) hn) B) rfl rfl
  have hr' : blockObj (S.params (pubOf E) hn) B ∈
      (rho.tick (rho.stateBefore i v) v t).2 := by
    simpa only [Model.Run.releasesAt, he] using hr
  have hp : B.proposer = rho.ownKey v := by
    rcases rho.tick_signer (rho.stateBefore i v) v t hr' with h | h
    · simp [blockObj_eq, Model.Obj.signer?, Model.Obj.auth] at h
    · simpa only [blockObj_eq, Model.Obj.signer?, Model.Obj.auth,
        Option.some.injEq] using h
  have hh : rho.key B.proposer ∉ rho.faultyAt t := by
    rw [hp, Model.Run.ownKey, rho.key.apply_symm_apply]
    exact hv.honest_only _ (List.mem_of_getElem? he)
  exact own_block_checks S epochOf rho hn hv hcol hc (ht ▸ hy) (ht ▸ hh)

/-- Received blocks pass the decoder's payload checks, while local block
calls inherit them from the actual scheduled publication. Refusals are covered. -/
theorem projectedTrace_blockCall_wire (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (projectedTrace S epochOf rho hn).BlockCallAt y k B)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    B.RootOk (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) ∧
      (∀ a ∈ B.fgPayload, a.WellFormed) ∧
      (goldilocksNode (S.params (pubOf E) hn)).validPayload B := by
  refine ⟨(projectedTrace_block_call_credentials S epochOf rho hn hv hc hy).1, ?_⟩
  obtain ⟨acc, hc⟩ := hc
  have hcn := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc
  obtain ⟨i, q, e, he, hq, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  have ht := (nativeTrace_at S epochOf rho hn he hq).2.1
  have hclock := timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hq)
  have htime : (nativeTrace S epochOf rho hn).time k = e.time := by rw [hk, ht, hclock]
  have hy' : rho.key y ∉ rho.faultyAt e.time := by
    simpa only [projectedTrace_time, htime] using hy
  have source := (timedCutsAt_block_call_source S epochOf rho hn he B hq).2.2
  rcases source with ⟨hs, hr⟩ | ⟨o, ho, _⟩
  · exact released_block_checks S epochOf rho hn hv hcol hcn hs hr htime hy'
  · cases e with
    | tick v t => cases ho
    | restart v t => cases ho
    | deliver v o' t =>
      cases ho
      simp only [Model.Event.node] at hq
      rw [timedCutsAt_deliver S epochOf rho hn v i t o he, List.getElem?_map] at hq
      obtain ⟨c, hc', heq⟩ := Option.map_eq_some_iff.mp hq
      cases (Prod.mk.inj heq).2
      by_cases hlt : q < (visitCuts (stateAt S epochOf rho hn v i).envelope.voteIO
          (Model.digests rho.hash o) (stateAt S epochOf rho hn v i) o).length
      · rw [List.getElem?_append_left hlt] at hc'
        obtain ⟨c, _, hd⟩ := visitCuts_block_call_source _ _ _ o B (List.mem_of_getElem? hc')
        exact (Goldilocks.Simulation.decodeBlock_wire hd).2.2
      · rw [List.getElem?_append_right (by omega)] at hc'
        obtain ⟨hr, _, _⟩ := dutiesGossipCuts_block_source S epochOf rho hn v t _ _ B
          (List.mem_of_getElem? hc')
        have hr' : blockObj (S.params (pubOf E) hn) B ∈ rho.releasesAt i := by
          simp only [Model.Run.releasesAt, he, Model.Run.deliver]
          exact List.mem_append_left _ hr
        exact released_block_checks S epochOf rho hn hv hcol hcn (Or.inr ⟨o, he⟩) hr' htime hy'

omit [DecidableEq V] in
private theorem att_tag_call
    {cs : List (Cut (goldilocksNode (S.params (pubOf E) hn)))}
    {a : FG.Att (Fintype.card V)}
    (ht : deliveryTag cs = some (.attestation a)) :
    .fg (.attestation a) ∈ cs := by
  obtain ⟨c, hc, ht⟩ := deliveryTag_source cs (.attestation a) ht
  cases c with
  | fg l =>
    cases l <;> simp only [admissionTag_eq, Option.some.injEq,
      Goldilocks.Node.Event.attestation.injEq, reduceCtorEq] at ht
    subst a
    exact hc
  | ac l =>
    rw [admissionTag_eq] at ht
    cases hl : l.call <;> simp [hl] at ht

private theorem att_group_call
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time} {a : FG.Att (Fintype.card V)}
    (hg : (projectedTrace S epochOf rho hn).GroupAtWith
      (nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg)
      y j t (.attestation a)) :
    ∃ k, (projectedTrace S epochOf rho hn).AttCallAt y k a := by
  classical
  have hmem : .fg (.attestation a) ∈
      nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg
        y j t (.attestation a) := by
    rw [nativeEventLabels_nonTick S epochOf rho hn _ proposer dg y j t _
      (fun _ _ h => by cases h), nativeNonTickLabels_eq]
    split
    · rename_i h
      have hq := (nativeEventQuery_iff S epochOf rho hn y j t (.attestation a) _).mp
        h.choose_spec
      cases he : rho.events[h.choose]? with
      | none => simp [he] at hq
      | some e =>
        cases e with
        | restart v u => simp [he] at hq
        | tick v u =>
          simp only [he] at hq
          exact att_tag_call S hn hq.2.2.2.2
        | deliver v o u =>
          simp only [he] at hq
          exact att_tag_call S hn hq.2.2.2
    · have hne := hg.1
      rw [nativeEventLabels_nonTick S epochOf rho hn _ proposer dg y j t _
        (fun _ _ h => by cases h), nativeNonTickLabels_eq, dite_eq_right ‹_›] at hne
      exact (hne rfl).elim
  obtain ⟨off, hoff⟩ := List.mem_iff_getElem?.mp hmem
  have hb := hg.2.1 off (List.getElem?_eq_some_iff.mp hoff).1
  refine ⟨j + off, hb.1, ?_⟩
  exact hb.2.2.2.2.trans (congrArg some (List.getElem_of_getElem? hoff).choose_spec)

/-- Whole native event groups satisfy the wire contract, including private
held-row flushes and blocks refused by registry-sensitive admission. -/
theorem projectedTrace_wire (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    (proposer : Nat → Fin (Fintype.card V))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {e : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    (hy : rho.key y ∉ rho.faultyAt t)
    (hg : (projectedTrace S epochOf rho hn).GroupAtWith
      (nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer
        (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)) y j t e) :
    Goldilocks.Node.WireOK (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) e := by
  cases e with
  | tick x due => trivial
  | restart => trivial
  | message m => trivial
  | block B =>
    obtain ⟨k, hc, ht⟩ := block_group_call S epochOf rho hn proposer _ hg
    exact projectedTrace_blockCall_wire S epochOf rho hn hv hcol hc (ht ▸ hy)
  | attestation a =>
    obtain ⟨k, hc⟩ := att_group_call S epochOf rho hn proposer _ hg
    exact projectedTrace_attCall_wellFormed S epochOf rho hn hc

end Consensus.Goldilocks.Dynasty.Simulation
end
