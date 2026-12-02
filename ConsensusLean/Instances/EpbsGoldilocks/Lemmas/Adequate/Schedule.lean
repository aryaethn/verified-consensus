module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.ProtocolBlocks.Lemmas.Model.InjectGST
import ConsensusLean.Lemmas.Model.Adequate

public section

/-! # The ePBS covering schedule

The network adds unsigned successful-sample observations of the exact payloads in released
envelopes. The environment point, PKI and selection are the inputs to the construction.
-/

namespace Consensus.EpbsGoldilocks

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

/-- Payload identity as read directly from the released envelope. -/
def envelopePayload {n : Nat} (P : Envelope n) : PayloadId := ⟨P.slot, P.root, P.payload⟩

theorem payloadId_of_binds {n : Nat} {P : Envelope n} {B : Beacon n} (h : P.Binds B id) :
    payloadId B = envelopePayload P := by
  obtain ⟨-, hslot, hroot, hdata⟩ := h
  simp only [payloadId, envelopePayload, hslot, hroot, ← hdata, id_eq]

/-- A sample is a bare unsigned object: its envelope is sent separately. -/
def observationObject {n : Nat} (b : PayloadId) : Wire.Object n :=
  .mk .none (.data (.ac (.observation b))) []

/-- Add one observation for each envelope in the due pool. -/
def envelopeObservations {n : Nat} (o : Wire.Object n) : List (Wire.Object n) :=
  match o.msg with
  | .data (.ac (.envelope P)) => [observationObject (envelopePayload P)]
  | _ => []

theorem observation_mem_of_envelope {n : Nat} {o : Wire.Object n} {P : Envelope n}
    (h : o.msg = .data (.ac (.envelope P))) :
    observationObject (envelopePayload P) ∈ envelopeObservations o := by
  simp [envelopeObservations, h]

theorem mem_envelopeObservations {n : Nat} {o d : Wire.Object n}
    (h : d ∈ envelopeObservations o) : ∃ P, o.msg = .data (.ac (.envelope P)) ∧
      d = observationObject (envelopePayload P) := by
  unfold envelopeObservations at h
  split at h
  next P hm => exact ⟨P, hm, List.mem_singleton.mp h⟩
  all_goals exact (List.not_mem_nil h).elim

private theorem observations_unsigned {n : Nat} (o d : Wire.Object n)
    (h : d ∈ envelopeObservations o) (c : Wire.Object n) (hc : Obj.Contains d c) :
    c.auth = .none := by
  obtain ⟨_, _, rfl⟩ := mem_envelopeObservations h
  rcases hc.cases with rfl | ⟨x, hx, _⟩
  · rfl
  · exact (List.not_mem_nil hx).elim

/-- Availability is cumulative, starting at an actual wire release of an envelope. -/
def ReleasedPayload (r : (epbsSystem ep V).Run) (b : PayloadId) (t : Time) : Prop :=
  ∃ (v : V) (o : Wire.Object (Fintype.card V)) (P : Envelope (Fintype.card V)) (τ : Time),
    r.2.releases v o τ ∧ o.msg = .data (.ac (.envelope P)) ∧ envelopePayload P = b ∧ τ ≤ t

theorem ReleasedPayload.mono {r : (epbsSystem ep V).Run} {b : PayloadId} {t u : Time}
    (h : ReleasedPayload r b t) (htu : t ≤ u) : ReleasedPayload r b u := by
  obtain ⟨v, o, P, τ, hr, hm, hb, ht⟩ := h
  exact ⟨v, o, P, τ, hr, hm, hb, ht.trans htu⟩

/-- An observed envelope in the covering schedule is paired with an observation at the same
receipt time. -/
theorem receives_observation (base : Run (epbsFamily ep) E) (g : Time)
    {v : V} {t : Time} {o : Wire.Object (Fintype.card V)} {P : Envelope (Fintype.card V)}
    (hr : (base.injectGST g envelopeObservations).receives v o t)
    (hm : o.msg = .data (.ac (.envelope P))) :
    (base.injectGST g envelopeObservations).receives v
      (observationObject (envelopePayload P)) t := by
  refine base.injectGST_receives_extra g envelopeObservations hr (observation_mem_of_envelope hm) ?_
  intro a ha
  obtain ⟨Q, _, rfl⟩ := mem_envelopeObservations ha
  cases hm

/-- A covering schedule for the external data, before the state-level availability proof. -/
theorem exists_injected_run (p : EnvPoint V) (h0 : 0 ≤ p.horizon)
    (key : Fin (Fintype.card V) ≃ V) (sel : Role → Finset (Fin (Fintype.card V)))
    (hs : (protoOf (epbsFamily ep) p.env).SelAdmits sel) (g : Time) :
    ∃ base : Run (epbsFamily ep) p.env,
      let r := base.injectGST g envelopeObservations
      r.point = p ∧ r.key = key ∧ r.sel = sel ∧ r.ExecutionValid ∧ ¬r.HashCollision ∧
      CommLog.EagerFrom r.point r.log g := by
  obtain ⟨hash, hhash⟩ := Countable.exists_injective_nat (protoOf (epbsFamily ep) p.env).Item
  let base : Run (epbsFamily ep) p.env :=
    ⟨p.faultyAt, p.faultyAt_mono, p.horizon, [], key, sel, p.submit,
      eagerRelay p.env p.faultyAt p.submit, hash, stdIssue _ _, stdVerify _ _ sel⟩
  let r := base.injectGST g envelopeObservations
  have hv := base.injectGST_valid g envelopeObservations h0 hs
    (Run.voteVerification_std base rfl rfl) observations_unsigned
  refine ⟨base, base.injectGST_point .., base.injectGST_key .., base.injectGST_sel .., hv, ?_, ?_⟩
  · apply r.not_hashCollision_of_injective
    rw [Run.injectiveHash_iff, base.injectGST_hash g envelopeObservations]
    exact hhash
  · apply base.injectGST_eagerFrom g envelopeObservations hv
    apply eagerRelay_txs
    have hf := congrArg EnvPoint.faultyAt (base.injectGST_point g envelopeObservations)
    have hσ := congrArg EnvPoint.submit (base.injectGST_point g envelopeObservations)
    change r.faultyAt = base.faultyAt at hf
    change r.submit = base.submit at hσ
    rw [base.injectGST_relay g envelopeObservations, hf, hσ]

end Consensus.EpbsGoldilocks

end
