module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.ProtocolBlocks.Lemmas.Model.InjectGST
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FutureSlot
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

theorem envelopePayload_eq {n : Nat} (P : Envelope n) :
    envelopePayload P = ⟨P.slot, P.root, P.payload⟩ := by rfl

theorem payloadId_of_binds {n : Nat} {P : Envelope n} {B : Beacon n} (h : P.Binds B id) :
    payloadId B = envelopePayload P := by
  obtain ⟨-, hslot, hroot, hdata⟩ := h
  simp only [payloadId, envelopePayload, hslot, hroot, ← hdata, id_eq]

/-- A sample is a bare unsigned object: its envelope is sent separately. -/
def observationObject {n : Nat} (b : PayloadId) : Wire.Object n :=
  .mk .none (.data (.ac (.observation b))) []

theorem observationObject_eq {n : Nat} (b : PayloadId) :
    (observationObject b : Wire.Object n) = .mk .none (.data (.ac (.observation b))) [] := by rfl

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

/-- Neither an envelope in the due pool nor its injected observation is filtered
by the receiver's future-slot check, independently of the receiver's clock. -/
theorem envelope_and_observation_not_future {p : Public} (L : Family.Local ep p)
    {o : Wire.Object p.n} {P : Envelope p.n} (h : o.msg = .data (.ac (.envelope P))) :
    ¬ Family.futureSlot L o ∧ ¬ Family.futureSlot L (observationObject (envelopePayload P)) := by
  refine ⟨Family.not_futureSlot_of_msg L ?_ ?_ ?_, Family.not_futureSlot_of_msg L ?_ ?_ ?_⟩
  · intro _ h'; rw [h] at h'; cases h'
  · intro _ h'; rw [h] at h'; cases h'
  · intro _ h'; rw [h] at h'; cases h'
  · intro _ h'; cases h'
  · intro _ h'; cases h'
  · intro _ h'; cases h'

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

theorem releasedPayload_iff (r : (epbsSystem ep V).Run) (b : PayloadId) (t : Time) :
    ReleasedPayload r b t ↔
      ∃ (v : V) (o : Wire.Object (Fintype.card V)) (P : Envelope (Fintype.card V)) (τ : Time),
        r.2.releases v o τ ∧ o.msg = .data (.ac (.envelope P)) ∧ envelopePayload P = b ∧ τ ≤ t := by
  rfl

theorem ReleasedPayload.mono {r : (epbsSystem ep V).Run} {b : PayloadId} {t u : Time}
    (h : ReleasedPayload r b t) (htu : t ≤ u) : ReleasedPayload r b u := by
  obtain ⟨v, o, P, τ, hr, hm, hb, ht⟩ := h
  exact ⟨v, o, P, τ, hr, hm, hb, ht.trans htu⟩

theorem ReleasedPayload.intro_release {r : (epbsSystem ep V).Run} {v o P b t u}
    (hr : r.2.releases v o t) (hm : o.msg = .data (.ac (.envelope P)))
    (hb : envelopePayload P = b) (ht : t ≤ u) : ReleasedPayload r b u :=
  ⟨v, o, P, t, hr, hm, hb, ht⟩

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

private theorem injected_released_root (base : Run (epbsFamily ep) E) (g : Time)
    (p : Wire.Object (Fintype.card V) → Prop)
    (hexcl : ∀ b, ¬ p (observationObject b)) (i : Nat)
    {o d : Wire.Object (Fintype.card V)}
    (ho : o ∈ (base.injectGST g envelopeObservations).releasesAt i) (hd : Obj.Contains o d)
    (hm : p d) : ∃ j ≤ i, d ∈ (base.injectGST g envelopeObservations).releasesAt j := by
  let r := base.injectGST g envelopeObservations
  let Q := fun k (x : Wire.Object (Fintype.card V)) =>
    p x → ∃ j < k, x ∈ r.releasesAt j
  have hclosed := r.closed_of_sources Q (fun _ => True)
    (fun h hQ hb => (hQ hb).imp fun j ⟨hj, hrel⟩ => ⟨hj.trans_le h, hrel⟩)
    (fun _ _ _ _ _ => trivial)
    (fun k _ x hx _ => ⟨k, Nat.lt_succ_self k, hx⟩) ?_ i trivial o ho d hd hm
  · exact hclosed.imp fun j ⟨hj, hrel⟩ => ⟨Nat.le_of_lt_succ hj, hrel⟩
  intro k v x t _ hdel
  obtain ⟨_, j, hj, _, y, _, _, _, hy, hxy⟩ := base.injectGST_sourceAt g envelopeObservations hdel
  rcases hxy with rfl | hxy
  · exact Or.inr ⟨j, hj, trivial, hy⟩
  · left
    obtain ⟨P, _, rfl⟩ := mem_envelopeObservations hxy
    intro z hz hb
    rcases hz.cases with rfl | ⟨x, hx, _⟩
    · exact (hexcl (envelopePayload P) hb).elim
    · exact (List.not_mem_nil hx).elim

/-- Carried envelopes in the covering run come from earlier actual root releases. -/
theorem injected_released_envelope (base : Run (epbsFamily ep) E) (g : Time) (i : Nat)
    {o d : Wire.Object (Fintype.card V)} {P : Envelope (Fintype.card V)}
    (ho : o ∈ (base.injectGST g envelopeObservations).releasesAt i) (hd : Obj.Contains o d)
    (hm : d.msg = .data (.ac (.envelope P))) :
    ∃ j ≤ i, d ∈ (base.injectGST g envelopeObservations).releasesAt j :=
  injected_released_root base g (fun x => x.msg = .data (.ac (.envelope P)))
    (fun _ h => by cases h) i ho hd hm

/-- Injected observations cannot introduce a HEAD vote, including through carried parts. -/
theorem injected_released_head (base : Run (epbsFamily ep) E) (g : Time) (i : Nat)
    {o d : Wire.Object (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (ho : o ∈ (base.injectGST g envelopeObservations).releasesAt i) (hd : Obj.Contains o d)
    (hm : d.msg = .data (.ac (.head a))) :
    ∃ j ≤ i, d ∈ (base.injectGST g envelopeObservations).releasesAt j :=
  injected_released_root base g (fun x => x.msg = .data (.ac (.head a)))
    (fun _ h => by cases h) i ho hd hm

private theorem injected_root_of_disclosure (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid)
    (p : Wire.Object (Fintype.card V) → Prop) (hexcl : ∀ b, ¬p (observationObject b))
    {v : V} {t : Time} {o d : Wire.Object (Fintype.card V)}
    (h : let r := base.injectGST g envelopeObservations; r.releases v o t ∨ r.receives v o t)
    (hd : Obj.Contains o d) (hm : p d) :
    let r := base.injectGST g envelopeObservations
    ∃ w u, u ≤ t ∧ r.releases w d u := by
  let r := base.injectGST g envelopeObservations
  have root {v' : V} {u : Time} {i : Nat} (hs : r.SendsAt v' i u)
      (ho : o ∈ r.releasesAt i) (hut : u ≤ t) : ∃ w u, u ≤ t ∧ r.releases w d u := by
    obtain ⟨j, hji, hj⟩ := injected_released_root base g p hexcl i ho hd hm
    change d ∈ r.releasesAt j at hj
    obtain ⟨ei, hei, _, htime⟩ := hs.exists_event
    cases hje : r.events[j]? with
    | none =>
      simp only [Run.releasesAt, hje] at hj
      exact (List.not_mem_nil hj).elim
    | some ej =>
      have hsend : r.SendsAt ej.node j ej.time := by
        cases ej with
        | tick => exact Or.inl hje
        | deliver => exact Or.inr ⟨_, hje⟩
        | restart =>
          simp only [Run.releasesAt, hje] at hj
          exact (List.not_mem_nil hj).elim
      have hle : ej.time ≤ u := by
        rcases hji.lt_or_eq with hl | rfl
        · exact (r.time_le_of_lt hv.sorted hl hei hje).trans_eq htime
        · exact le_of_eq ((Option.some.inj (hje.symm.trans hei)) ▸ htime)
      exact ⟨ej.node, ej.time, hle.trans hut, j, hsend, hj⟩
  rcases h with ⟨i, hs, ho⟩ | ⟨i, hi⟩
  · exact root hs ho le_rfl
  · obtain ⟨_, j, _, w, x, u, hu, hs, hx, hd'⟩ :=
      base.injectGST_sourceAt g envelopeObservations hi
    rcases hd' with rfl | hd'
    · exact root hs hx hu
    · obtain ⟨_, _, rfl⟩ := mem_envelopeObservations hd'
      rcases hd.cases with rfl | ⟨_, hn, _⟩
      · exact (hexcl _ hm).elim
      · exact (List.not_mem_nil hn).elim

/-- A disclosed HEAD in this schedule has a root release no later than its disclosure. -/
theorem injected_head_release_of_disclosure (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid)
    {v : V} {t : Time} {o d : Wire.Object (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (h : let r := base.injectGST g envelopeObservations; r.releases v o t ∨ r.receives v o t)
    (hd : Obj.Contains o d) (hm : d.msg = .data (.ac (.head a))) :
    let r := base.injectGST g envelopeObservations
    ∃ w u, u ≤ t ∧ r.releases w d u :=
  injected_root_of_disclosure base g hv (fun x => x.msg = .data (.ac (.head a)))
    (fun _ h => by cases h) h hd hm

/-- A disclosed proposal item in this schedule was emitted by an engine duty. -/
theorem injected_item_release_of_disclosure (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid)
    {v : V} {t : Time} {o d : Wire.Object (Fintype.card V)} {a : Wire.Item (Fintype.card V)}
    (h : let r := base.injectGST g envelopeObservations; r.releases v o t ∨ r.receives v o t)
    (hd : Obj.Contains o d) (hm : d.msg = .item a) :
    let r := base.injectGST g envelopeObservations
    ∃ w u, u ≤ t ∧ r.releases w d u :=
  injected_root_of_disclosure base g hv (fun x => x.msg = .item a)
    (fun _ h => by cases h) h hd hm

/-- Carried envelopes get an observation at the carrier's delivery time, even if the
envelope and carrier were both released during the same tick. -/
theorem receives_observation_of_contains (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid)
    {v : V} {t : Time} {o d : Wire.Object (Fintype.card V)} {P : Envelope (Fintype.card V)}
    (hr : (base.injectGST g envelopeObservations).receives v o t)
    (hc : Obj.Contains o d) (hm : d.msg = .data (.ac (.envelope P))) :
    (base.injectGST g envelopeObservations).receives v
      (observationObject (envelopePayload P)) t := by
  classical
  obtain ⟨i, hi⟩ := hr
  have hnot : ∀ a, o ∉ envelopeObservations a := by
    intro a ha
    obtain ⟨Q, _, rfl⟩ := mem_envelopeObservations ha
    rcases hc.cases with rfl | ⟨_, hn, _⟩
    · cases hm
    · exact (List.not_mem_nil hn).elim
  obtain ⟨_, k, hki, _, a, _, _, _, ha, hchoice⟩ :=
    base.injectGST_sourceAt g envelopeObservations hi
  rcases hchoice with rfl | hchoice
  · let r := base.injectGST g envelopeObservations
    obtain ⟨j, hjk, hj⟩ := injected_released_envelope base g k ha hc hm
    have hex : ∃ j, d ∈ r.releasesAt j := ⟨j, hj⟩
    let m := Nat.find hex
    have hrel : d ∈ r.releasesAt m := Nat.find_spec hex
    have hbound : m < i := ((Nat.find_min' hex hj).trans hjk).trans_lt hki
    cases he : r.events[m]? with
    | none =>
      simp only [Run.releasesAt, he] at hrel
      exact (List.not_mem_nil hrel).elim
    | some e =>
      have htime : e.time ≤ t := r.time_le_of_lt hv.sorted hbound hi he
      apply base.injectGST_receives_extra_of_source g envelopeObservations hi hnot he
        htime hrel (observation_mem_of_envelope hm)
      intro l hl
      obtain ⟨m, hm', hr⟩ := injected_released_envelope base g l hl hc hm
      exact (Nat.find_min' hex hr).trans hm'
  · exact (hnot a hchoice).elim

/-- Disclosure, whether by delivery or release, proves availability by the disclosure time. -/
theorem injected_available_of_disclosure (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid)
    {v : V} {t : Time} {o d : Wire.Object (Fintype.card V)} {P : Envelope (Fintype.card V)}
    (h : let r := base.injectGST g envelopeObservations; r.releases v o t ∨ r.receives v o t)
    (hd : Obj.Contains o d) (hm : d.msg = .data (.ac (.envelope P))) :
    ReleasedPayload ⟨E, base.injectGST g envelopeObservations⟩ (envelopePayload P) t := by
  obtain ⟨w, u, hu, hr⟩ := injected_root_of_disclosure base g hv
    (fun x => x.msg = .data (.ac (.envelope P))) (fun _ h => by cases h) h hd hm
  exact ReleasedPayload.intro_release hr hm rfl hu

/-- Observations inherited by release or delivery trace to an earlier envelope release. -/
theorem injected_observation_sources (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid)
    (noroot : ∀ i, ∀ o ∈ (base.injectGST g envelopeObservations).releasesAt i,
      ∀ b, o.msg ≠ .data (.ac (.observation b))) :
    let r := base.injectGST g envelopeObservations
    (∀ i, ∀ o ∈ r.releasesAt i, ∀ x ∈ o.parts, ∀ b,
      x.msg = .data (.ac (.observation b)) → ReleasedPayload ⟨E, r⟩ b (r.cutTime (i+1))) ∧
    ∀ (i : Nat) (v : V) (o : Wire.Object (Fintype.card V)) (t : Time),
      r.events[i]? = some (Event.deliver v o t) → ∀ x ∈ o.parts, ∀ b,
        x.msg = .data (.ac (.observation b)) → ReleasedPayload ⟨E, r⟩ b t := by
  let r := base.injectGST g envelopeObservations
  let Q := fun k (x : Wire.Object (Fintype.card V)) =>
    ∀ a, x.msg = .data (.ac (.observation a)) →
      ∃ (j : Nat) (e : Event V (Wire.Object (Fintype.card V))),
        j < k ∧ r.events[j]? = some e ∧ ReleasedPayload ⟨E, r⟩ a e.time
  have sources (k : Nat) (w : V) (x : Wire.Object (Fintype.card V)) (u : Time)
      (hk : r.events[k]? = some (.deliver w x u)) :
      (∀ y, Obj.Contains x y → Q k y) ∨ ∃ j < k, True ∧ x ∈ r.releasesAt j := by
    obtain ⟨_, j, hj, z, p, τ, hτ, hs, ho, hx⟩ :=
      base.injectGST_sourceAt g envelopeObservations hk
    rcases hx with rfl | hx
    · exact Or.inr ⟨j, hj, trivial, ho⟩
    obtain ⟨P, hm, rfl⟩ := mem_envelopeObservations hx
    left
    intro y hy a ha
    rcases hy.cases with rfl | ⟨z', hz', _⟩
    · have hba : envelopePayload P = a := Message.observation.inj
        (Wire.Body.ac.inj (Msg.data.inj ha))
      obtain ⟨e, he, _, ht⟩ := hs.exists_event
      exact ⟨j, e, hj, he, ReleasedPayload.intro_release ⟨j, hs, ho⟩ hm hba (le_of_eq ht.symm)⟩
    · exact (List.not_mem_nil hz').elim
  have mono {k l : Nat} {x : Wire.Object (Fintype.card V)} (hkl : k ≤ l) (h : Q k x) :
      Q l x := by
    intro a ha
    obtain ⟨k', e, hlt, he, hA⟩ := h a ha
    exact ⟨k', e, hlt.trans_le hkl, he, hA⟩
  have closed := r.closed_of_sources Q (fun _ => True) mono (fun _ _ _ _ _ => trivial)
    (fun k _ x hx a ha => (noroot k x hx a ha).elim) (fun k w x u _ => sources k w x u)
  constructor
  · intro i o ho x hx b hb
    change o ∈ r.releasesAt i at ho
    obtain ⟨j, e, hj, he, hA⟩ := closed i trivial o ho x hx b hb
    cases hi : r.events[i]? with
    | none => simp [Run.releasesAt, hi] at ho
    | some f =>
      have ht : r.cutTime (i+1) = f.time := by simp only [Run.cutTime, hi]
      rw [ht]
      rcases (Nat.le_of_lt_succ hj).lt_or_eq with h | rfl
      · exact hA.mono (r.time_le_of_lt hv.sorted h hi he)
      · exact (Option.some.inj (he.symm.trans hi)) ▸ hA
  · intro i v o t hi d hd b hb
    have hQ : Q i d := by
      rcases sources i v o t hi with h | ⟨j, hj, _, hr⟩
      · exact h d hd
      · exact mono (Nat.succ_le_of_lt hj) (closed j trivial o hr d hd)
    obtain ⟨j, e, hj, he, hA⟩ := hQ b hb
    exact hA.mono (r.time_le_of_lt hv.sorted hj hi he)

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
