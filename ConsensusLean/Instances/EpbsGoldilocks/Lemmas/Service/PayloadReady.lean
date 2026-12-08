module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # A payload admitted honestly in time is ready at an honest reader

If an honest node sends or admits an envelope binding `b` by `T₀`, after the GST, and `b`'s
payload is available from `T₀` on, then an honest reader that calls at or after `T₀ + Δ`, awake
from `w`, holds the envelope and a sample of the payload at a cut before `max w (T₀ + Δ) + Δ`
(`payload_ready_of_admitted`: the network relays the envelope, `envelope_held_before_of_max`,
and the availability service samples it, `sample_before_max`). At an honest proposal this reaches
the proposal's read state (`proposalRead_payload_ready`). -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A ready payload stays ready** at every later cut within the execution: envelopes and
samples persist, restarts included (`envelope_mono`, `samples_mono`). -/
theorem readyPayload_persist (hv : (epbsSystem ep V).Valid r) {b : Beacon (Fintype.card V)}
    {y : V} {j m : Nat} (hjm : j ≤ m) (hm : m ≤ r.2.events.length)
    (h : ReadyPayload b (Reads.atCut r y j).node.ac.holds (Reads.atCut r y j).node.ac.sampled
      id) :
    ReadyPayload b (Reads.atCut r y m).node.ac.holds (Reads.atCut r y m).node.ac.sampled id := by
  obtain ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := h
  exact ⟨P, ⟨u, envelope_mono r.2 hv y hjm hm hu⟩, hb, ⟨w, samples_mono r.2 y hjm hw⟩⟩

/-- **An honestly admitted, available payload is ready at an honest reader.** Let an honest `x`
send or admit, at an event by `T₀`, an envelope `P` binding `b`, with `b`'s payload available at
a time `u ≤ T₀` and the GST `g ≤ T₀`. Let `y` be honest at a call `k` at or after `T₀ + Δ`
within the service horizon `z`, with every restart up to `k` by `T₀`, and honest and awake from
`w ≥ 0` through `d := max w (T₀ + Δ) + Δ ≤ horizon`. Then at a cut of `y` in `[w, d)`, `b`'s
payload is ready. -/
theorem payload_ready_of_admitted (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) {g z : Time}
    (hnet : NetService r g z) {b : Beacon (Fintype.card V)} {P : Envelope (Fintype.card V)}
    (hP : P.Binds b id) {x : V} {i : Nat} (hs : SendOrAdmitAt r x i (.envelope P))
    (hx : r.2.point.HonestAt x (evtTime r i)) {T₀ u : Time} (hiT : evtTime r i ≤ T₀)
    (hav : avail (payloadId b) u) (hu : u ≤ T₀) (hg : g ≤ T₀) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k) (hz : evtTime r k ≤ z)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ T₀)
    (hk : T₀ + r.1.ΔAC ≤ evtTime r k) {w : Time} (hw : 0 ≤ w)
    (hH : max w (T₀ + r.1.ΔAC) + r.1.ΔAC ≤ r.2.horizon)
    (hHon : r.2.point.HonestAt y (max w (T₀ + r.1.ΔAC) + r.1.ΔAC))
    (hAwake : r.2.point.AwakeOnClosed y w (max w (T₀ + r.1.ΔAC) + r.1.ΔAC)) :
    ∃ j ≤ r.2.events.length, w ≤ r.2.cutTime j ∧
      r.2.cutTime j < max w (T₀ + r.1.ΔAC) + r.1.ΔAC ∧
      ReadyPayload b (Reads.atCut r y j).node.ac.holds (Reads.atCut r y j).node.ac.sampled id := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  set T : Time := T₀ + r.1.ΔAC with hT
  have hd : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ T := by
    have h1 := deadline_le (r := r) (y := y) (k := k) (τ := max (evtTime r i) g)
      (δ := r.1.ΔAC) hrs
    have h2 : max (max (evtTime r i) g) T₀ ≤ T₀ := max_le (max_le hiT hg) le_rfl
    linarith
  obtain ⟨u', hu'T, hu'⟩ := envelope_held_before_of_max hv hnet hx hs hy hc hz hd hk
  -- the first stamp `e₀` of `P` at `y`'s final cut
  have hkl : k < r.2.events.length := hc.1
  let Lf := (Reads.atCut r y r.2.events.length).node.ac.envelopes
  have huf : (P, u') ∈ Lf := envelope_mono r.2 hv y hkl.le le_rfl hu'
  let Fs := Lf.toFinset.filter (fun q : Envelope (Fintype.card V) × Time => q.1 = P)
  obtain ⟨q, hq, hmin⟩ := Fs.exists_min_image Prod.snd
    ⟨(P, u'), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huf, rfl⟩⟩
  obtain ⟨hqL, hqP⟩ := Finset.mem_filter.mp hq
  obtain ⟨P', e₀⟩ := q
  simp only at hqP
  subst hqP
  have hheld : (P', e₀) ∈ Lf := List.mem_toFinset.mp hqL
  have hfirst : ∀ τ, (P', τ) ∈ Lf → e₀ ≤ τ := fun τ hτ =>
    hmin (P', τ) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτ, rfl⟩)
  have he₀ : e₀ < T := lt_of_le_of_lt (hfirst u' huf) hu'T
  have hle : max (max u w) e₀ + r.1.ΔAC ≤ max w T + r.1.ΔAC := by
    have : max (max u w) e₀ ≤ max w T :=
      max_le (max_le (le_max_of_le_right (by linarith)) (le_max_left _ _))
        (le_max_of_le_right he₀.le)
    linarith
  obtain ⟨j, hj, hjlo, hjlt, hjP, rc, -, hsam⟩ := sample_before_max hS hP hav hw hheld hfirst
    (hle.trans hH) (fun hf' => hHon (r.2.point.faultyAt_mono hle hf'))
    (fun τ h₁ h₂ => hAwake τ h₁ (h₂.trans hle))
  refine ⟨j, hj, le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hjlo,
    lt_of_lt_of_le hjlt hle, P', ⟨e₀, hjP⟩, hP, rc, ?_⟩
  obtain ⟨-, h1, h2, h3⟩ := hP
  have hid : (⟨P'.slot, P'.root, P'.payload⟩ : PayloadId) = payloadId b := by
    simp only [payloadId, h1, h2, ← h3, id]
  rw [hid]
  exact hsam

set_option backward.isDefEq.respectTransparency false in
/-- **Readiness at the cut before a proposal reaches the proposal's read state**: the read state
is the slot-start tick duty on the clocked state, and duties keep envelopes and observations. -/
theorem proposalRead_readyPayload {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot) {b : Beacon (Fintype.card V)}
    (h : ReadyPayload b (Reads.atCut r (r.2.key C.proposer) i).node.ac.holds
      (Reads.atCut r (r.2.key C.proposer) i).node.ac.sampled id) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
    ReadyPayload b L.node.ac.holds L.node.ac.sampled id := by
  intro L
  obtain ⟨-, -, -, -, -, -, -, -, -, hreach⟩ := proposed_walk_read hC hpos
  let Q := fun U : Family.Local ep (Model.pubOf r.1) =>
    ReadyPayload b U.node.ac.holds U.node.ac.sampled id
  have grow : ∀ {U W : Family.Local ep (Model.pubOf r.1)},
      U.node.ac.envelopes ⊆ W.node.ac.envelopes →
      U.node.ac.observations ⊆ W.node.ac.observations → Q U → Q W :=
    fun he ho ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ => ⟨P, ⟨u, he hu⟩, hb, ⟨w, ho hw⟩⟩
  exact hreach Q (fun U d hU => grow (act_envelopes_subset U d) (observations_act U d) hU)
    (fun U o ds hU => grow (recordOwn_envelopes_subset U o ds) (samples_recordOwn U o ds) hU)
    (fun U u tx hU => hU) h

/-- **An honestly admitted, available payload is ready at the proposal's read state**:
`payload_ready_of_admitted` with the proposer's tick as the reader's call, the readiness cut
before the proposal event (`readyPayload_persist`) and `proposalRead_readyPayload`. The relay and
sample deadline `max w (T₀ + Δ) + Δ` is at most the proposal's slot start. -/
theorem proposalRead_payload_ready (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) {g z : Time}
    (hnet : NetService r g z) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    {b : Beacon (Fintype.card V)} {P : Envelope (Fintype.card V)}
    (hP : P.Binds b id) {x : V} {j : Nat} (hs : SendOrAdmitAt r x j (.envelope P))
    (hx : r.2.point.HonestAt x (evtTime r j)) {T₀ u : Time} (hjT : evtTime r j ≤ T₀)
    (hav : avail (payloadId b) u) (hu : u ≤ T₀) (hg : g ≤ T₀)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ T₀) {w : Time}
    (hw : 0 ≤ w) (hT : max w (T₀ + r.1.ΔAC) + r.1.ΔAC ≤ 4 * r.1.ΔAC * C.slot)
    (hH : max w (T₀ + r.1.ΔAC) + r.1.ΔAC ≤ r.2.horizon)
    (hHon : r.2.point.HonestAt (r.2.key C.proposer) (max w (T₀ + r.1.ΔAC) + r.1.ΔAC))
    (hAwake : r.2.point.AwakeOnClosed (r.2.key C.proposer) w
      (max w (T₀ + r.1.ΔAC) + r.1.ΔAC)) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
    ReadyPayload b L.node.ac.holds L.node.ac.sampled id := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := evtTime_of hC.1
  have hil : i < r.2.events.length := hcall.1
  obtain ⟨k, hk, -, hkt, hR⟩ := payload_ready_of_admitted hv hS hnet hP hs hx hjT hav hu hg hy
    hcall hz hrs (by rw [hti]; linarith [le_max_right w (T₀ + r.1.ΔAC)]) hw hH hHon hAwake
  -- the readiness cut is at or before the proposal's cut
  have hki : k ≤ i := by
    by_contra hn
    have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (i + 1) k (by omega) hk
    change r.2.cutTime (i + 1) ≤ r.2.cutTime k at hmono
    have : r.2.cutTime (i + 1) = evtTime r i := by
      simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hil]
    linarith
  exact proposalRead_readyPayload hC hpos (readyPayload_persist hv hki hil.le hR)

/-- **Every FULL edge on a node's line is ready at the proposal's read state.** For a node `x`
and the proposal `C`, let every FULL edge `⟨B, FULL⟩` at or above `x` in the proposer's erased
read frame have an envelope binding `B` sent or admitted by an honest node by `T₀` and `B`'s
payload available by `T₀`. With the GST and the proposer's restarts by `T₀`, the proposer honest
and awake on `[w, max w (T₀ + Δ) + Δ]`, and that deadline at most the proposal's slot start, every
such `B` has its payload ready in the erased read state (`proposalRead_payload_ready`): the FULL
part of the walk domain on `x`'s line. -/
theorem proposalRead_line_ready (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) {g z : Time}
    (hnet : NetService r g z) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z) {T₀ : Time}
    (hg : g ≤ T₀) (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ T₀)
    {w : Time} (hw : 0 ≤ w) (hT : max w (T₀ + r.1.ΔAC) + r.1.ΔAC ≤ 4 * r.1.ΔAC * C.slot)
    (hH : max w (T₀ + r.1.ΔAC) + r.1.ΔAC ≤ r.2.horizon)
    (hHon : r.2.point.HonestAt (r.2.key C.proposer) (max w (T₀ + r.1.ΔAC) + r.1.ΔAC))
    (hAwake : r.2.point.AwakeOnClosed (r.2.key C.proposer) w
      (max w (T₀ + r.1.ΔAC) + r.1.ΔAC)) {x : Node}
    (hadm : ∀ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)).tree,
      Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)) ⟨B.root, .full⟩ x →
      ∃ (P : Envelope (Fintype.card V)) (y : V) (j : Nat) (u : Time), P.Binds B id ∧
        SendOrAdmitAt r y j (.envelope P) ∧ r.2.point.HonestAt y (evtTime r j) ∧
        evtTime r j ≤ T₀ ∧ avail (payloadId B) u ∧ u ≤ T₀) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
    ∀ B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree,
      Extends (eraseFrame (Goldilocks.Node.frame L.node)) ⟨B.root, .full⟩ x →
      ReadyPayload B (eraseState L.node.ac).holds (eraseState L.node.ac).sampled id := by
  intro L B hB hBx
  obtain ⟨P, y, j, u, hP, hs, hyj, hjT, hav, hu⟩ := hadm B hB hBx
  exact proposalRead_payload_ready hv hS hnet hC hpos hy hcall hz hP hs hyj hjT hav hu hg hrs hw
    hT hH hHon hAwake

/-- **A ready payload at an honest cut is an honest admission and an availability**, the
per-edge premise of `proposalRead_line_ready`: the held envelope was sent or admitted by the node
at an earlier event (`envelope_admitted`), and the sample is available at its stamp by sample
soundness, both by the cut's time. With `full_source_evidence` (a FULL edge below an honest
ballot's target is ready at its caster's next cut) this discharges the premise from a counted
honest ballot. -/
theorem admission_of_ready (hv : (epbsSystem ep V).Valid r) {avail : PayloadId → Time → Prop}
    (hSS : SampleSound r avail) {y : V} {m : Nat} (hm : m ≤ r.2.events.length)
    (hy : r.2.point.HonestAt y (r.2.cutTime m)) {B : Beacon (Fintype.card V)}
    (h : ReadyPayload B (Reads.atCut r y m).node.ac.holds (Reads.atCut r y m).node.ac.sampled
      id) :
    ∃ (P : Envelope (Fintype.card V)) (j : Nat) (u : Time), P.Binds B id ∧
      SendOrAdmitAt r y j (.envelope P) ∧ r.2.point.HonestAt y (evtTime r j) ∧
      evtTime r j ≤ r.2.cutTime m ∧ avail (payloadId B) u ∧ u ≤ r.2.cutTime m := by
  obtain ⟨P, hh, hP, ⟨u, hu⟩⟩ := h
  obtain ⟨j, hj, hs⟩ := envelope_admitted hv y hh
  have hjm : evtTime r j ≤ r.2.cutTime m :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono (j + 1) m hj hm
  have hid : (⟨P.slot, P.root, P.payload⟩ : PayloadId) = payloadId B := by
    obtain ⟨-, h1, h2, h3⟩ := hP
    simp only [payloadId, h1, h2, ← h3, id]
  have hu' : (payloadId B, u) ∈ Reads.samples (Reads.atCut r y m).node.ac := hid ▸ hu
  exact ⟨P, j, u, hP, hs, fun hf => hy (r.2.point.faultyAt_mono hjm hf), hjm,
    hSS y m hm hy _ _ hu', sample_time_le_cut r.2 hv y hm hu'⟩

end Consensus.EpbsGoldilocks

end
