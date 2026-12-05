module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SampleTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The optimistic FULL read: the payload side

G4(b) conjunct 3 reads `⟨b, FULL⟩` in the slot-`(s+1)` batch. Beyond the beacon read (conjunct 2),
a FULL node needs its payload ready at the reader: an envelope binding `b` held, and a sample of
its payload. `PromptRelease` has `b`'s honest builder release the binding envelope in the
proposal's first delay; the builder holds it after the release
(`event_holds_released_envelope`), so it was admitted by then (`envelope_admitted`); after the
GST it reaches every honest reader within a delay (`envelope_held_before_of_max`), and the
availability service samples it within a further delay of the reader's wake
(`sample_before_max`). Stock Goldilocks has no payload and no analogue. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A prompt release is an honest admission of the binding envelope**: `b`'s builder sends or
admits an envelope binding `b` at an event at most `ts(b.slot) + Δ`, honest then, and `b`'s
payload is available from the release on (ServiceR's first clause). -/
theorem promptRelease_admitted (hv : (epbsSystem ep V).Valid r) {avail : PayloadId → Time → Prop}
    (hS : ServiceR r avail) {b : Beacon (Fintype.card V)} (hPR : PromptRelease ep r b) :
    ∃ (P : Envelope (Fintype.card V)) (i : Nat) (u : Time), P.Binds b id ∧
      SendOrAdmitAt r (r.2.key b.acPayload.bid.builder) i (.envelope P) ∧
      r.2.point.HonestAt (r.2.key b.acPayload.bid.builder) (evtTime r i) ∧
      evtTime r i ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC ∧ avail (payloadId b) u ∧
      u ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC := by
  obtain ⟨P, o, u, -, hu, hhon, hrel, hm, ha, hb⟩ := hPR
  have hav := hS.1 _ b P o u hhon (congrArg r.2.key hb.1) hb hrel hm ha
  obtain ⟨i, hi, ho⟩ := hrel
  have hti : evtTime r i = u := by
    rcases hi with h | ⟨x, h⟩ <;> exact evtTime_of h
  have hil : i < r.2.events.length := by
    rcases hi with h | ⟨x, h⟩ <;> exact (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨i', hi', hs⟩ := envelope_admitted hv _ (event_holds_released_envelope r hm ha hi ho)
  have hle : evtTime r i' ≤ evtTime r i := evtTime_le_evtTime hv (by omega) hil
  exact ⟨P, i', u, hb, hs, fun hf => hhon (r.2.point.faultyAt_mono (hti ▸ hle) hf),
    (hle.trans hti.le).trans hu, hav, hu⟩

/-- **A promptly released payload is ready at an honest reader** a delay after the later of its
wake and `ts(b.slot) + 2Δ`. Let the GST be at most `ts(b.slot) + Δ`, and `y` be honest at a call
`k` at or after `ts(b.slot) + 2Δ` within the service horizon `z`, not restarted after
`ts(b.slot) + Δ`, and honest and awake from `w ≥ 0` through `d := max w (ts(b.slot) + 2Δ) + Δ ≤
horizon`. Then at a cut of `y` in `[w, d)`, `y` holds an envelope binding `b` and a sample of its
payload: `b`'s payload is ready there. -/
theorem payload_ready_of_release (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : ServiceR r avail) {g z : Time}
    (hnet : NetService r g z) {b : Beacon (Fintype.card V)} (hPR : PromptRelease ep r b)
    (hg : g ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k) (hz : evtTime r k ≤ z)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC)
    (hk : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ evtTime r k) {w : Time} (hw : 0 ≤ w)
    (hH : max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC ≤ r.2.horizon)
    (hHon : r.2.point.HonestAt y (max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC))
    (hAwake : r.2.point.AwakeOnClosed y w
      (max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC)) :
    ∃ j ≤ r.2.events.length, w ≤ r.2.cutTime j ∧
      r.2.cutTime j < max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC ∧
      ReadyPayload b (Reads.atCut r y j).node.ac.holds (Reads.atCut r y j).node.ac.sampled id := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  set T : Time := 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC with hT
  obtain ⟨P, i, u, hb, hs, hx, hiT, hav, hu⟩ := promptRelease_admitted hv hS hPR
  have hd : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ T := by
    have h1 := deadline_le (r := r) (y := y) (k := k) (τ := max (evtTime r i) g)
      (δ := r.1.ΔAC) hrs
    have h2 : max (max (evtTime r i) g) (4 * r.1.ΔAC * b.slot + r.1.ΔAC) ≤
        4 * r.1.ΔAC * b.slot + r.1.ΔAC := max_le (max_le hiT hg) le_rfl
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
  obtain ⟨j, hj, hjlo, hjlt, hjP, rc, -, hsam⟩ := sample_before_max hS hb hav hw hheld hfirst
    (hle.trans hH) (fun hf' => hHon (r.2.point.faultyAt_mono hle hf'))
    (fun τ h₁ h₂ => hAwake τ h₁ (h₂.trans hle))
  refine ⟨j, hj, le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hjlo,
    lt_of_lt_of_le hjlt hle, P', ⟨e₀, hjP⟩, hb, rc, ?_⟩
  obtain ⟨-, h1, h2, h3⟩ := hb
  have hid : (⟨P'.slot, P'.root, P'.payload⟩ : PayloadId) = payloadId b := by
    simp only [payloadId, h1, h2, ← h3, id]
  rw [hid]
  exact hsam

/-- **A ready payload stays ready** at every later cut within the execution: envelopes and
samples persist, restarts included (`envelope_mono`, `samples_mono`). -/
theorem readyPayload_persist (hv : (epbsSystem ep V).Valid r) {b : Beacon (Fintype.card V)}
    {y : V} {j m : Nat} (hjm : j ≤ m) (hm : m ≤ r.2.events.length)
    (h : ReadyPayload b (Reads.atCut r y j).node.ac.holds (Reads.atCut r y j).node.ac.sampled
      id) :
    ReadyPayload b (Reads.atCut r y m).node.ac.holds (Reads.atCut r y m).node.ac.sampled id := by
  obtain ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := h
  exact ⟨P, ⟨u, envelope_mono r.2 hv y hjm hm hu⟩, hb, ⟨w, samples_mono r.2 y hjm hw⟩⟩

end Consensus.EpbsGoldilocks

end
