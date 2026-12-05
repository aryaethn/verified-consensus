module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticBase
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ViableLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViableHead
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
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

/-- **A promptly released payload is ready at every read from a delay after the later of the
reader's wake and `ts(b.slot) + 2Δ`**: `payload_ready_of_release` and `readyPayload_persist`. -/
theorem payload_ready_at_read (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : ServiceR r avail) {g z : Time}
    (hnet : NetService r g z) {b : Beacon (Fintype.card V)} (hPR : PromptRelease ep r b)
    (hg : g ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k) (hz : evtTime r k ≤ z)
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC)
    (hk : 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC ≤ evtTime r k) {w : Time} (hw : 0 ≤ w)
    (hH : max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC ≤ r.2.horizon)
    (hHon : r.2.point.HonestAt y (max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC))
    (hAwake : r.2.point.AwakeOnClosed y w
      (max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC))
    {u : Time} (hu : max w (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) + r.1.ΔAC ≤ u) :
    ReadyPayload b (localAt ep r y u).node.ac.holds (localAt ep r y u).node.ac.sampled id := by
  obtain ⟨j, hj, -, hjt, hR⟩ := payload_ready_of_release hv hS hnet hPR hg hy hc hz hrs hk hw hH
    hHon hAwake
  exact readyPayload_persist hv (Nat.le_findGreatest hj (by
    change r.2.cutTime j ≤ u
    linarith)) (Nat.findGreatest_le _) hR

/-- **⟨b, FULL⟩ is in the domain of every sub-store of an honest read store** with `b`'s payload
ready: the store-level domain premise of `base_acCall` for a FULL candidate. Under the premises
of `viableHead_of_line`, for any AC state `A'` with `b`'s payload ready, `⟨b, FULL⟩` is in `A'`'s
domain over `st`'s erased frame. -/
theorem full_domain_of_line (hv : (epbsSystem ep V).Valid r) {g a : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g a u z) {b : Beacon (Fintype.card V)} {v : V} {k : Nat}
    (hk : k ≤ r.2.events.length) (hTL : HonestTargetsOnLineBefore r (resetHeight r g) b k)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    (hslot : ∀ Y ∈ (Reads.atCut r v k).node.fg.tree, Y.slot ≤ b.slot + 1)
    (L : Family.Local ep (Model.pubOf r.1))
    (st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V)))
    (hst : st.Reachable (epbsAC (Family.params L)).genesisPayload)
    (hT : st.tree ⊆ (Reads.atCut r v k).node.fg.tree)
    (hx : ∃ X ∈ st.tree, X.root = b.root ∧ st.Anc st.F X)
    (A' : State (Fintype.card V)) (hR : ReadyPayload b A'.holds A'.sampled id) :
    AC.domain (Family.params L) A' (eraseFrame st.toFrame) (eraseFrame st.toFrame).tree
      ⟨b.root, .full⟩ := by
  obtain ⟨hX, hFX, -, hXv⟩ := viableHead_of_line hv hD hk hTL hbk hh hslot L st hst hT hx
  have frame_anc : ∀ {Y : Beacon (Fintype.card V)}, st.Anc st.F Y →
      st.toFrame.Anc st.toFrame.F Y := by
    intro Y h
    induction h with
    | refl => exact .refl
    | @tail Y C hFY hYC ih =>
      exact ih.tail ⟨⟨hYC.1, hFY⟩, ⟨hYC.2.1, hFY.tail hYC⟩, hYC.2.2⟩
  have hXt : eraseBlock b ∈ (eraseFrame st.toFrame).tree := ⟨b, ⟨hX, hFX⟩, rfl⟩
  exact ⟨eraseBlock b, ⟨hXt, anc_erase (frame_anc hFX), eraseBlock b, hXt, hXv, .refl⟩, rfl,
    Or.inr ⟨fun _ => hR, Or.inl hXv⟩⟩

/-- **A stored block is of a slot at most the slot of every event from the cut's last one on**
(`blockSlots_atCut`): its AC block entry is of its slot, at most its stamp's, and the stamp is at
most that event's time. -/
theorem store_slot_le (hv : (epbsSystem ep V).Valid r) (y : V) {k m : Nat}
    (hm : m < r.2.events.length) (hkm : k ≤ m + 1) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r y k).node.fg.tree) :
    B.slot ≤ (Family.params (Reads.atCut r y k)).slot (evtTime r m) := by
  obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).1 B hB
  have hs := blockSlots_iff.mp (blockSlots_atCut r y k) _ hu
  have hu' := blocks_stamp_le hv y k _ hu m hkm hm
  change B.slot ≤ _ at hs
  refine hs.trans ?_
  by_cases h0 : 0 ≤ u
  · exact ProtocolBlocks.slot_mono _ h0 hu'
  · have h' : (Family.params (Reads.atCut r y k)).slot u = 0 := by
      change Nat.findGreatest
        (fun x => (Family.params (Reads.atCut r y k)).toParams.slotTime x ≤ u) u.toNat = 0
      rw [Int.toNat_eq_zero.mpr (le_of_lt (not_le.mp h0))]; rfl
    rw [h']
    exact Nat.zero_le _

/-- **A ready payload stays ready through every node step**: envelopes and observations only
grow in the AC calls (`AC.envelopes_step`, `AC.obs_step`) and are untouched elsewhere; the
`R` premise of `lockWin_step` for a FULL candidate. -/
theorem readyPayload_step (b : Beacon (Fintype.card V)) (ok : Wire.Object (Fintype.card V) → Prop)
    (G : Time → Prop) :
    Family.NodeStepOn (ep := ep) (p := Model.pubOf r.1) ok G
      (fun L => ReadyPayload b L.node.ac.holds L.node.ac.sampled id) := by
  have grow : ∀ {A A' : State (Fintype.card V)}, (∀ e ∈ A.envelopes, e ∈ A'.envelopes) →
      (∀ o ∈ A.observations, o ∈ A'.observations) →
      ReadyPayload b A.holds A.sampled id → ReadyPayload b A'.holds A'.sampled id :=
    fun he ho ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ => ⟨P, ⟨u, he _ hu⟩, hb, ⟨w, ho _ hw⟩⟩
  have call : ∀ (L : Family.Local ep (Model.pubOf r.1))
      (nd : Goldilocks.NodeState (epbsAC (Family.params L))) (τ : Time)
      (c : (epbsAC (Family.params L)).Call), c ≠ .restart → nd.ac = L.node.ac →
      ReadyPayload b L.node.ac.holds L.node.ac.sampled id →
      ReadyPayload b (Goldilocks.Node.acCall L.key nd τ c).1.ac.holds
        (Goldilocks.Node.acCall L.key nd τ c).1.ac.sampled id := by
    intro L nd τ c hc hnd h
    have hV := (AC.envelopes_step (sp := Family.params L) nd.ac (Goldilocks.Node.frame nd) τ
      L.key c hc).1
    have hO := AC.obs_step (sp := Family.params L) nd.ac (Goldilocks.Node.frame nd) τ L.key c hc
    exact grow (fun e he => hV e (hnd ▸ he)) (fun o ho => hO o (hnd ▸ ho)) h
  refine ⟨fun L U _ _ hq _ hn => hn ▸ hq, fun L U _ _ hq _ _ ⟨tal, dec, rcp, inp, blk, ha⟩ => ?_,
    fun L m _ _ hq _ _ => call L L.node L.time (.message m) nofun rfl hq,
    fun L B _ _ hq _ _ => ?_, fun L a _ _ hq _ => hq,
    fun L t _ _ hq _ => call L L.node t .tick nofun rfl hq⟩
  · rw [ha]; exact hq
  · dsimp only
    unfold Goldilocks.Node.onBlock
    split
    · exact hq
    split
    · exact hq
    · rename_i fg' _
      exact call L {L.node with fg := fg'} L.time (.block B) nofun rfl hq

/-- **Payload readiness persists under payload growth**: the monotonicity of the state fact `R`
that the optimistic window base takes for a FULL candidate. -/
theorem readyPayload_grows {sp : Goldilocks.AC.ACParams} (b : Beacon sp.n) {A B : State sp.n}
    (hg : AC.GrowsPayload A B) (h : ReadyPayload b A.holds A.sampled id) :
    ReadyPayload b B.holds B.sampled id := by
  obtain ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := h
  exact ⟨P, ⟨u, (AC.growsPayload_iff.mp hg).1 _ hu⟩, hb, ⟨w, (AC.growsPayload_iff.mp hg).2 _ hw⟩⟩

/-- **The optimistic window base for a FULL candidate** `⟨b, FULL⟩` in slot `b.slot + 1`, with
`R` the readiness of `b`'s payload and `T` the store of a cut `k` of `v` that satisfies the
premises of `full_domain_of_line`: `baseWin_step` with its candidate premises discharged. -/
theorem full_baseWin_step (hv : (epbsSystem ep V).Valid r) {g a : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g a u z) {b : Beacon (Fintype.card V)} {v : V} {k : Nat}
    (hk : k ≤ r.2.events.length) (hTL : HonestTargetsOnLineBefore r (resetHeight r g) b k)
    (hbk : b ∈ (Reads.atCut r v k).node.fg.tree)
    (hh : resetHeight r g + 1 ≤ ((Reads.atCut r v k).node.fg.σ b.root).h)
    (hslot : ∀ Y ∈ (Reads.atCut r v k).node.fg.tree, Y.slot ≤ b.slot + 1)
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    (hTH : (Reads.atCut r v k).node.fg.tree ⊆ HonestBlocks r)
    (seats Hn F : Finset (Fin (Fintype.card V)))
    (hHs : Hn ⊆ seats) (hFault : 4 * (seats \ Hn).card < seats.card)
    (hFault' : 4 * (seats ∩ F).card < 3 * seats.card)
    (hseats : ∀ L : Family.Local ep (Model.pubOf r.1), seats.card = (Family.params L).committeeSize)
    (ok : Wire.Object (Fintype.card V) → Prop) :
    Family.NodeStepOn ok (fun τ => ∀ L : Family.Local ep (Model.pubOf r.1),
      (Family.params L).slot τ = b.slot + 1 ∧
        τ < (Family.params L).ts (b.slot + 1) + 2 * (Family.params L).Δ)
      (fun L => LockComparable r ⟨b.root, .full⟩ (b.slot + 1) seats F L ∧
        BaseWin r ⟨b.root, .full⟩ (b.slot + 1) seats Hn F (Reads.atCut r v k).node.fg.tree
          (fun A => ReadyPayload b A.holds A.sampled id) L) := by
  have hxs : ∀ X ∈ (Reads.atCut r v k).node.fg.tree, X.root = b.root → X.slot < b.slot + 1 := by
    intro X hX hXr
    obtain rfl : X = b := hinj (hTH hX) (hTH hbk) hXr
    omega
  exact baseWin_step hinj ⟨b.root, .full⟩ (b.slot + 1) seats Hn F _ hTH (Or.inr hxs)
    (Nat.succ_pos _) _
    (fun _ _ _ hg h => readyPayload_grows b hg h) hHs hFault hFault' hseats
    (fun L st hst hT hx A' hR => full_domain_of_line hv hD hk hTL hbk hh hslot L st hst hT hx A' hR)
    ok

/-- **The FULL window read**: `window_read` for `⟨b, FULL⟩` in slot `b.slot + 1` with `R` the
readiness of `b`'s payload. The candidate and domain premises are discharged from the premises of
`full_domain_of_line` at the read's cut: honest targets on `b`'s line before it, `b` held above
the reset height, and no held block beyond slot `b.slot + 1`. -/
theorem full_window_read (hv : (epbsSystem ep V).Valid r) {g a : Time} {u' : Nat} {z : Time}
    (hD : DrainedAt ep r g a u' z)
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    (v : V) (b : Beacon (Fintype.card V)) (seats Hn F : Finset (Fin (Fintype.card V)))
    (hHs : Hn ⊆ seats) (hFault : 4 * (seats \ Hn).card < seats.card)
    (hFault' : 4 * (seats ∩ F).card < 3 * seats.card)
    (hseats : ∀ L : Family.Local ep (Model.pubOf r.1), seats.card = (Family.params L).committeeSize)
    (hHn : Hn.Nonempty) {u : Time}
    (hu₀ : (Family.params (localAt ep r v u)).ts (b.slot + 1) ≤ u)
    (hu₁ : u < (Family.params (localAt ep r v u)).ts (b.slot + 1) +
      2 * (Family.params (localAt ep r v u)).Δ)
    (hno : ∀ j,
      ((epbsSystem ep V).trace r).endCut ((Family.params (localAt ep r v u)).ts (b.slot + 1) - 1)
        ≤ j → j < ((epbsSystem ep V).trace r).endCut u → ∀ w, r.2.events[j]? ≠ some (.restart v w))
    (hHon : (localAt ep r v u).node.fg.tree ⊆ HonestBlocks r)
    (hO1 : LockComparable r ⟨b.root, .full⟩ (b.slot + 1) seats F (Reads.atCut r v
      (((epbsSystem ep V).trace r).endCut
        ((Family.params (localAt ep r v u)).ts (b.slot + 1) - 1))))
    (hTL : HonestTargetsOnLineBefore r (resetHeight r g) b (((epbsSystem ep V).trace r).endCut u))
    (hbk : b ∈ (localAt ep r v u).node.fg.tree)
    (hFb : (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F b)
    (hh : resetHeight r g + 1 ≤ ((localAt ep r v u).node.fg.σ b.root).h)
    (hslot : ∀ Y ∈ (localAt ep r v u).node.fg.tree, Y.slot ≤ b.slot + 1)
    (hJ : (localAt ep r v u).node.ac.restartTime ≤
      (((Family.params (localAt ep r v u)).ts ((b.slot + 1 : Nat) - 1 : Int) : Time) :
        WithBot Time))
    (hP : PoolAboveRun r ⟨b.root, .full⟩ (b.slot + 1) seats Hn F
      (localAt ep r v u).node.ac.heads)
    (hB : AC.FullBatch (eraseFrame (Goldilocks.Node.frame (localAt ep r v u).node)) (b.slot + 1)
      Hn (localAt ep r v u).node.ac)
    (hRu : ReadyPayload b (localAt ep r v u).node.ac.holds (localAt ep r v u).node.ac.sampled
      id) :
    AC.LocksLine (eraseFrame (Goldilocks.Node.frame (localAt ep r v u).node)) ⟨b.root, .full⟩
        (b.slot + 1) (localAt ep r v u).node.ac ∧
      LocalExtends (localAt ep r v u) ⟨b.root, .full⟩
        (localAt ep r v u).node.ac.latestConfirmed ∧
      ∃ l ∈ (localAt ep r v u).node.ac.locks, l.fast = true ∧ l.slot = b.slot + 1 ∧
        b.slot + 1 ≤ l.expiry ∧ LocalExtends (localAt ep r v u) ⟨b.root, .full⟩ l.target := by
  have hxs : ∀ X ∈ (localAt ep r v u).node.fg.tree, X.root = b.root → X.slot < b.slot + 1 := by
    intro X hX hXr
    obtain rfl : X = b := hinj (hHon hX) (hHon hbk) hXr
    omega
  exact window_read hv hinj v ⟨b.root, .full⟩ seats Hn F _
    (fun _ _ _ hg h => readyPayload_grows b hg h) hHs hFault hFault' hseats (Nat.succ_pos _) hHn
    hu₀ hu₁ hno hHon (Or.inr hxs) hO1
    (fun L st hst hT hx A' hR => full_domain_of_line hv hD (Nat.findGreatest_le _) hTL hbk hh
      hslot L st hst hT hx A' hR)
    ⟨b, hbk, rfl, hFb⟩ hJ hP hB hRu

/-- **The FULL read from the next slot's batch**: `window_read_of_batch` for `⟨b, FULL⟩` in slot
`b.slot + 1` with `R` the readiness of `b`'s payload, over a window `[t₀, t₁)` from which the
payload is ready (`payload_ready_at_read`). The candidate and domain parts of the read premise
come from root injectivity and `full_domain_of_line`; what remains at each time of the window is
an honest store holding `b` above its finalized block, the premises of `viableHead_of_line`
there, and the `P`-votes' targets above the finalized block. -/
theorem full_read_of_batch (hv : (epbsSystem ep V).Valid r) {g a : Time} {u' : Nat} {z : Time}
    (hD : DrainedAt ep r g a u' z)
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r))
    (v : V) (b : Beacon (Fintype.card V)) (Hn : Finset (Fin (Fintype.card V)))
    (hHs : Hn ⊆ r.2.sel (.c1 (b.slot + 1)))
    (hFault : 4 * (r.2.sel (.c1 (b.slot + 1)) \ Hn).card < (r.2.sel (.c1 (b.slot + 1))).card)
    (hseats : ∀ L : Family.Local ep (Model.pubOf r.1),
      (r.2.sel (.c1 (b.slot + 1))).card = (Family.params L).committeeSize)
    (hHn : ∀ k ∈ Hn,
      r.2.point.HonestAt (r.2.key k) (4 * r.1.ΔAC * (b.slot + 1) + 2 * r.1.ΔAC))
    (hHne : Hn.Nonempty) {full : Option (Beacon (Fintype.card V))}
    (hPH : PromptHeads ep r (b.slot + 1) ⟨b.root, .full⟩ full)
    (hAJ : Batch.AwakeJoined ep r v (4 * r.1.ΔAC * (b.slot + 1))
      (4 * r.1.ΔAC * (b.slot + 1) + 2 * r.1.ΔAC))
    {P : HeadVote (Fintype.card V) → Prop} {t₀ t₁ : Time}
    (ht₀ : 4 * r.1.ΔAC * (b.slot + 1) ≤ t₀) (ht₁ : t₀ < t₁)
    (ht₁' : t₁ ≤ 4 * r.1.ΔAC * (b.slot + 1) + 2 * r.1.ΔAC)
    (harr : ∀ k ∈ Hn, ∃ a : HeadVote (Fintype.card V), a.signer = k ∧ P a ∧ ∃ z,
      t₀ ≤ z ∧ z < t₁ ∧ a ∈ ((localAt ep r v z).node.ac.headView
        (Goldilocks.Node.frame (localAt ep r v z).node) (b.slot + 1) ⊤).support)
    (hfast : ∀ l ∈ (Reads.atCut r v (((epbsSystem ep V).trace r).endCut
        (4 * r.1.ΔAC * (b.slot + 1) - 1))).node.ac.locks, l.fast = true →
      b.slot + 1 - (Family.params (Reads.atCut r v (((epbsSystem ep V).trace r).endCut
        (4 * r.1.ΔAC * (b.slot + 1) - 1)))).k ≤ l.slot →
        NodesComparable r ⟨b.root, .full⟩ l.target)
    (hslow : ∀ l ∈ (Reads.atCut r v (((epbsSystem ep V).trace r).endCut
        (4 * r.1.ΔAC * (b.slot + 1) - 1))).node.ac.locks, l.fast = false →
      b.slot + 1 ≤ l.expiry → NodesComparable r ⟨b.root, .full⟩ l.target)
    (hready : ∀ u, t₀ ≤ u → u < t₁ →
      ReadyPayload b (localAt ep r v u).node.ac.holds (localAt ep r v u).node.ac.sampled id)
    (hread : ∀ u, t₀ ≤ u → u < t₁ →
      (localAt ep r v u).node.fg.tree ⊆ HonestBlocks r ∧
      b ∈ (localAt ep r v u).node.fg.tree ∧
      (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F b ∧
      HonestTargetsOnLineBefore r (resetHeight r g) b (((epbsSystem ep V).trace r).endCut u) ∧
      resetHeight r g + 1 ≤ ((localAt ep r v u).node.fg.σ b.root).h ∧
      (∀ Y ∈ (localAt ep r v u).node.fg.tree, Y.slot ≤ b.slot + 1) ∧
      (∀ a, P a → ∀ B ∈ (localAt ep r v u).node.fg.tree, B.root = a.target.root →
        (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F B)) :
    ∃ u, t₀ ≤ u ∧ u < t₁ ∧
      AC.LocksLine (eraseFrame (Goldilocks.Node.frame (localAt ep r v u).node)) ⟨b.root, .full⟩
        (b.slot + 1) (localAt ep r v u).node.ac ∧
      LocalExtends (localAt ep r v u) ⟨b.root, .full⟩
        (localAt ep r v u).node.ac.latestConfirmed ∧
      ∃ l ∈ (localAt ep r v u).node.ac.locks, l.fast = true ∧ l.slot = b.slot + 1 ∧
        b.slot + 1 ≤ l.expiry ∧ LocalExtends (localAt ep r v u) ⟨b.root, .full⟩ l.target := by
  refine window_read_of_batch hv hinj v ⟨b.root, .full⟩ (Nat.succ_pos _) Hn
    (fun A => ReadyPayload b A.holds A.sampled id)
    (fun _ _ _ hg h => readyPayload_grows b hg h) hHs hFault hseats hHn hHne hPH hAJ ht₀ ht₁ ht₁'
    harr hfast hslow fun u h₀ h₁ => ?_
  obtain ⟨hHon, hbk, hFb, hTL, hh, hslot, hFB⟩ := hread u h₀ h₁
  refine ⟨hHon, Or.inr fun X hX hXr => ?_, ⟨b, hbk, rfl, hFb⟩, hready u h₀ h₁, hFB,
    fun L st hst hT hx A' hR => full_domain_of_line hv hD (Nat.findGreatest_le _) hTL hbk hh
      hslot L st hst hT hx A' hR⟩
  obtain rfl : X = b := hinj (hHon hX) (hHon hbk) hXr
  omega

end Consensus.EpbsGoldilocks

end
