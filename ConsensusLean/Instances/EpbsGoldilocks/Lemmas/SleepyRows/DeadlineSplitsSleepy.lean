module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.SplitReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PayloadReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.FullParentReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.RefinedSubset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlotRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The deadline replay's split comparisons on the Sleepy path (R5, R7)

The fifth and seventh conjuncts of `DeadlineReplayCompare` for a Sleepy run served through its
horizon: a fresh slot-`k` FULL split with a direct PTC majority in the cast domain is in the
proposer's domain, and an EMPTY split in the cast domain is in the proposer's domain. This is the
healthy `deadline_split_callbacks` (Transfer/FullParentReady.lean) with the AC service from time
`0` (`ACServiceBefore`) in place of the network service from the GST: the only network step is
the relay of the caster's fresh envelope to the proposer (`proposalRead_ready_sharp`), redone here
from `ACServiceBefore.message` (`envelope_held_before_at_call`). The proposer's restarts are
before its awake window (`ready_restart_le`), which covers `[ts k, ts(k+1)]` (catch-up `19Δ`).
The frame facts come from the sibling deadline families. -/

public section

namespace Consensus.EpbsGoldilocks

open Family Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

private theorem receive_envelope_holds' {sp : Goldilocks.AC.ACParams} (A : State sp.n) (t : Time)
    (P : Envelope sp.n) (hg : P.root ≠ sp.genesisRoot) :
    (AC.receive sp A t (.envelope P)).holds P := by
  classical
  simp only [AC.receive]
  split
  · rename_i h; exact h.resolve_right hg
  · exact ⟨t, List.mem_cons_self⟩

/-- **An envelope sent or admitted by an honest node is held, stamped before the deadline, at a
later honest AC call** (`ACServiceBefore`'s message row; the sharp form of
`envelope_held_of_service`). -/
private theorem envelope_held_before_at_call (hv : (epbsSystem ep V).Valid r) {b : Time}
    (hsvc : ACServiceBefore r b) {x : V} {i : Nat} {P : Envelope (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.envelope P))
    (hi0 : 0 ≤ evtTime r i) {y : V} {j : Nat} (hy : r.2.point.HonestAt y (evtTime r j))
    (hc : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r y j)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
        (eventLog r y j)[q]? = some e ∧ e.cut = .ac ℓ)
    (hdb : deadline r y j (evtTime r i) r.1.ΔAC ≤ b) {T : Time}
    (hd : deadline r y j (evtTime r i) r.1.ΔAC ≤ T) (hf : T ≤ evtTime r j) :
    ∃ u < T, (P, u) ∈ (Reads.atCut r y j).node.ac.envelopes := by
  obtain ⟨q, e, ℓ, he, hℓ⟩ := hc
  have hjl : j < r.2.events.length := by
    by_contra! hi
    simp [eventLog, List.getElem?_eq_none hi] at he
  obtain ⟨use, -, k, p, e', hearl, he', hcase, hlt, -⟩ :=
    hsvc.message x i (.envelope P) hx hs hi0 y j q e ℓ hy he hℓ hdb (hd.trans hf)
  have hkj : k ≤ j := by rcases hearl with h | ⟨h, -⟩ <;> omega
  have hkT : evtTime r k < T := lt_of_lt_of_le hlt ((deadline_mono hv hkj _ _).trans hd)
  have hkj' : k < j := by
    rcases Nat.lt_or_eq_of_le hkj with h | rfl
    · exact h
    · exact absurd (lt_of_lt_of_le hkT hf) (lt_irrefl _)
  have hkl : k < r.2.events.length := by omega
  have hmem := List.mem_of_getElem? he'
  have hpost : e'.acPost.holds P := by
    rcases hcase with ⟨-, ℓ', hℓ', hcall⟩ | hhold | ⟨hm, -⟩
    · obtain ⟨self, hstep⟩ := eventLog_ac_step r hv hmem hℓ'
      rw [hcall] at hstep
      have h1 := congrArg Prod.fst hstep
      change (AC.tryHead _ (AC.optimistic _ (AC.receive _ (eraseState e'.acPre) _ (.envelope P))
        (eraseFrame ℓ'.frame) _) (eraseFrame ℓ'.frame) _ self).1 = e'.acPost at h1
      obtain ⟨u, hu⟩ := receive_envelope_holds' (eraseState e'.acPre) (evtTime r k) P
        (envelope_root_ne_of_sendOrAdmit hv hs)
      refine ⟨u, ?_⟩
      rw [← h1, tryHead_envelopes, optimistic_envelopes]
      exact hu
    · exact hhold
    · exact hm.elim
  obtain ⟨u, hu⟩ := hpost
  have hu1 := entry_envelopes_cut hv y hmem _ hu
  have hm := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨i₀, hi₀, hcut, -⟩ := envelope_receipt_cut r.2 hv y (Nat.succ_le_of_lt hkl) hu1
  have hu' : u ≤ evtTime r k := by
    have hcut' : r.2.cutTime i₀ = u := hcut
    rw [← hcut']
    have h2 := hm.cutTime_mono i₀ (k + 1) hi₀ (Nat.succ_le_of_lt hkl)
    have h3 : r.2.cutTime (k + 1) = evtTime r k := by
      simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hkl]
    exact h2.trans h3.le
  exact ⟨u, lt_of_le_of_lt hu' hkT,
    envelopes_persist hv y (Nat.succ_le_of_lt hkj') hjl.le _ hu1⟩

/-- **`proposalRead_ready_sharp` under the AC service through the horizon.** A payload sample by
`T₀` with `T₀ + Δ` at most the slot start is ready at the proposal's read: the relayed envelope's
first receipt at the proposer is before `T₀ + Δ` (`envelope_held_before_at_call`), and the
sampling clause of `ServiceR` does the rest, as in the healthy lemma. -/
theorem proposalRead_ready_sharp_of_service (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail)
    (hsvc : ACServiceBefore r r.2.horizon) {i k : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hCs : C.slot = k + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcP : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r (r.2.key C.proposer) i)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r (r.2.key C.proposer) i)))),
        (eventLog r (r.2.key C.proposer) i)[q]? = some e ∧ e.cut = .ac ℓ)
    {T₀ w : Time} (hw : 0 ≤ w) (hwT : w ≤ T₀)
    (hT : T₀ + r.1.ΔAC ≤ 4 * r.1.ΔAC * (k + 1 : Nat))
    (hrs : ∀ k' ≤ i, RestartAt r (r.2.key C.proposer) k' → evtTime r k' ≤ T₀)
    (hAwake : r.2.point.AwakeOnClosed (r.2.key C.proposer) w (T₀ + r.1.ΔAC))
    {b : Beacon (Fintype.card V)} (hb : PayloadSample r avail b T₀) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))
    ReadyPayload b L.node.ac.holds L.node.ac.sampled id := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨P, x, j, u, hP, hs, hx, hjT, hav, hu⟩ := payloadSample_iff.mp hb
  have hpos : 0 < C.slot := by omega
  have hcast' : (4 * r.1.ΔAC * (k + 1 : Nat) : Time) = 4 * r.1.ΔAC * C.slot := by rw [hCs]
  have hti : evtTime r i = 4 * r.1.ΔAC * (k + 1 : Nat) := by rw [hcast']; exact evtTime_of hC.1
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hC.1).1
  have hiH : evtTime r i ≤ r.2.horizon := by
    rw [evtTime_of hC.1]
    exact (hv.in_horizon _ (List.mem_of_getElem? hC.1)).2
  have hd : deadline r (r.2.key C.proposer) i (evtTime r j) r.1.ΔAC ≤ T₀ + r.1.ΔAC := by
    have h1 := deadline_le (r := r) (y := r.2.key C.proposer) (k := i)
      (τ := evtTime r j) (δ := r.1.ΔAC) hrs
    have h2 : max (evtTime r j) T₀ ≤ T₀ := max_le hjT le_rfl
    linarith
  obtain ⟨u', hu'T, hu'⟩ := envelope_held_before_at_call hv hsvc hx hs
    (evtTime_nonneg hv j) hy hcP (by linarith) hd (by rw [hti]; exact hT)
  have hfin := envelope_mono r.2 hv (r.2.key C.proposer) hil.le le_rfl hu'
  have hTH : T₀ ≤ r.2.horizon := by rw [hti] at hiH; linarith
  have havT : avail (payloadId b) T₀ := hS.1 _ u T₀ hav hu hTH
  have hmax : max T₀ w = T₀ := max_eq_left hwT
  let Lf := (Reads.atCut r (r.2.key C.proposer) r.2.events.length).node.ac.envelopes
  let Fs := Lf.toFinset.filter (fun q : Envelope (Fintype.card V) × Time => q.1 = P)
  obtain ⟨q, hq, hmin⟩ := Fs.exists_min_image Prod.snd
    ⟨(P, u'), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hfin, rfl⟩⟩
  obtain ⟨hqL, hqP⟩ := Finset.mem_filter.mp hq
  obtain ⟨P', e₀⟩ := q
  simp only at hqP
  subst hqP
  have hheld : (P', e₀) ∈ Lf := List.mem_toFinset.mp hqL
  have hfirst : ∀ τ, (P', τ) ∈ Lf → e₀ ≤ τ := fun τ hτ =>
    hmin (P', τ) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hτ, rfl⟩)
  have he₀ : e₀ < T₀ + r.1.ΔAC := lt_of_le_of_lt (hfirst u' hfin) hu'T
  have hdd : (if e₀ < max T₀ w + r.1.ΔAC then max T₀ w + r.1.ΔAC else e₀ + r.1.ΔAC) =
      T₀ + r.1.ΔAC := by rw [hmax, ite_eq_left he₀]
  have hdH : T₀ + r.1.ΔAC ≤ r.2.horizon := by rw [hti] at hiH; linarith
  obtain ⟨c, hc, -, hct, hcP, rc, -, hsam⟩ := hS.2 b P' e₀ T₀ (r.2.key C.proposer) w hP havT
    hw hheld hfirst (hdd ▸ hdH)
    (hdd ▸ fun hf => hy (r.2.point.faultyAt_mono (by linarith) hf)) (hdd ▸ hAwake)
  rw [hdd] at hct
  have hR : ReadyPayload b (Reads.atCut r (r.2.key C.proposer) c).node.ac.holds
      (Reads.atCut r (r.2.key C.proposer) c).node.ac.sampled id := by
    refine ⟨P', ⟨e₀, hcP⟩, hP, rc, ?_⟩
    obtain ⟨-, h1, h2, h3⟩ := hP
    have hid : (⟨P'.slot, P'.root, P'.payload⟩ : PayloadId) = payloadId b := by
      simp only [payloadId, h1, h2, ← h3, id]
    rw [hid]
    exact hsam
  have hci : c ≤ i := by
    by_contra hn
    have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (i + 1) c (by omega) hc
    change r.2.cutTime (i + 1) ≤ r.2.cutTime c at hmono
    have : r.2.cutTime (i + 1) = evtTime r i := by
      simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hil]
    linarith
  have h := proposalRead_readyPayload hC hpos (readyPayload_persist hv hci hil.le hR)
  change ReadyPayload b
    (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac.holds
    (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac.sampled id
  rw [hcast']
  exact h

/-- **`freshFull_proposalReady` under the AC service through the horizon.** -/
theorem freshFull_proposalReady_of_service (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hS : SampleService r avail) (hSS : SampleSound r avail)
    (hsvc : ACServiceBefore r r.2.horizon) {i k : Nat} {Cp : Beacon (Fintype.card V)}
    (hC : Proposed ep r i Cp) (hCs : Cp.slot = k + 1)
    (hy : r.2.point.HonestAt (r.2.key Cp.proposer) (evtTime r i))
    (hcP : ∃ (q : Nat) (e : LogEntry (Family.params (Reads.atCut r (r.2.key Cp.proposer) i)))
        (ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r (r.2.key Cp.proposer) i)))),
        (eventLog r (r.2.key Cp.proposer) i)[q]? = some e ∧ e.cut = .ac ℓ)
    (hrs : ∀ l ≤ i, RestartAt r (r.2.key Cp.proposer) l →
      evtTime r l ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC)
    (hAwake : r.2.point.AwakeOnClosed (r.2.key Cp.proposer) (4 * r.1.ΔAC * k)
      (4 * r.1.ΔAC * (k + 1 : Nat)))
    {y : V} {j : Nat} (hjl : j < r.2.events.length) (hyj : r.2.point.HonestAt y (evtTime r j))
    {q : Tally (Family.params (Reads.atCut r y j)).n}
    {A : State (Family.params (Reads.atCut r y j)).n}
    (hAE : A.envelopes ⊆ (Reads.atCut r y (j + 1)).node.ac.envelopes)
    (hAO : A.observations ⊆ (Reads.atCut r y (j + 1)).node.ac.observations)
    (hqs : (Family.params (Reads.atCut r y j)).slot q.time = k + 1)
    (hA : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    {aq dq} (hq : q.walkDomain = some (aq, dq)) {Q B C : Beacon (Fintype.card V)}
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hB : B ∈ q.frame.tree) (hBc : B.slot = k) (hCt : C ∈ q.frame.tree)
    (hBC : ChildBinds B C .empty) (hd : dq ⟨B.root, .full⟩)
    (hQv : Q ∈ q.frame.viableHeads) (hFB : q.frame.Anc q.frame.F B) :
    let P := eraseState (proposalRead ep r i (r.2.key Cp.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
    ReadyPayload B P.holds P.sampled id := by
  have hCk : C.slot = k + 1 := le_antisymm (hSlots C hCt) (by have := hBC.2.1; omega)
  have hCQ : C = Q := hUnique C hCt hCk
  rcases freshFullReady_of_walkInput hA hq hd with hfr | ⟨-, hnE⟩
  swap
  · exact (hnE (empty_domain_of_viable_child hB hCt hBC (hCk.trans hqs.symm) (hCQ ▸ hQv)
      hFB)).elim
  have hfr := hfr B hB (by rw [hqs, hBc]) rfl
  rw [hqs] at hfr
  rcases hfr with hfb | ⟨-, E, hE, hEb, hEt, o, ho, hoid, hot⟩
  · exact absurd hfb (not_fullBound_of_empty_child hBc hCt hBC hSlots hUnique)
  have hfz := Family.freeze_succ (Reads.atCut r y j) k
  rw [hfz] at hEt hot
  have hsam := payloadSample_of_receipts hv hSS hjl hyj ⟨E, hAE hE, hEb, hEt⟩
    ⟨o, hAO ho, hoid, hot⟩
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hk0 : (0 : Time) ≤ 4 * r.1.ΔAC * k :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
  have hT : 4 * r.1.ΔAC * k + 3 * r.1.ΔAC + r.1.ΔAC = 4 * r.1.ΔAC * (k + 1 : Nat) := by
    push_cast; ring
  exact proposalRead_ready_sharp_of_service hv hS hsvc hC hCs hy hcP hk0 (by linarith) hT.le hrs
    (by rw [hT]; exact hAwake) hsam

open Classical in
private theorem deadline_split_floor' {n k : Nat} {p q : Tally n}
    (hp : Goldilocks.FrameOK p.frame) (hq : Goldilocks.FrameOK q.frame)
    (hSlots : ∀ X ∈ p.frame.tree, X.slot ≤ k)
    (hSub : ∀ X ∈ p.frame.tree, X.slot ≤ k →
      (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F X) → X ∈ q.frame.tree)
    {a : Node} (ha : ∃ X ∈ p.frame.tree, X.root = a.root)
    {B : Beacon n} (hB : B ∈ q.frame.tree) {st : Status}
    (hPath : Extends p.frame a ⟨B.root, st⟩) :
    q.frame.Anc (if q.frame.F ∈ p.frame.tree then q.frame.F else p.frame.F) B := by
  classical
  split
  · exact hq.rooted.2 B hB
  · rename_i hNot
    obtain ⟨X, hX, hXr⟩ := root_of_extends ha hPath
    have hAll Y (hY : Y ∈ p.frame.tree) (hYs : Y.slot ≤ k) : Y ∈ q.frame.tree :=
      hSub Y hY hYs fun h => (hNot h).elim
    obtain rfl := hq.coherent.1 (hAll X hX (hSlots X hX)) hB hXr
    exact anc_transport_of_sub hp.coherent hAll (hp.rooted.2 X hX) (hSlots X hX)

open Classical in
/-- **R5 and R7 of the Sleepy deadline replay.** For every ready, held proposal `B` of a Sleepy
run served through its horizon with anchored frames, and every honest deadline cast of its slot:
a fresh slot-`k` FULL split of the cast domain with a direct PTC majority, and an EMPTY split of
the cast domain, are in the proposer's walk domain (the fifth and seventh conjuncts of
`DeadlineReplayCompare`). From the proposal-in-frame, old-tree, viability and score-agreement
families. -/
theorem deadlineSplits_sleepy (mem : SleepyDeadlineFamily ep V DeadlineCastMem)
    (oldTree : SleepyDeadlineFamily ep V DeadlineOldTree)
    (viable : SleepyDeadlineFamily ep V DeadlineViable)
    (score : SleepyDeadlineFamily ep V DeadlineScoreAgree) :
    ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
      AnchoredFrames r → ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
      ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
      r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
      ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
      q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
        a.target = ⟨B.root, .pending⟩) →
      let sp := Family.params (Reads.atCut r y j)
      ∀ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 →
        p ∈ Reads.talliesAt r (r.2.key B.proposer) i → p.kind = .proposer →
        ∀ A ap aq dp dq, WalkInput sp q false A →
          CastState r y j q h A →
          (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc → CastLocks r y j h A →
          (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
            (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
          p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame ap ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
            dq ⟨C.root, .full⟩ → C.slot = k →
            directMajority C (AC.splitCount sp A q.frame (k + 1) false C) →
              dp ⟨C.root, .full⟩) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .full →
            Extends p.frame ap ⟨C.root, .full⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨B.root, .pending⟩ →
            dq ⟨C.root, .empty⟩ → dp ⟨C.root, .empty⟩) := by
  intro r hrun hsvc hfr i Q hQP hready hhold y j q h hq hh hs ht hy hcasts sp k p hk hp hpk
    A ap aq dp dq hA hCS _ _ hKeep hPd hQd
  have hv := hrun.1.1
  obtain ⟨avail, hAdm⟩ := hrun.2.1
  have hΔ := r.1.ΔAC_pos
  have hQ : HonestProposal r i Q := by
    refine ⟨hQP, ?_⟩
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * Q.slot + r.1.ΔAC)
    rw [← Proposed.evtTime_eq hQP]
    exact hhold
  -- the sibling families at this cast
  have hMem : Q ∈ q.frame.tree :=
    deadlineCastMem_iff.mp (sleepyDeadlineFamily_iff.mp mem r hrun hsvc hfr hQP hready hhold)
      y j q h hq hh hs ht hy hcasts
  obtain ⟨hSub, hExtra, hRoot⟩ :=
    deadlineOldTree_iff.mp (sleepyDeadlineFamily_iff.mp oldTree r hrun hsvc hfr hQP hready hhold)
      y j q h hq hh hs ht hy hcasts k p hk hp hpk
  obtain ⟨hViable, -, -, hQV⟩ :=
    deadlineViable_iff.mp (sleepyDeadlineFamily_iff.mp viable r hrun hsvc hfr hQP hready hhold)
      y j q h hq hh hs ht hy hcasts k p hk hp hpk
  obtain ⟨-, hScore⟩ :=
    deadlineScoreAgree_iff.mp (sleepyDeadlineFamily_iff.mp score r hrun hsvc hfr hQP hready hhold)
      y j q h hq hh hs ht hy hcasts k p hk hp hpk
  -- frames, slots and the proposer's anchor
  have hFP := deadline_proposer_frame_ok hk hQ hp hpk
  have hFQ := deadline_cast_frame_ok hv hq hh
  have hShare := deadline_shared_above hFP hFQ hSub hRoot hScore
  obtain ⟨-, -, hslot, -, -, -, -, -, -, -, -, -, -, hAE, hAO, -⟩ := castState_iff.mp hCS
  have hTime : sp.slot q.time = k + 1 := hslot.symm.trans (hs.trans hk)
  have hTick : r.2.events[i]? = some (Model.Event.tick (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))) := by simpa only [hk] using hQP.1
  obtain ⟨hSlot, -⟩ := Family.lockSlot_proposalRead r hv rfl hTick
  obtain ⟨hw, hpFrame, hpTime, _, _, _⟩ := proposed_read_walk r hk hQP hp hpk
  have hSlotsP X (hX : X ∈ p.frame.tree) : X.slot ≤ k := by
    rw [hpFrame] at hX
    obtain ⟨Y, hY, rfl⟩ := hX
    exact (AC.lockSlot_iff.mp hSlot).1 Y hY.1
  have hP : WalkInput sp p true
      (eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac) :=
    proposed_read_walkInput r hk hQP hp hpk
  obtain ⟨T, hT, _, hTr, -⟩ := proposer_walk_tip_status sp
    (eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac)
    p.frame p.time
    hFP.coherent.1 hFP.rooted.1 (by rw [hpFrame, hpTime]; exact hw) hPd
  have hDom : (AC.walk sp
      (eraseState (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.ac)
      p.frame p.time true).1.tallies.head?.bind Tally.walkDomain =
      some (ap, dp) := by rw [show _ = _ from hP]; exact hPd
  have hAp := root_of_extends_left ⟨T, hT, hTr.symm⟩ (recorded_anchor_extends hFP.rooted.1 hDom)
  have hRawS : ∀ X ∈ castWalkSet (sp := sp) A q, X.slot ≤ k →
      q.frame.Anc (if q.frame.F ∈ p.frame.tree then q.frame.F else p.frame.F) X →
      X ∈ p.frame.tree := by
    intro X hX hXs hGX
    by_contra hXp
    obtain ⟨hStamp, hNo⟩ := hExtra X hX.1 hXs hXp fun hF => by simpa [hF] using hGX
    rcases hX.2 with hEarly | ⟨C, hC, hCs, hXC⟩
    · rw [hTime] at hEarly
      exact (not_lt_of_ge (hStamp A hA hKeep)) hEarly
    · exact hNo C hC (hCs.trans hTime) hXC
  have hSlots X (hX : X ∈ q.frame.tree) : X.slot ≤ k + 1 :=
    (cast_frame_slot_le hv hq hh X hX).trans_eq (hs.trans hk)
  have hUnique D (hD : D ∈ q.frame.tree) (hDs : D.slot = k + 1) : D = Q := by
    have hEq := slot_succ_tree_unique r hv hk hQP hq hh (ht.symm ▸ hQ.2) D hD hDs
    have hR : (eraseBlock D).root = Q.root := congrArg Goldilocks.Block.root hEq
    exact hFQ.coherent.1 hD hMem hR
  have hNe : (q.frame.viableTree (castWalkSet A q)).Nonempty :=
    ⟨Q, Goldilocks.Frame.mem_viableTree_iff.mpr
      ⟨⟨hMem, Or.inr ⟨Q, hMem, (hTime.trans hk.symm).symm, .refl⟩⟩, hFQ.rooted.2 Q hMem,
        Q, ⟨hMem, Or.inr ⟨Q, hMem, (hTime.trans hk.symm).symm, .refl⟩⟩, hQV, .refl⟩⟩
  have anc C (hC : C ∈ q.frame.tree)
      (hCQ : Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩) : q.frame.Anc C Q := by
    obtain ⟨D, hD, hr, hCD⟩ := anc_of_extends hFQ.coherent.1 hC hCQ
    obtain rfl : D = Q := hFQ.coherent.1 hD hMem hr
    exact hCD
  have hViableBack : ViableBack p q k
      (if q.frame.F ∈ p.frame.tree then q.frame.F else p.frame.F) :=
    fun X hX hXs _ => hViable X hX hXs
  have lineV C D (hC : C ∈ q.frame.tree) (hD : D ∈ q.frame.tree) {st : Status}
      (hCD : ChildBinds C D st)
      (hDQ : Extends q.frame ⟨D.root, .pending⟩ ⟨Q.root, .pending⟩) :
      C ∈ q.frame.viableTree (castWalkSet A q) :=
    castViable_of_anc_current hC hMem (hTime.trans hk.symm).symm (hFQ.rooted.2 C hC)
      ((Relation.ReflTransGen.single ⟨hC, hD, hCD.1⟩).trans (anc D hD hDQ)) hQV
      ⟨hMem, Or.inr ⟨Q, hMem, (hTime.trans hk.symm).symm, .refl⟩⟩ .refl
  refine ⟨fun C D hC hD hCD hPath hDQ hd hCs _ => ?_, fun C D hC hD hCD hPath hDQ hd => ?_⟩
  · refine split_rival_of_subset hP hA hPd hQd hFQ.coherent hFP.rooted.2 hShare hViableBack hRawS
      hNe hSlots hUnique hC hD (deadline_split_floor' hFP hFQ hSlotsP hSub hAp hC hPath) hCD
      (anc D hD hDQ) (by decide) (by decide) hd (lineV C D hC hD hCD hDQ) fun _ _ _ => ?_
    -- the fresh FULL rival is ready at the proposal's read
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh
    have hjl := (List.getElem?_eq_some_iff.mp hev).1
    have htime : evtTime r j = q.time := by simp only [evtTime, Model.Run.cutTime, hev, het]
    have hit : evtTime r i = slotStart r Q.slot := Family.evtTime_of hQP.1
    have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := hready.2.2.1
    obtain ⟨idx, e, he, hpe⟩ := (mem_talliesAt_iff hv).mp hp
    obtain ⟨ℓ, hℓ⟩ := tallyDelta_ac he hpe
    have hrs : ∀ l ≤ i, RestartAt r (r.2.key Q.proposer) l →
        evtTime r l ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC := by
      intro l hl hR
      have hil := (List.getElem?_eq_some_iff.mp hQP.1).1
      have hli : evtTime r l ≤ evtTime r i := Family.evtTime_le_evtTime hv hl hil
      have := ready_restart_le hv hready hR hli
      rw [hit, hk] at this
      have hk0 : (0 : Time) ≤ 4 * r.1.ΔAC * k :=
        Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
      refine this.trans (max_le (by linarith) ?_)
      change 4 * r.1.ΔAC * ((k + 1 : Nat) : Int) - 19 * r.1.ΔAC ≤ _
      push_cast; linarith
    have hAwake : r.2.point.AwakeOnClosed (r.2.key Q.proposer) (4 * r.1.ΔAC * k)
        (4 * r.1.ΔAC * (k + 1 : Nat)) := by
      intro u hlo hhi
      have hc : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
      have hiq : evtTime r i = 4 * r.1.ΔAC * (k + 1 : Nat) := by rw [hit, hk]; rfl
      refine hready.2.2.2 u ?_ (hiq ▸ hhi)
      rw [hc, hiq]
      push_cast at hlo ⊢
      exact max_le (by
        have hk0 : (0 : Time) ≤ 4 * r.1.ΔAC * k :=
          Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
        linarith) (by linarith)
    exact freshFull_proposalReady_of_service hv hAdm.1 hAdm.2 hsvc hQP hk hyi
      ⟨idx, e, ℓ, he, hℓ⟩ hrs hAwake hjl (htime.symm ▸ hy) hAE hAO (hTime) hA hQd hSlots hUnique
      hC hCs hD hCD hd hQV (hFQ.rooted.2 C hC)
  · exact split_rival_of_subset hP hA hPd hQd hFQ.coherent hFP.rooted.2 hShare hViableBack hRawS
      hNe hSlots hUnique hC hD (deadline_split_floor' hFP hFQ hSlotsP hSub hAp hC hPath) hCD
      (anc D hD hDQ) (by decide) (by decide) hd (lineV C D hC hD hCD hDQ)
      (fun _ _ h => by cases h)

end Consensus.EpbsGoldilocks

end
