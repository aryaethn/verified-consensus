module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderObligations
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderRegular
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Prefix
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderTiming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Timing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AvailablePrefix
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.CoverLabel
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The outage reader: later confirmations

Every confirmation a post-recovery reader `y` makes at or after its regular gate `j` (the tick
at `4Δs + 6Δ`, with `s` a restored slot) is comparable with the source read `a`. Each supporting
HEAD is a restored cast by a signer retained ready at the confirmation's own event time `d`
(never the read time), and is dispatched by slot: a cast of the first restored slot `j₁` uses
`OutageFirstRestoredCast` (its arming lookback from `first_restored_cast_arming_lookback`, since
`d` is at most the first restored gate, and the holder and live-fast lines up to the gate cut,
which precedes the cast); a cast of a later slot uses `OutagePostWindowCarry`. Both contracts
enter instantiated at the run and source read.

* A raw regular result (even one vetoed by `y`) comes from a tally of a slot `q.slot ≥ s`, since
  its phase time is the event time, no earlier than the gate. The restored regular comparator
  (`restored_regular_writer_of_casts`) closes it at the event time.
* A successful optimistic selection has an indexed optimistic tally whose actual
  three-quarter quorum, counted against the outage opponents at the selection time `z`,
  contains a retained ready supporter. The opponents are counted with the committee selected at
  the slot start, so `z` needs no slack below the horizon. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC Consensus.ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- At a slot's start, the participation committee is C1 for that slot. -/
private theorem outage_selected_at_start {r : (epbsSystem ep V).Run} (s : Nat) :
    (epbsProgress ep V).toExternal.selected r.1 (r.2.key, r.2.sel) (4 * r.1.ΔAC * s) =
      (r.2.sel (.c1 s)).map r.2.key.toEmbedding := by
  let Δ := r.1.ΔAC
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hn : 4 * Δ ≠ 0 := (Int.mul_pos (by decide) hΔ).ne'
  have hd : (4 * Δ * s) / (4 * Δ) = s := Int.mul_ediv_cancel_left _ hn
  change (Model.sysExternal epbsSchema (epbsFamily ep) V).selected r.1 (r.2.key, r.2.sel) _ = _
  simp only [Model.sysExternal]
  have hrole : (Model.protoOf (epbsFamily ep) r.1).participationRole (4 * r.1.ΔAC * s) =
      some (.c1 s) := by
    change some (Role.c1 ((4 * Δ * s) / (4 * Δ)).toNat) = _
    simp only [hd, Int.toNat_natCast]
    rfl
  rw [hrole]

open Classical in
/-- Outage opponents are fewer than half of a slot's seats when observed at any `z` in the
slot whose lookback reaches the slot start. Unlike the vote-time count, `z` may precede the
vote deadline. -/
private theorem outage_start_signer_counts {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (h : OutagePolicy r T b₀ b₁) (s : Nat) (z : Time)
    (hz : z ≤ r.2.horizon) (hne : (r.2.sel (.c1 s)).Nonempty)
    (hlo : max 0 (z - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ 4 * r.1.ΔAC * s)
    (hhi : 4 * r.1.ΔAC * s ≤ z) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    let O := ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
    let K := r.2.sel (.c1 s)
    let B := K.filter fun k => r.2.key k ∈ O
    2 * B.card < K.card := by
  intro η c R O K B
  let p := r.2.point
  let Δ := r.1.ΔAC
  let u : Time := 4 * Δ * s
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hη : 0 < η := by dsimp only [η]; positivity
  have hu : 0 ≤ u := (le_max_left _ _).trans hlo
  have hδ : z - u ≤ η := by
    have hzu : z - η ≤ u := (le_max_right _ _).trans hlo
    linarith
  have hsel : max 0 (z - (z - u)) = u := by rw [sub_sub_cancel, max_eq_right hu]
  have hne' : ((r.2.sel (.c1 s)).map r.2.key.toEmbedding).Nonempty := hne.map
  have hη_eq : (((epbsContract ep).params.η : Nat) : Time) * r.1.ΔAC = η := by
    change ((12 * ep.k + 7 : Nat) : Time) * Δ = η
    push_cast
    rfl
  have hcount := h.2.2.2 (z - u) (sub_nonneg.mpr hhi) (hη_eq.symm ▸ hδ)
  have hcount' := hcount z (hu.trans hhi) hz (by
    change ((epbsProgress ep V).toExternal.selected r.1 (r.2.key, r.2.sel)
      (max 0 (z - (z - u)))).Nonempty
    rw [hsel]
    exact (outage_selected_at_start (r := r) s).symm ▸ hne')
  change (if η ≤ 0 then _ else _) at hcount'
  dsimp only at hcount'
  have hK : (epbsProgress ep V).toExternal.selected ((epbsSystem ep V).pt r).env
      ((epbsProgress ep V).toExternal.ext r) u = _ := outage_selected_at_start (r := r) s
  rw [ite_eq_right hη.not_ge, hsel, hK] at hcount'
  change ((epbsContract ep).params.θ * _ < _) at hcount'
  have hη_eq' : ((epbsContract ep).params.η : Time) * ((epbsSystem ep V).pt r).env.ΔAC = η :=
    hη_eq
  rw [show (epbsContract ep).params.θ = 1 / 2 from rfl, hη_eq'] at hcount'
  have hlt : (O ∩ K.map r.2.key.toEmbedding).card < (R ∩ K.map r.2.key.toEmbedding).card :=
    EnvPoint.opponents_inter_lt_of_retain _ (show z ≤ p.lookAhead (5 * Δ) z from
      le_min (le_add_of_nonneg_right (by positivity)) hz) hcount'
  have cards (U : Finset V) : (K.filter (fun k => r.2.key k ∈ U)).card =
      (U ∩ K.map r.2.key.toEmbedding).card := by
    rw [← Finset.card_map r.2.key.toEmbedding]
    congr 1
    ext y
    constructor
    · intro hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨hk, hU⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_inter.mpr ⟨hU, Finset.mem_map.mpr ⟨k, hk, rfl⟩⟩
    · intro hy
      obtain ⟨hU, hy⟩ := Finset.mem_inter.mp hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_map.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hU⟩, rfl⟩
  let H := K.filter fun k => r.2.key k ∈ R
  have hBH : B.card < H.card := by
    change (K.filter (fun k => r.2.key k ∈ O)).card < (K.filter (fun k => r.2.key k ∈ R)).card
    rw [cards O, cards R]
    exact hlt
  have hdis : Disjoint H B := by
    refine Finset.disjoint_left.mpr fun k hk hb => ?_
    have hR := (Finset.mem_filter.mp hk).2
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hb).2 with ho | hf
    · exact (Finset.mem_sdiff.mp ho).2 hR
    · have hhon := (Finset.mem_filter.mp hR).2.1
      exact hhon (by simpa only [EnvPoint.retain] using hf)
  have hcard := Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset (fun k => r.2.key k ∈ R) K)
    (Finset.filter_subset (fun k => r.2.key k ∈ O) K))
  rw [Finset.card_union_of_disjoint hdis] at hcard
  omega

/-- **First/successor dispatch for a restored cast.** A restored HEAD `v` cast by a signer
retained ready at `d` extends the source read: at the first restored slot `j₁` through the
first-slot bridge (`OutageFirstRestoredCast`), whose arming lookback holds because `d` is at most
the first restored gate (`first_restored_cast_arming_lookback`); at a later slot through the
post-window carry (`OutagePostWindowCarry`). -/
private theorem outage_restored_cast_dispatch {r : (epbsSystem ep V).Run}
    {T b₀ b₁ : Time} {x : V} (hv : (epbsSystem ep V).Valid r)
    (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n)
    (first : ∀ (v : HeadVote (Fintype.card V)) (i : Nat) (d : Time), EmittedAt r v i →
      v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ → evtTime r i ≤ d →
      d ≤ r.2.horizon → max 0 (d - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤
        outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon →
      max 0 (d - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ 4 * r.1.ΔAC * v.slot →
      r.2.key v.signer ∈ (r.2.point.retain d).readyAt
        (max ((epbsSystem ep V).cDur (epbsContract ep) r)
          ((12 * (ep.k : Time) + 7) * r.1.ΔAC - 1)) d →
      RunExtends r (confirmedRead r x T) v.target)
    (carry : ∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
      (outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot ∨
        v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ∧
          r.2.point.AwakeOnClosed (r.2.key v.signer)
            (outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon) (evtTime r i)) →
      RunExtends r (confirmedRead r x T) v.target)
    {v : HeadVote (Fintype.card V)} {i : Nat} {d : Time} (hem : EmittedAt r v i)
    (hrestored : b₁ ≤ 4 * r.1.ΔAC * v.slot + r.1.ΔAC) (hid : evtTime r i ≤ d)
    (hd : d ≤ r.2.horizon)
    (hlook : max 0 (d - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ 4 * r.1.ΔAC * v.slot)
    (hR : r.2.key v.signer ∈ (r.2.point.retain d).readyAt
      (max ((epbsSystem ep V).cDur (epbsContract ep) r)
        ((12 * (ep.k : Time) + 7) * r.1.ΔAC - 1)) d)
    (hfirst : v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ →
      d ≤ 4 * r.1.ΔAC * v.slot + 6 * r.1.ΔAC) :
    RunExtends r (confirmedRead r x T) v.target := by
  let sp := clock ep (Model.pubOf r.1) hn
  have hk := ep.two_le_k
  obtain ⟨hT, hlag, hstop, hbud⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at hbud
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by omega)] at hlag hbud
  have hmin := (ProtocolBlocks.outageRestoredLabel_spec (sp := sp) hT hlag hstop hbud).2
  have hj₁ : outageRestoredLabel sp b₁ ≤ v.slot := hmin v.slot hrestored
  rcases Nat.eq_or_lt_of_le hj₁ with heq | hlt
  · have hdg := hfirst heq.symm
    have horizon : (0 : Time) ≤ r.2.horizon := by
      have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * v.slot :=
        mul_nonneg (by linarith [r.1.ΔAC_pos]) (Int.natCast_nonneg _)
      have := (emittedAt_time hv hem).1
      change 4 * r.1.ΔAC * v.slot ≤ evtTime r i at this
      linarith
    have harm := first_restored_cast_arming_lookback (d := d) hout hn horizon
      (by rw [← heq] at hdg; exact hdg) hd
    exact first v i d hem heq.symm hid hd harm hlook hR
  · exact carry v i hem (Or.inl hlt)

open Classical in
/-- **Later confirmations of a post-recovery reader.** Every confirmation `y` makes from its
regular gate `j` on (regular, even if vetoed, or a successful optimistic selection) is
comparable with the source read. Its supporting restored casts are dispatched by slot: the
first restored slot through `OutageFirstRestoredCast` (with the holder and live-fast lines up to
the gate cut), later slots through `OutagePostWindowCarry`. Readiness is taken at the
confirmation's own event, never at the read time. -/
theorem outage_reader_later_of_dispatch {r : (epbsSystem ep V).Run}
    {T b₀ b₁ t : Time} {x y : V} {s j : Nat}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    (hy : ReadyRead ep r y t)
    (hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (hev : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (hn : 0 < (Model.pubOf r.1).n)
    (first : ∀ (v : HeadVote (Fintype.card V)) (i : Nat) (d : Time), EmittedAt r v i →
      v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ → evtTime r i ≤ d →
      d ≤ r.2.horizon → max 0 (d - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤
        outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon →
      max 0 (d - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ 4 * r.1.ΔAC * v.slot →
      r.2.key v.signer ∈ (r.2.point.retain d).readyAt
        (max ((epbsSystem ep V).cDur (epbsContract ep) r)
          ((12 * (ep.k : Time) + 7) * r.1.ΔAC - 1)) d →
      RunExtends r (confirmedRead r x T) v.target)
    (carry : ∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
      (outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot ∨
        v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ∧
          r.2.point.AwakeOnClosed (r.2.key v.signer)
            (outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon) (evtTime r i)) →
      RunExtends r (confirmedRead r x T) v.target) :
    let k := ((epbsSystem ep V).trace r).endCut t
    ∀ i p u, j ≤ i → i < k → ConfirmedEvent r y i p u →
      NodesComparable r (confirmedRead r x T) u := by
  intro k i p u hji hik hc
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have hkpos : (0 : Time) ≤ (ep.k : Time) * r.1.ΔAC := by positivity
  obtain ⟨hT0, hlag, hstop, hbud⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at hbud
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by omega)] at hlag hbud
  have hi : i < r.2.events.length :=
    (confirmedEvent_iff_exists_slot.mp hc).choose_spec.event_lt_length
  have hjt : evtTime r j = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := by
    simp only [evtTime, Model.Run.cutTime, hev, Model.Event.time]
  have hjit : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ evtTime r i := hjt ▸ evtTime_mono hv hji hi
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hyi : r.2.point.HonestAt y (r.2.cutTime (i + 1)) := fun hf => hy.2.2.1
    (r.2.faultyAt_mono ((hmono (i + 1) _ hik (Nat.findGreatest_le _)).trans
      (cutTime_endCut_le hv hy.1)) hf)
  have hhor : evtTime r i ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (i + 1) hi
  have hcast : ∀ (b : HeadVote (Fintype.card V)) (i' : Nat) (d : Time), EmittedAt r b i' →
      b₁ ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC → evtTime r i' ≤ d →
      d ≤ r.2.horizon → d ≤ 4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC →
      max 0 (d - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ 4 * r.1.ΔAC * b.slot →
      r.2.key b.signer ∈ (r.2.point.retain d).readyAt
        (max ((epbsSystem ep V).cDur (epbsContract ep) r)
          ((12 * (ep.k : Time) + 7) * r.1.ΔAC - 1)) d →
      RunExtends r (confirmedRead r x T) b.target := by
    intro b i' d hem hres hid hd hdg hlook hR
    exact outage_restored_cast_dispatch hv hout hn first carry hem hres hid hd hlook hR
      fun _ => hdg
  obtain ⟨e, he, ℓ, hℓ, hreg | hopt⟩ := hc
  · -- a raw regular result: its tally's slot is at least `s`
    obtain ⟨q, hq, hk, hx'⟩ := hreg
    have hqT : q ∈ Reads.talliesAt r y i :=
      (mem_talliesAt_iff hv).mpr ⟨p, e, he, by rw [tallyDelta_eq]; exact hq⟩
    have hcq : Compat.Confirms (Family.params (Reads.atCut r y i)) q u :=
      Compat.confirms_iff.mpr (Or.inl ⟨hk, hx'⟩)
    obtain ⟨-, -, -, -, A, reg, -⟩ := Family.regular_event hv y hqT hk
    have ht : q.time = evtTime r i := (tally_frame_retained r.2 hv y i hi q hqT).1
    have hphase := (AC.regTally_iff.mp reg).1
    change q.time = 4 * r.1.ΔAC * (q.slot + 1 : Nat) + 2 * r.1.ΔAC at hphase
    push_cast at hphase
    rw [mul_add, mul_one] at hphase
    have hsq : s ≤ q.slot := by
      by_contra! hlt
      have : ((q.slot : Nat) : Int) + 1 ≤ s := by exact_mod_cast hlt
      nlinarith
    have hqrest : b₁ ≤ 4 * r.1.ΔAC * q.slot + r.1.ΔAC := by linarith
    have hs1 : 1 ≤ q.slot := by
      rcases Nat.eq_zero_or_pos q.slot with h0 | h0
      · rw [h0] at hqrest
        push_cast at hqrest
        nlinarith
      · exact h0
    have hcmp := restored_regular_writer_of_casts (a := confirmedRead r x T) clean hout post
      hs1 hyi hqT hk hcq hqrest (fun b i' hem hbs hle hR => hcast b i' (evtTime r i) hem
        (hbs ▸ hqrest) hle hhor (by rw [hbs]; linarith)
        (max_le (by positivity) (by rw [hbs]; nlinarith)) hR)
    exact nodesComparable_iff.mpr hcmp
  -- a successful optimistic selection: a retained ready supporter in its actual quorum
  obtain ⟨U, hu, hsel⟩ := hopt
  obtain ⟨q, hqT, -, hk, -, hqt, hqs, -, -, hquorum⟩ := optimistic_quorum_at_call hv he hℓ hu hsel
  obtain ⟨-, hlate, pool⟩ := AC.optTally_iff.mp (Family.optimistic_event hv y hqT hk)
  let sp := Family.params (Reads.atCut r y i)
  have hstart : sp.ts q.slot ≤ evtTime r i := by
    rw [hqs]
    exact (ProtocolBlocks.ts_le_iff_le_slot sp (by linarith) _).mpr le_rfl
  change 4 * r.1.ΔAC * (q.slot : Int) ≤ evtTime r i at hstart
  rw [hqt] at hlate
  change evtTime r i < 4 * r.1.ΔAC * (q.slot : Int) + 2 * r.1.ΔAC at hlate
  let z := evtTime r i
  let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  let R := (r.2.point.retain z).readyAt c z
  let D := {q.heads with held := q.heads.support}
  let K := r.2.sel (.c1 q.slot)
  let B := K.filter fun k => r.2.key k ∈
    ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
  have hlook : max 0 (z - η) ≤ 4 * r.1.ΔAC * q.slot :=
    max_le (by positivity) (by dsimp only [z, η]; nlinarith)
  have hsq : s ≤ q.slot := by
    by_contra! hlt
    have : ((q.slot : Nat) : Int) + 1 ≤ s := by exact_mod_cast hlt
    nlinarith
  have hqrest : b₁ ≤ 4 * r.1.ΔAC * q.slot + r.1.ΔAC := by linarith
  have hcard := hv.selValid (.c1 q.slot)
  change K.card = min ep.headSeats (Fintype.card V) at hcard
  have hne : K.Nonempty := Finset.card_pos.mp
    (hcard ▸ lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  have counts : 2 * B.card < K.card :=
    outage_start_signer_counts hout q.slot z hhor hne hlook hstart
  have hseats : K.card = sp.committeeSize := hcard.trans (min_comm ..)
  change 3 * sp.committeeSize ≤ 4 * (Confirmation.actual q.frame D u).card at hquorum
  have outside : ∃ k ∈ Confirmation.actual q.frame D u, k ∉ B := by
    by_contra! h
    have hs : (Confirmation.actual q.frame D u).card ≤
        (B : Finset (Fin (Fintype.card V))).card := Finset.card_le_card h
    omega
  obtain ⟨k', hk', hkB⟩ := outside
  obtain ⟨a', ha', rfl, hxa, _⟩ := Compat.mem_actual hk'
  have backed b (hb : b ∈ D.held) :
      b.slot = q.slot ∧ (Reads.atCut r y (i + 1)).node.ac.heads.counts b := by
    obtain ⟨w, hw, hs⟩ := pool b hb
    exact ⟨hs, Or.inl (List.mem_map.mpr ⟨(b, w), hw, rfl⟩)⟩
  obtain ⟨parts, emits⟩ := outage_declaration_signers hv (Nat.succ_le_of_lt hi) backed hlook le_rfl
  have hR := ((Finset.mem_filter.mp
    ((Finset.mem_union.mp (parts (Finset.mem_image_of_mem _ ha'))).resolve_right hkB)).2)
  obtain ⟨j', hj', hE⟩ := emits a' ha' hkB
  have has := (backed a' ha').1
  have hsrc := hcast a' j' z hE (has ▸ hqrest)
    (evtTime_mono hv (Nat.le_of_lt_succ hj') hi) hhor (by rw [has]; dsimp only [z]; linarith)
    (has ▸ hlook) hR
  exact nodesComparable_iff.mpr
    (run_extends_total clean hsrc (runExtends_of_tally hv hi hyi hqT hxa))

/-- The first restored label is within `k` slots of the cover label: by minimality of the label,
`b₁ ≤ b₀ + (4k − 5)Δ < ts(coverLabel(b₀) + k) + Δ`. -/
private theorem restoredLabel_le_cover {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n) :
    let sp := clock ep (Model.pubOf r.1) hn
    outageRestoredLabel sp b₁ ≤ coverLabel sp b₀ + ep.k := by
  intro sp
  have hΔ := r.1.ΔAC_pos
  have hk := ep.two_le_k
  obtain ⟨hT, hlag, hstop, hbud⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at hbud
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by omega)] at hlag hbud
  have hkpos : (0 : Time) ≤ (ep.k : Time) * r.1.ΔAC := by positivity
  have h0 : (0 : Time) ≤ b₀ - 2 * sp.Δ := by
    change (0 : Time) ≤ b₀ - 2 * r.1.ΔAC; nlinarith
  have hnot := mt (ProtocolBlocks.ts_le_iff_le_slot sp h0 ((coverLabel sp b₀ : Int) + 1)).mp
    (by rw [coverLabel_eq]; omega)
  change ¬ 4 * r.1.ΔAC * ((coverLabel sp b₀ : Int) + 1) ≤ b₀ - 2 * r.1.ΔAC at hnot
  refine (ProtocolBlocks.outageRestoredLabel_spec (sp := sp) hT hlag hstop hbud).2 _ ?_
  change b₁ ≤ 4 * r.1.ΔAC * ((coverLabel sp b₀ + ep.k : Nat) : Int) + r.1.ΔAC
  push_cast
  nlinarith

open Classical in
/-- **The holder step at a non-genesis-rooted origin.** A post-stop holder cast emitted by
`ts(j₁) + Δ` (so of a slot at most `j₁ ≤ coverLabel(b₀) + k`), by a caster ready at the window
end (so awake from the window start and honest throughout), extends the origin `P`, given the
origin's holder and live-fast lines at its cut: `outage_holder_cast_of_writer` with the writer
of `outage_holder_writer_of_window`. -/
private theorem outage_origin_holder_step {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} {T b₀ b₁ : Time} {σ : Nat} {P : Node}
    (clean : CleanRun r) (adm : Admissible ep r avail) (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) (pre : ACServiceBefore r b₀) (kernel : PrefixKernel r b₀)
    (source : OriginBy r b₀ σ P) (sourceStart : 4 * r.1.ΔAC * σ ≤ T)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ P) (nonGenesis : P.root ≠ ep.genesisRoot)
    {i : Nat} (hit : evtTime r i ≤
      4 * r.1.ΔAC * outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ + r.1.ΔAC)
    (afterStop : b₀ < evtTime r i) (previous : OutageHolderLine (r := r) hn T b₀ b₁ P i)
    (locks : ∀ k ≤ i, OutageLiveFastCompatible r P k) :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := ProtocolBlocks.outageWinStart sp b₀ r.2.horizon
    let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    ∀ b : HeadVote (Fintype.card V), EmittedAt r b i → r.2.key b.signer ∈ R →
      T < sp.ts b.slot → w ≤ sp.ts b.slot → evtTime r i ≤ z → RunExtends r P b.target := by
  intro sp w z η c R b hemb hR _ _ hiz
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have below : RunExtends r P P := by
    obtain ⟨B, hB, _⟩ := genesis
    exact ⟨B, hB, .refl⟩
  have hbslot : b.slot ≤ coverLabel sp b₀ + ep.k := by
    have h := (emittedAt_time hv hemb).1
    change 4 * r.1.ΔAC * b.slot ≤ evtTime r i at h
    have : b.slot ≤ outageRestoredLabel sp b₁ := by
      by_contra! hlt
      have : ((outageRestoredLabel sp b₁ : Nat) : Int) + 1 ≤ b.slot := by exact_mod_cast hlt
      nlinarith
    exact this.trans (restoredLabel_le_cover hout hn)
  have hready := (Finset.mem_filter.mp hR).2
  have hhor : (0 : Time) ≤ r.2.horizon :=
    (evtTime_nonneg hv i).trans (hiz.trans (outageWinEnd_le_horizon sp b₁ r.2.horizon))
  have awake : r.2.point.AwakeOnClosed (r.2.key b.signer) w (evtTime r i) := by
    intro u hu1 hu2
    have hwin := outage_window_start_le hout hn hhor
    refine hready.2 u ?_ (hu2.trans hiz)
    refine le_trans ?_ (hwin.trans hu1)
    exact max_le_max_left 0 (by
      have : η - 1 ≤ c := le_max_right _ _
      dsimp only [η] at this ⊢
      linarith)
  have honest : ∀ u ≤ evtTime r i, r.2.point.HonestAt (r.2.key b.signer) u :=
    fun u hu hf => hready.1 (r.2.point.faultyAt_mono (hu.trans hiz) hf)
  exact outage_holder_cast_of_writer clean hout hn kernel source below sourceStart genesis
    previous locks hemb hiz
    (outage_holder_writer_of_window clean adm hout hn pre kernel source below sourceStart
      genesis nonGenesis previous locks hemb afterStop hbslot hiz awake honest)

open Classical in
/-- **The holder and live-fast lines up to the first restored casts.** For a node `a` below a
non-genesis-rooted origin `P`, at any cut whose earlier events all lie by `ts(j₁) + Δ` (such as
the cut of a cast of the first restored slot `j₁`): `outage_holder_and_fast_lines` for `a`, whose
holder step is the origin's step (`outage_origin_holder_step`, with the origin's own lines at the
earlier cuts) followed by `a ⪯ P`. Both window inequalities hold since the earlier events are by
`ts(j₁) + Δ` and the first restored gate is within the window end and the horizon. -/
private theorem outage_first_cast_lines {r : (epbsSystem ep V).Run}
    {avail : PayloadId → Time → Prop} {T b₀ b₁ : Time} {σ : Nat} {a P : Node}
    (clean : CleanRun r) (adm : Admissible ep r avail) (hout : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) (pre : ACServiceBefore r b₀) (kernel : PrefixKernel r b₀)
    (source : OriginBy r b₀ σ P) (sourceStart : 4 * r.1.ΔAC * σ ≤ T) (below : RunExtends r a P)
    (genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ a) (nonGenesis : P.root ≠ ep.genesisRoot)
    (gateHorizon : 4 * r.1.ΔAC * outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ +
      2 * r.1.ΔAC ≤ r.2.horizon) :
    ∀ i, (∀ i' < i, evtTime r i' ≤
      4 * r.1.ΔAC * outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ + r.1.ΔAC) →
      OutageHolderLine (r := r) hn T b₀ b₁ a i ∧ OutageLiveFastCompatible r a i := by
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hk := ep.two_le_k
  let sp := clock ep (Model.pubOf r.1) hn
  let j₁ := outageRestoredLabel sp b₁
  have hgate : 4 * r.1.ΔAC * j₁ + 6 * r.1.ΔAC ≤ b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC :=
    outage_restored_gate_le_winEnd hout hn
  obtain ⟨hT, hlag, -, -⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  push_cast at hlag
  have hkpos : (0 : Time) ≤ (ep.k : Time) * r.1.ΔAC := by positivity
  have hb0 : 0 ≤ b₀ := by nlinarith
  have hzeq : ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon =
      min (b₁ + (4 * (ep.k : Time) + 6) * r.1.ΔAC) r.2.horizon := by
    rw [ProtocolBlocks.outageWinEnd_eq]; rfl
  have hgz : 4 * r.1.ΔAC * j₁ + 2 * r.1.ΔAC ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon :=
    hzeq ▸ le_min (by linarith) gateHorizon
  have genesisP : RunExtends r ⟨ep.genesisRoot, .pending⟩ P := genesis.trans below
  have belowP : RunExtends r P P := by
    obtain ⟨B, hB, _⟩ := genesisP
    exact ⟨B, hB, .refl⟩
  have window (i : Nat) (hcut : ∀ i' < i, evtTime r i' ≤ 4 * r.1.ΔAC * j₁ + r.1.ΔAC) :
      ∀ (y : V) i', i' < i → b₀ < evtTime r i' →
        let sp := Family.params (Reads.atCut r y i')
        let z := ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
        evtTime r i' ≤ z ∧ sp.ts (sp.slot (evtTime r i')) + sp.Δ ≤ z := by
    intro y i' hi' _
    have hi't := hcut i' hi'
    have hts := (ProtocolBlocks.ts_le_iff_le_slot sp (evtTime_nonneg hv i')
      (sp.slot (evtTime r i'))).mpr le_rfl
    change evtTime r i' ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon ∧
      sp.ts (sp.slot (evtTime r i')) + r.1.ΔAC ≤ ProtocolBlocks.outageWinEnd sp b₁ r.2.horizon
    exact ⟨by linarith, by linarith⟩
  have linesP (i : Nat) (hcut : ∀ i' < i, evtTime r i' ≤ 4 * r.1.ΔAC * j₁ + r.1.ΔAC) :
      OutageHolderLine (r := r) hn T b₀ b₁ P i ∧ OutageLiveFastCompatible r P i :=
    outage_holder_and_fast_lines clean hout hn kernel source sourceStart belowP genesisP hb0
      (fun y i' hi' hb => (window i hcut y i' hi' hb).1) (fun i' hi' afterStop previous locks =>
        outage_origin_holder_step clean adm hout hn pre kernel source sourceStart genesisP
          nonGenesis (hcut i' hi') afterStop previous locks)
  intro i hcut
  refine outage_holder_and_fast_lines clean hout hn kernel source sourceStart below genesis hb0
    (fun y i' hi' hb => (window i hcut y i' hi' hb).1)
    fun i' hi' afterStop _ _ b hemb hR hTs hws hiz => ?_
  have hcut' (m : Nat) (hm : m ≤ i') : ∀ i'' < m, evtTime r i'' ≤ 4 * r.1.ΔAC * j₁ + r.1.ΔAC :=
    fun i'' h => hcut i'' (by omega)
  exact below.trans (outage_origin_holder_step clean adm hout hn pre kernel source sourceStart
    genesisP nonGenesis (hcut i' hi') afterStop (linesP i' (hcut' i' le_rfl)).1
    (fun m hm => (linesP m (hcut' m hm)).2) b hemb hR hTs hws hiz)

/-- An honest cast's target extends the genesis node. -/
private theorem genesis_le_emitted_target {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) {v : HeadVote (Fintype.card V)} {i : Nat}
    (hem : EmittedAt r v i) : RunExtends r ⟨ep.genesisRoot, .pending⟩ v.target := by
  obtain ⟨q, hq, ha, hon⟩ := emittedAt_iff.mp hem
  obtain ⟨B, hB, _⟩ := emitted_target_held hv hq ha
  have ht : evtTime r i = q.time := (head_cast_sends hv hq ha).2.1
  have hj : HonestCut r (r.2.key v.signer) (i + 1) :=
    ⟨Nat.succ_le_of_lt (emittedAt_lt_length hv hem),
      (congrArg (r.2.point.HonestAt (r.2.key v.signer)) ht).mpr hon⟩
  exact genesis_le_of_emitted_target hv hem ⟨_, honestBlocks_of_cut hv hj hB, .refl⟩

/-- **The residual genesis-rooted origin case** of the outage source, kept as an explicit premise
until it is settled: a source read other than genesis-pending has no slotted origin of the
genesis root below the outage stop. -/
def OutageOriginNonGenesis (r : (epbsSystem ep V).Run) (T b₀ : Time) (a : Node) : Prop :=
  a ≠ ⟨ep.genesisRoot, .pending⟩ → ∀ σ P, OriginBy r b₀ σ P → 4 * r.1.ΔAC * σ ≤ T →
    RunExtends r a P → P.root ≠ ep.genesisRoot

theorem outageOriginNonGenesis_iff {r : (epbsSystem ep V).Run} {T b₀ : Time} {a : Node} :
    OutageOriginNonGenesis r T b₀ a ↔ (a ≠ ⟨ep.genesisRoot, .pending⟩ → ∀ σ P,
      OriginBy r b₀ σ P → 4 * r.1.ΔAC * σ ≤ T → RunExtends r a P → P.root ≠ ep.genesisRoot) :=
  Iff.rfl

open Classical in
/-- **Later confirmations of a post-recovery reader, from the two restored-cast contracts.**
The conclusion of `OutageReaderLater`, with one more premise, the residual genesis-rooted origin
case (`OutageOriginNonGenesis`). A source at or below genesis-pending is below every honest cast.
Otherwise the source is below a slotted origin `P` (`outage_reader_source`, which also supplies the
prefix kernel), of non-genesis root; a first restored cast then has the source's holder and
live-fast lines at its own cut (`outage_first_cast_lines`), never at the reader's gate. -/
theorem outage_reader_later_of_contracts (first : OutageFirstRestoredCast ep V)
    (carry : OutagePostWindowCarry ep V) :
    ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t} {s j : Nat},
    CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
    b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
    OutageOriginNonGenesis r T b₀ (confirmedRead r x T) →
    b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC →
    r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)) →
    let k := ((epbsSystem ep V).trace r).endCut t
    j < k → ∀ i p u, j ≤ i → i < k → (i = j → 0 < p) → ConfirmedEvent r y i p u →
      NodesComparable r (confirmedRead r x T) u := by
  intro r avail T b₀ b₁ x y t s j clean adm hout pre post hx ht hy residual hrestore hev k _
    i p u hji hik _ hc
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
  let sp := clock ep (Model.pubOf r.1) hn
  obtain ⟨hT, hlag, hstop, hbud⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at hbud
  have hk := ep.two_le_k
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by omega)] at hlag hbud
  have hb : b₀ ≤ r.2.horizon := by have := hy.2.1; linarith
  obtain ⟨kernel, src⟩ := outage_reader_source clean adm hout hb pre hx
  have carryAt := outagePostWindowCarry_iff.mp carry r clean adm hout pre post hx
  have firstAt := outageFirstRestoredCast_iff.mp first r hn clean adm hout pre post kernel hx
  -- the reader's gate is in the horizon, past the first restored gate
  have hjhor : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ r.2.horizon :=
    (hv.in_horizon _ (List.mem_of_getElem? hev)).2
  have hj₁s : outageRestoredLabel sp b₁ ≤ s :=
    (ProtocolBlocks.outageRestoredLabel_spec (sp := sp) hT hlag hstop hbud).2 s hrestore
  have gateHorizon : 4 * r.1.ΔAC * outageRestoredLabel sp b₁ + 2 * r.1.ΔAC ≤ r.2.horizon := by
    have : ((outageRestoredLabel sp b₁ : Nat) : Int) ≤ s := by exact_mod_cast hj₁s
    nlinarith
  have genesis : RunExtends r ⟨ep.genesisRoot, .pending⟩ (confirmedRead r x T) := by
    refine genesis_le_confirmed hv ⟨Nat.findGreatest_le _, fun hf => hx.2.2.1 ?_⟩
    exact r.2.faultyAt_mono (cutTime_endCut_le hv hx.1) hf
  have hfirst : ∀ (v : HeadVote (Fintype.card V)) (i : Nat) (d : Time), EmittedAt r v i →
      v.slot = outageRestoredLabel sp b₁ → evtTime r i ≤ d →
      d ≤ r.2.horizon → max 0 (d - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤
        outageWinStart sp b₀ r.2.horizon →
      max 0 (d - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ 4 * r.1.ΔAC * v.slot →
      r.2.key v.signer ∈ (r.2.point.retain d).readyAt
        (max ((epbsSystem ep V).cDur (epbsContract ep) r)
          ((12 * (ep.k : Time) + 7) * r.1.ΔAC - 1)) d →
      RunExtends r (confirmedRead r x T) v.target := by
    intro v i' d hem hs hid hd harm hlook hR
    by_cases hgen : confirmedRead r x T = ⟨ep.genesisRoot, .pending⟩
    · have h := genesis_le_emitted_target hv hem
      rw [← hgen] at h
      exact h
    rcases src with he | hg | ⟨σ, P, source, sourceStart, below⟩
    · exact absurd he hgen
    · exact hg.trans (genesis_le_emitted_target hv hem)
    have hil := emittedAt_lt_length hv hem
    have hcut : ∀ i'' < i', evtTime r i'' ≤ 4 * r.1.ΔAC * outageRestoredLabel sp b₁ + r.1.ΔAC := by
      intro i'' h
      have h1 := evtTime_mono hv h.le hil
      have h2 := (emittedAt_time hv hem).2
      change evtTime r i' ≤ _ at h2
      rw [hs] at h2
      linarith
    obtain ⟨hline, hlive⟩ := outage_first_cast_lines clean adm hout hn pre kernel source
      sourceStart below genesis (residual hgen σ P source sourceStart below) gateHorizon i' hcut
    exact firstAt v i' d hem hs hid hd harm hlook hR hline hlive
  exact outage_reader_later_of_dispatch clean hout post hy hrestore hev hn hfirst
    (fun v i' hem h => carryAt v i' hem h) i p u hji hik hc

end Consensus.EpbsGoldilocks.Correct

end
