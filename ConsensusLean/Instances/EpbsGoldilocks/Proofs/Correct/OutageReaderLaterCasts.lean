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
    {T b₀ b₁ : Time} {x : V} {cut : Nat} (hv : (epbsSystem ep V).Valid r)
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
      OutageHolderLine (r := r) hn T b₀ b₁ (confirmedRead r x T) i →
      OutageLiveFastCompatible r (confirmedRead r x T) i →
      RunExtends r (confirmedRead r x T) v.target)
    (carry : ∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
      (outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot ∨
        v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ∧
          r.2.point.AwakeOnClosed (r.2.key v.signer)
            (outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon) (evtTime r i)) →
      RunExtends r (confirmedRead r x T) v.target)
    (line : ∀ n ≤ cut, OutageHolderLine (r := r) hn T b₀ b₁ (confirmedRead r x T) n)
    (live : ∀ n ≤ cut, OutageLiveFastCompatible r (confirmedRead r x T) n)
    {v : HeadVote (Fintype.card V)} {i : Nat} {d : Time} (hem : EmittedAt r v i)
    (hrestored : b₁ ≤ 4 * r.1.ΔAC * v.slot + r.1.ΔAC) (hid : evtTime r i ≤ d)
    (hd : d ≤ r.2.horizon)
    (hlook : max 0 (d - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ 4 * r.1.ΔAC * v.slot)
    (hR : r.2.key v.signer ∈ (r.2.point.retain d).readyAt
      (max ((epbsSystem ep V).cDur (epbsContract ep) r)
        ((12 * (ep.k : Time) + 7) * r.1.ΔAC - 1)) d)
    (hfirst : v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ →
      d ≤ 4 * r.1.ΔAC * v.slot + 6 * r.1.ΔAC ∧ i ≤ cut) :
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
  · obtain ⟨hdg, hic⟩ := hfirst heq.symm
    have horizon : (0 : Time) ≤ r.2.horizon := by
      have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * v.slot :=
        mul_nonneg (by linarith [r.1.ΔAC_pos]) (Int.natCast_nonneg _)
      have := (emittedAt_time hv hem).1
      change 4 * r.1.ΔAC * v.slot ≤ evtTime r i at this
      linarith
    have harm := first_restored_cast_arming_lookback (d := d) hout hn horizon
      (by rw [← heq] at hdg; exact hdg) hd
    exact first v i d hem heq.symm hid hd harm hlook hR (line i hic) (live i hic)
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
      OutageHolderLine (r := r) hn T b₀ b₁ (confirmedRead r x T) i →
      OutageLiveFastCompatible r (confirmedRead r x T) i →
      RunExtends r (confirmedRead r x T) v.target)
    (carry : ∀ (v : HeadVote (Fintype.card V)) (i : Nat), EmittedAt r v i →
      (outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ < v.slot ∨
        v.slot = outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ∧
          r.2.point.AwakeOnClosed (r.2.key v.signer)
            (outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon) (evtTime r i)) →
      RunExtends r (confirmedRead r x T) v.target)
    (line : ∀ n ≤ j, OutageHolderLine (r := r) hn T b₀ b₁ (confirmedRead r x T) n)
    (live : ∀ n ≤ j, OutageLiveFastCompatible r (confirmedRead r x T) n) :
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
  -- the first restored label is at most the gate slot, so a first-slot cast precedes the gate
  have hj₁s : outageRestoredLabel (clock ep (Model.pubOf r.1) hn) b₁ ≤ s :=
    (ProtocolBlocks.outageRestoredLabel_spec (sp := clock ep (Model.pubOf r.1) hn)
      hT0 hlag hstop hbud).2 s hrestore
  have hcast : ∀ (b : HeadVote (Fintype.card V)) (i' : Nat) (d : Time), EmittedAt r b i' →
      s ≤ b.slot → b₁ ≤ 4 * r.1.ΔAC * b.slot + r.1.ΔAC → evtTime r i' ≤ d →
      d ≤ r.2.horizon → d ≤ 4 * r.1.ΔAC * b.slot + 6 * r.1.ΔAC →
      max 0 (d - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ 4 * r.1.ΔAC * b.slot →
      r.2.key b.signer ∈ (r.2.point.retain d).readyAt
        (max ((epbsSystem ep V).cDur (epbsContract ep) r)
          ((12 * (ep.k : Time) + 7) * r.1.ΔAC - 1)) d →
      RunExtends r (confirmedRead r x T) b.target := by
    intro b i' d hem hsb hres hid hd hdg hlook hR
    refine outage_restored_cast_dispatch hv hout hn first carry line live hem hres hid hd hlook hR
      fun heq => ⟨hdg, ?_⟩
    have hbs : b.slot = s := le_antisymm (heq ▸ hj₁s) hsb
    have hit := (emittedAt_time hv hem).2
    change evtTime r i' ≤ _ at hit
    rw [hbs] at hit
    by_contra! hlt
    have := evtTime_mono hv hlt.le (emittedAt_lt_length hv hem)
    linarith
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
        (hbs ▸ hsq) (hbs ▸ hqrest) hle hhor (by rw [hbs]; linarith)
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
  have hsrc := hcast a' j' z hE (has ▸ hsq) (has ▸ hqrest)
    (evtTime_mono hv (Nat.le_of_lt_succ hj') hi) hhor (by rw [has]; dsimp only [z]; linarith)
    (has ▸ hlook) hR
  exact nodesComparable_iff.mpr
    (run_extends_total clean hsrc (runExtends_of_tally hv hi hyi hqT hxa))

end Consensus.EpbsGoldilocks.Correct

end
