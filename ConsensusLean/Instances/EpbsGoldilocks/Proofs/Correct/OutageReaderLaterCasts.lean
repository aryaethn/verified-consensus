module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderObligations
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderRegular
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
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

/-! # The outage reader: later confirmations, from the restored cast line

Every confirmation a post-recovery reader `y` makes at or after its regular gate `j` (the tick
at `4Δs + 6Δ`, with `s` a restored slot) is comparable with the source read `a`, given the
restored cast line: every HEAD of a restored slot emitted by a signer that is retained ready at
a time `d` within the outage lookback extends `a` (`hrest`).

* A raw regular result (even one vetoed by `y`) comes from a tally of a slot `q.slot ≥ s`, since
  its phase time is the event time, no earlier than the gate. The restored regular comparator
  (`restored_regular_writer_of_casts`) closes it at the event time.
* A successful optimistic selection has an indexed optimistic tally whose actual
  three-quarter quorum, counted against the outage opponents at the selection time `z`,
  contains a retained ready supporter. Its slot is past `s + 1`, so the supporter's HEAD is
  restored. The opponents are counted with the committee selected at the slot start, so `z`
  needs no slack below the horizon. -/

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

open Classical in
/-- **Later confirmations of a post-recovery reader, from the restored cast line.** Every
confirmation `y` makes from its regular gate `j` on (regular, even if vetoed, or a successful
optimistic selection) is comparable with the source read, given that every restored HEAD cast
by a retained ready signer extends the source read (`hrest`). -/
theorem outage_reader_later_of_casts {r : (epbsSystem ep V).Run} {T b₀ b₁ t : Time}
    {x y : V} {s j : Nat}
    (clean : CleanRun r) (hout : OutagePolicy r T b₀ b₁) (post : PostStopService r b₁)
    (hy : ReadyRead ep r y t)
    (hrestore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    (hev : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * s + 6 * r.1.ΔAC)))
    (hrest : ∀ (v : HeadVote (Fintype.card V)) (i : Nat) (d : Time), EmittedAt r v i →
      b₁ ≤ 4 * r.1.ΔAC * v.slot + r.1.ΔAC → evtTime r i ≤ d → d ≤ r.2.horizon →
      max 0 (d - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ 4 * r.1.ΔAC * v.slot →
      r.2.key v.signer ∈ (r.2.point.retain d).readyAt
        (max ((epbsSystem ep V).cDur (epbsContract ep) r)
          ((12 * (ep.k : Time) + 7) * r.1.ΔAC - 1)) d →
      RunExtends r (confirmedRead r x T) v.target) :
    let k := ((epbsSystem ep V).trace r).endCut t
    ∀ i p u, j ≤ i → i < k → ConfirmedEvent r y i p u →
      NodesComparable r (confirmedRead r x T) u := by
  intro k i p u hji hik hc
  have hv := clean.1
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have hkpos : (0 : Time) ≤ (ep.k : Time) * r.1.ΔAC := by positivity
  obtain ⟨hT0, hlag, hstop, -⟩ := hout.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  push_cast at hlag
  have hi : i < r.2.events.length :=
    (confirmedEvent_iff_exists_slot.mp hc).choose_spec.event_lt_length
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hjt : evtTime r j = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := by
    simp only [evtTime, Model.Run.cutTime, hev, Model.Event.time]
  have hjit : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ evtTime r i := hjt ▸ evtTime_mono hv hji hi
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hyi : r.2.point.HonestAt y (r.2.cutTime (i + 1)) := fun hf => hy.2.2.1
    (r.2.faultyAt_mono ((hmono (i + 1) _ hik (Nat.findGreatest_le _)).trans
      (cutTime_endCut_le hv hy.1)) hf)
  have hhor : evtTime r i ≤ r.2.horizon :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (i + 1) hi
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
    have hqrest : b₁ ≤ 4 * r.1.ΔAC * q.slot + r.1.ΔAC := by linarith
    have hs1 : 1 ≤ q.slot := by
      rcases Nat.eq_zero_or_pos q.slot with h0 | h0
      · rw [h0] at hqrest
        push_cast at hqrest
        nlinarith
      · exact h0
    have hcmp := restored_regular_writer_of_casts (a := confirmedRead r x T) clean hout post
      hs1 hyi hqT hk hcq hqrest (fun b i' hem hbs hle hR => hrest b i' (evtTime r i) hem
        (hbs ▸ hqrest) hle hhor (max_le (by positivity) (by rw [hbs]; nlinarith)) hR)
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
  have hsrc := hrest a' j' z hE (has ▸ hqrest) (evtTime_mono hv (Nat.le_of_lt_succ hj') hi)
    hhor (has ▸ hlook) hR
  exact nodesComparable_iff.mpr
    (run_extends_total clean hsrc (runExtends_of_tally hv hi hyi hqT hxa))

end Consensus.EpbsGoldilocks.Correct

end
