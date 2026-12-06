module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.GateSlot
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.CallLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Laws
import Mathlib.Tactic.Ring

public section

namespace Consensus.EpbsGoldilocks

open Consensus.ProtocolBlocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {T b₀ b₁ : Time}

private theorem outage_times (h : OutagePolicy r T b₀ b₁) :
    0 ≤ T ∧ T + (4 * (ep.k : Time) + 6) * r.1.ΔAC ≤ b₀ ∧ b₀ ≤ b₁ ∧
      b₁ ≤ b₀ + (4 * (ep.k : Time) - 5) * r.1.ΔAC := by
  obtain ⟨hT, hlag, hstop, hbudget⟩ := h.1
  change T + ((4 * ep.k + 6 : Nat) : Time) * r.1.ΔAC ≤ b₀ at hlag
  change b₁ ≤ b₀ + ((4 * ep.k - 5 : Nat) : Time) * r.1.ΔAC at hbudget
  have hk := ep.two_le_k
  push_cast [Nat.cast_sub (show 5 ≤ 4 * ep.k by omega)] at hlag hbudget
  exact ⟨hT, hlag, hstop, hbudget⟩

/-- The first restored vote is strictly past the cover label, but no later than its lock expiry.
Every proposal from the source read or earlier is outside the unserved cover labels. -/
theorem outage_restored_window (h : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) :
    let sp := clock ep (Model.pubOf r.1) hn
    let j₀ := coverLabel sp b₀
    let j₁ := outageRestoredLabel sp b₁
    (∀ σ : Nat, sp.ts σ ≤ T → σ + ep.k < j₀) ∧
      j₀ < j₁ ∧ j₁ ≤ j₀ + ep.k ∧ b₁ ≤ sp.ts j₁ + sp.Δ := by
  dsimp only
  let sp := clock ep (Model.pubOf r.1) hn
  obtain ⟨hT, hlag, hstop, hbudget⟩ := outage_times h
  have hw := (outage_window_numbers (sp := sp) hT hlag hstop hbudget (hor := 0) le_rfl).1
  obtain ⟨hfirst, hmin⟩ := outageRestoredLabel_spec (sp := sp) hT hlag hstop hbudget
  refine ⟨fun σ hσ => (armed_label_lt (sp := sp) hT hlag hσ).1, ?_,
    hmin _ hw.2.2.2.2.1, hfirst⟩
  by_contra! hle
  have ht := (ts_le_iff sp).2 (show (outageRestoredLabel sp b₁ : Int) ≤ coverLabel sp b₀ by
    exact_mod_cast hle)
  linarith [hw.2.2.2.2.2.1]

/-- Source data have a pre-stop delivery deadline no later than the timeout of
any slot in the arming band, even when the holder restarted at its window start. -/
theorem outage_source_deadline (h : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) (horizon : b₀ ≤ r.2.horizon) :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := outageWinStart sp b₀ r.2.horizon
    0 ≤ w ∧ max T w + sp.Δ ≤ b₀ ∧
      ∀ s : Nat, (coverLabel sp b₀ : Int) - ep.k ≤ s →
        max T w + sp.Δ ≤ sp.ts s + sp.Δ := by
  intro sp w
  obtain ⟨hT, hlag, hstop, hbud⟩ := outage_times h
  have hΔ := r.1.ΔAC_pos
  have hK : 0 ≤ (4 * (ep.k : Time)) * r.1.ΔAC := by positivity
  have hb : T + r.1.ΔAC ≤ b₀ := by linarith
  have hTb : T ≤ b₀ := by linarith
  have hTh : 0 ≤ r.2.horizon := hT.trans (hTb.trans horizon)
  have hw := (outage_window_numbers (sp := sp) hT hlag hstop hbud hTh).2.1
  have hTw : T ≤ w := by
    rw [show w = outageWinStart sp b₀ r.2.horizon from rfl, outageWinStart_eq]
    exact le_min ((show T ≤ b₀ - (4 * sp.k + 6) * sp.Δ by exact le_sub_iff_add_le.mpr hlag).trans
      (le_max_right _ _)) (hTb.trans horizon)
  have hwb : w ≤ b₀ - sp.Δ := by
    rw [show w = outageWinStart sp b₀ r.2.horizon from rfl, outageWinStart_eq]
    apply (min_le_left _ _).trans
    apply max_le <;> change _ ≤ b₀ - r.1.ΔAC
    · linarith
    · change b₀ - (4 * (ep.k : Time) + 6) * r.1.ΔAC ≤ b₀ - r.1.ΔAC
      linarith
  rw [max_eq_right hTw]
  refine ⟨hw.1, le_sub_iff_add_le.mp hwb, fun s hs => ?_⟩
  exact add_le_add_left (hw.2.1.trans ((ts_le_iff sp).2 hs)) _

/-- The retained look-back covers the entire arming window. -/
theorem outage_window_start_le (h : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (horizon : 0 ≤ r.2.horizon) :
    let sp := clock ep (Model.pubOf r.1) hn
    let z := outageWinEnd sp b₁ r.2.horizon
    max 0 (z - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ outageWinStart sp b₀ r.2.horizon := by
  obtain ⟨hT, hlag, hstop, hbud⟩ := outage_times h
  exact (outage_window_numbers hT hlag hstop hbud horizon).2.2

/-- The retained holder's actual counting endpoint supplies its wake history.
It need not remain awake or honest until the end of the fixed arming window. -/
theorem outage_holder_awake_at_endpoint (hn : 0 < (Model.pubOf r.1).n) {y : V} {d : Time} :
    let w := outageWinStart (clock ep (Model.pubOf r.1) hn) b₀ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    max 0 (d - η) ≤ w → y ∈ (r.2.point.retain d).readyAt c d →
    r.2.point.AwakeOnClosed y w d ∧ ∀ u ≤ d, r.2.point.HonestAt y u := by
  classical
  intro w η c hw hy
  have hready : (r.2.point.retain d).Ready c y d := (Finset.mem_filter.mp hy).2
  have hc : η - 1 ≤ c := le_max_right _ _
  have hleft : max 0 (d - c - 1) ≤ w := (max_le_max le_rfl (by linarith)).trans hw
  exact ⟨fun u hwu hud => hready.2 u (hleft.trans hwu) hud,
    fun u hud hbad => hready.1 (r.2.point.faultyAt_mono hud hbad)⟩

/-- A holder counted at the end of the arming window was honest and awake
throughout that window, with the same widened catch-up used in the count. -/
theorem outage_holder_window (h : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (horizon : 0 ≤ r.2.horizon) {y : V} :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := outageWinStart sp b₀ r.2.horizon
    let z := outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    y ∈ (r.2.point.retain z).readyAt c z →
    r.2.point.AwakeOnClosed y w z ∧ ∀ u ≤ z, r.2.point.HonestAt y u :=
  outage_holder_awake_at_endpoint hn (outage_window_start_le h hn horizon)

/-- A caster awake in the arming window is charged either to the holder set or
to the opponents, even if compromised only after its cast. -/
theorem outage_caster_classified (h : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    (horizon : 0 ≤ r.2.horizon) {y : V} {u : Time} :
    let sp := clock ep (Model.pubOf r.1) hn
    let w := outageWinStart sp b₀ r.2.horizon
    let z := outageWinEnd sp b₁ r.2.horizon
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    let O := ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
    w ≤ u → u ≤ z → r.1.awake y u = true → y ∈ R ∪ O := by
  classical
  intro sp w z η c R O hwu huz haw
  by_cases hR : y ∈ R
  · exact Finset.mem_union_left _ hR
  apply Finset.mem_union_right
  by_cases hF : y ∈ r.2.point.faultyAt z
  · exact Finset.mem_union_right _ hF
  have hw : max 0 (z - η) ≤ w := outage_window_start_le h hn horizon
  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hw.trans hwu, huz, hF, haw⟩, hR⟩)

/-- A read after the advertised recovery delay has a latest regular confirmation gate
whose voting phase was already served by the restored network. -/
theorem outage_latest_confirmation_gate (h : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) {t : Time} (ht : b₁ + 9 * r.1.ΔAC ≤ t) :
    let sp := clock ep (Model.pubOf r.1) hn
    ∃ s : Nat, b₁ ≤ sp.ts s + sp.Δ ∧ sp.ts s + 6 * sp.Δ ≤ t ∧ t < sp.ts s + 10 * sp.Δ := by
  obtain ⟨hT, hlag, hstop, -⟩ := outage_times h
  have hΔ := r.1.ΔAC_pos
  have hlag₀ : 0 ≤ (4 * (ep.k : Time) + 6) * r.1.ΔAC := by positivity
  exact outage_latest_gate _ (by linarith) ht

/-- The ready reader has been awake since the previous slot start at the latest
recovery gate. The gate occurs within the execution horizon, even at equality
with the read time. -/
theorem outage_reader_window (h : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    {y : V} {t : Time} (ht : b₁ + 9 * r.1.ΔAC ≤ t) (hy : ReadyRead ep r y t) :
    let sp := clock ep (Model.pubOf r.1) hn
    ∃ s : Nat, outageRestoredLabel sp b₁ ≤ s ∧
      sp.ts s + 6 * sp.Δ ≤ t ∧ t < sp.ts s + 10 * sp.Δ ∧
      sp.ts s + 6 * sp.Δ ≤ r.2.horizon ∧ r.2.point.AwakeOnClosed y (sp.ts s) t := by
  let sp := clock ep (Model.pubOf r.1) hn
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := outage_latest_confirmation_gate h hn ht
  obtain ⟨hT, hlag, hstop, hbud⟩ := outage_times h
  have hmin := (outageRestoredLabel_spec (sp := sp) hT hlag hstop hbud).2
  refine ⟨s, hmin s hs₁, hs₂, hs₃, hs₂.trans hy.2.1, ?_⟩
  intro u hsu hut
  apply hy.2.2.2 u _ hut
  change max 0 (t - 19 * r.1.ΔAC - 1) ≤ u
  have hΔ := r.1.ΔAC_pos
  have hs₀ : 0 ≤ sp.ts s := by
    change 0 ≤ 4 * r.1.ΔAC * (s : Int)
    positivity
  change t < sp.ts s + 10 * r.1.ΔAC at hs₃
  exact max_le (hs₀.trans hsu) (by linarith)

/-- The two arming gates are both within the horizon of any eligible
post-recovery read, including the cover gate that lies after the outage start. -/
theorem outage_arming_gate_bound (h : OutagePolicy r T b₀ b₁) (hn : 0 < (Model.pubOf r.1).n)
    {t : Time} (ht : b₁ + 9 * r.1.ΔAC ≤ t) (horizon : t ≤ r.2.horizon) :
    let sp := clock ep (Model.pubOf r.1) hn
    ∀ s : Nat, s ≤ coverLabel sp b₀ → sp.ts s + 6 * sp.Δ ≤ r.2.horizon := by
  let sp := clock ep (Model.pubOf r.1) hn
  change ∀ s : Nat, s ≤ coverLabel sp b₀ → sp.ts s + 6 * sp.Δ ≤ r.2.horizon
  intro s hs
  obtain ⟨j, hrestore, hj, _⟩ := outage_latest_confirmation_gate h hn ht
  obtain ⟨hT, hlag, hstop, hbud⟩ := outage_times h
  have hmin := (outageRestoredLabel_spec (sp := sp) hT hlag hstop hbud).2
  have hcover := (outage_restored_window h hn).2.1
  have hsj : s ≤ j := hs.trans (hcover.le.trans (hmin _ hrestore))
  have hsle : sp.ts s ≤ sp.ts j := (ts_le_iff sp).2 (by exact_mod_cast hsj)
  exact (add_le_add_left hsle (6 * sp.Δ)).trans (hj.trans horizon)

/-- Up to the cover lock's expiry, a post-stop cast uses the previous regular
gate if that lock is still live, and the cover gate otherwise. The selected
gate is strictly before the cast, even when the cast is at its slot start. -/
theorem outage_holder_writer_slot (h : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) {s : Nat} {u : Time} :
    let sp := clock ep (Model.pubOf r.1) hn
    let j₀ := coverLabel sp b₀
    b₀ < u → sp.ts s ≤ u → u ≤ sp.ts s + sp.Δ → s ≤ j₀ + ep.k →
    let m := if s ≤ j₀ - 1 + ep.k then j₀ - 1 else j₀
    m < s ∧ s ≤ m + ep.k ∧ T < sp.ts m ∧
      outageWinStart sp b₀ r.2.horizon ≤ sp.ts m ∧ sp.ts m + 6 * sp.Δ < u := by
  intro sp j₀ hstop hstart hend hexp m
  obtain ⟨hT, hlag, _, _⟩ := outage_times h
  change T + (4 * (ep.k : Time) + 6) * sp.Δ ≤ b₀ at hlag
  have hΔ := sp.toParams.hΔ
  have hK := ep.two_le_k
  have hk : (0 : Time) ≤ (4 * (ep.k : Time)) * sp.Δ := by positivity
  obtain ⟨hgate, hgate'⟩ := coverLabel_gates (sp := sp) (b₀ := b₀)
    (by linarith only [hT, hlag, hk, hΔ])
  have hj₀ : ep.k < j₀ := (armed_label_lt (sp := sp) (σ := 0) hT hlag
    (by simpa only [Goldilocks.AC.ACParams.ts, Nat.cast_zero, mul_zero] using hT)).2
  have hs : j₀ < s := by
    by_contra! hle
    have ht := (ts_le_iff sp).2 (show (s : Int) ≤ j₀ by exact_mod_cast hle)
    linarith only [ht, hstop, hend, hgate, hΔ]
  have hprev : sp.ts (j₀ - 1 : Nat) + 6 * sp.Δ = sp.ts j₀ + 2 * sp.Δ := by
    simp only [Goldilocks.AC.ACParams.ts]
    rw [Nat.cast_sub (by omega : 1 ≤ j₀), Nat.cast_one, mul_sub, mul_one]
    ring
  have hK' : (2 : Time) ≤ ep.k := by exact_mod_cast hK
  have extra := mul_nonneg (show (0 : Time) ≤ 4 * (ep.k : Time) - 4 by linarith only [hK']) hΔ.le
  have hTprev : T < sp.ts (j₀ - 1 : Nat) := by linarith only [hlag, hgate', hprev, extra]
  have hwprev : outageWinStart sp b₀ r.2.horizon ≤ sp.ts (j₀ - 1 : Nat) := by
    rw [outageWinStart_eq]
    apply (min_le_left _ _).trans
    apply max_le (hT.trans hTprev.le)
    change b₀ - (4 * (ep.k : Time) + 6) * sp.Δ ≤ sp.ts (j₀ - 1 : Nat)
    linarith only [hgate', hprev, extra]
  by_cases he : s ≤ j₀ - 1 + ep.k
  · rw [show m = j₀ - 1 from ite_eq_left he]
    exact ⟨by omega, he, hTprev, hwprev, by linarith only [hprev, hgate, hstop]⟩
  rw [show m = j₀ from ite_eq_right he]
  have hg := (ts_le_iff sp).2 (show ((j₀ + 2 : Nat) : Int) ≤ s by
    exact_mod_cast (show j₀ + 2 ≤ s by omega))
  have hg' : sp.ts (j₀ + 2 : Nat) = sp.ts j₀ + 8 * sp.Δ := by
    simp only [Goldilocks.AC.ACParams.ts]
    push_cast
    ring
  have hprevle := (ts_le_iff sp).2 (show (((j₀ - 1 : Nat) : Int)) ≤ j₀ by
    exact_mod_cast Nat.sub_le j₀ 1)
  exact ⟨hs, hexp, hTprev.trans_le hprevle, hwprev.trans hprevle,
    by linarith only [hg, hg', hstart, hΔ]⟩

/-- Both writers' voting phases and delivery deadlines are still served before
the stop. A counted holder was already awake at the preceding slot start. -/
theorem outage_writer_vote_window (h : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) {s : Nat} :
    let sp := clock ep (Model.pubOf r.1) hn
    let j₀ := coverLabel sp b₀
    j₀ - 1 ≤ s → s ≤ j₀ →
    1 ≤ s ∧ outageWinStart sp b₀ r.2.horizon ≤ sp.ts (s - 1 : Nat) ∧
      sp.ts s + 2 * sp.Δ ≤ b₀ := by
  intro sp j₀ hprev hs
  obtain ⟨hT, hlag, _, _⟩ := outage_times h
  change T + (4 * (ep.k : Time) + 6) * sp.Δ ≤ b₀ at hlag
  have hΔ := sp.toParams.hΔ
  have hk : (0 : Time) ≤ (4 * (ep.k : Time)) * sp.Δ := by positivity
  obtain ⟨hgate, hgate'⟩ := coverLabel_gates (sp := sp) (b₀ := b₀)
    (by linarith only [hT, hlag, hk, hΔ])
  have hK := ep.two_le_k
  have hj₀ : ep.k < j₀ := (armed_label_lt (sp := sp) (σ := 0) hT hlag
    (by simpa only [Goldilocks.AC.ACParams.ts, Nat.cast_zero, mul_zero] using hT)).2
  have hpos : 1 ≤ s := by omega
  have hts := (ts_le_iff sp).2 (show (s : Int) ≤ j₀ by exact_mod_cast hs)
  refine ⟨hpos, ?_, (add_le_add_left hts _).trans hgate⟩
  rw [outageWinStart_eq]
  apply (min_le_left _ _).trans
  apply max_le
  · simp only [Goldilocks.AC.ACParams.ts]
    positivity
  have hsk : (j₀ : Int) ≤ ((s - 1 : Nat) : Int) + ep.k := by omega
  have hgap := (ts_le_iff sp).2 hsk
  change b₀ - (4 * (ep.k : Time) + 6) * sp.Δ ≤ sp.ts (s - 1 : Nat)
  change b₀ < sp.ts j₀ + 6 * sp.Δ at hgate'
  simp only [Goldilocks.AC.ACParams.ts, mul_add] at hgap hgate' ⊢
  linarith only [hgap, hgate']

/-- Every row read by either slow writer comes from a strictly later label
than the source origin, and its own regular call is still before the stop.
The writer is awake by that row's slot start, not necessarily one slot earlier. -/
theorem outage_saved_row_window (h : OutagePolicy r T b₀ b₁)
    (hn : 0 < (Model.pubOf r.1).n) (horizon : b₀ ≤ r.2.horizon) {σ s q : Nat} :
    let sp := clock ep (Model.pubOf r.1) hn
    let j₀ := coverLabel sp b₀
    sp.ts σ ≤ T → j₀ - 1 ≤ s → s ≤ j₀ → (s : Int) - ep.k < q → q < s →
      σ < q ∧ 0 < q ∧ outageWinStart sp b₀ r.2.horizon ≤ sp.ts q ∧
        sp.ts q + 6 * sp.Δ ≤ b₀ ∧ sp.ts q + 6 * sp.Δ < sp.ts s + 6 * sp.Δ := by
  intro sp j₀ hσ hprev hs hq₀ hq₁
  obtain ⟨hT, hlag, _, _⟩ := outage_times h
  change T + (4 * (ep.k : Time) + 6) * sp.Δ ≤ b₀ at hlag
  have hΔ := sp.toParams.hΔ
  have hk : (0 : Time) ≤ (4 * (ep.k : Time)) * sp.Δ := by positivity
  have hK := ep.two_le_k
  obtain ⟨hσ₀, hj₀⟩ : σ + ep.k < j₀ ∧ ep.k < j₀ := armed_label_lt (sp := sp) hT hlag hσ
  have hq : (j₀ : Int) - ep.k ≤ q := by omega
  have hw := (outage_source_deadline h hn horizon).2.2 q hq
  have hwq : outageWinStart sp b₀ r.2.horizon ≤ sp.ts q := by
    have hw' := add_le_add_left (le_max_right T (outageWinStart sp b₀ r.2.horizon)) sp.Δ
    exact le_of_add_le_add_right (hw'.trans hw)
  have hgate := (coverLabel_gates (sp := sp) (b₀ := b₀)
    (by linarith only [hT, hlag, hk, hΔ])).1
  have hqj := (ts_le_iff sp).2 (show (q : Int) + 1 ≤ j₀ by omega)
  have hqs := (ts_lt_iff sp).2 (show (q : Int) < s by exact_mod_cast hq₁)
  refine ⟨by omega, by omega, hwq, ?_, add_lt_add_left hqs _⟩
  simp only [Goldilocks.AC.ACParams.ts, mul_add, mul_one] at hqj hgate ⊢
  linarith only [hqj, hgate]

/-- A later tick of the same validator in the writer's slot cannot be at the
regular phase again. This uses event identity, not strict time between cuts. -/
theorem outage_later_tick_not_writer_phase (hv : (epbsSystem ep V).Valid r)
    {y : V} {i j : Nat} {s : Nat} {u t : Time} (hij : i < j)
    (hi : r.2.events[i]? = some (.tick y u)) (hj : r.2.events[j]? = some (.tick y t))
    (hu : u = 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC) :
    t ≠ 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC := by
  intro ht
  have eq : u = t := hu.trans ht.symm
  rw [← eq] at hj
  obtain ⟨hil, hie⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hjl, hje⟩ := List.getElem?_eq_some_iff.mp hj
  have hsame : r.2.events[i] = r.2.events[j] := hie.trans hje.symm
  exact hij.ne ((hv.nodup.getElem_inj_iff).mp hsame)

/-- The cover is the first regular gate after the stop. In the same validator's
earlier event, a regular gate cannot have the selected writer's label. -/
theorem outage_earlier_regular_pre_stop (h : OutagePolicy r T b₀ b₁)
    (hv : (epbsSystem ep V).Valid r) (hn : 0 < (Model.pubOf r.1).n)
    {y : V} {i j q s : Nat} (hij : i < j)
    (hi : r.2.events[i]? = some (.tick y (4 * r.1.ΔAC * (q + 1 : Nat) + 2 * r.1.ΔAC)))
    (hj : r.2.events[j]? = some (.tick y (4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)))
    (hs : s ≤ coverLabel (clock ep (Model.pubOf r.1) hn) b₀) : evtTime r i ≤ b₀ := by
  let sp := clock ep (Model.pubOf r.1) hn
  have hΔ := r.1.ΔAC_pos
  have ⟨hT, hlag, _, _⟩ := outage_times h
  have hlag₀ : 0 ≤ (4 * (ep.k : Time)) * r.1.ΔAC := by positivity
  have hstop : 2 * sp.Δ ≤ b₀ := by
    change 2 * r.1.ΔAC ≤ b₀
    linarith only [hΔ, hT, hlag, hlag₀]
  have hit : evtTime r i = 4 * r.1.ΔAC * (q + 1 : Nat) + 2 * r.1.ΔAC := by
    simp only [evtTime, Model.Run.cutTime, hi, Model.Event.time]
  have hjt : evtTime r j = 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC := by
    simp only [evtTime, Model.Run.cutTime, hj, Model.Event.time]
  have htime := evtTime_mono hv hij.le (List.getElem?_eq_some_iff.mp hj).1
  rw [hit, hjt] at htime
  have hle : q + 1 ≤ s + 1 := by
    exact_mod_cast (ts_le_iff sp).mp (show sp.ts (q + 1 : Nat) ≤ sp.ts (s + 1 : Nat) from
      le_of_add_le_add_right htime)
  have hne : q ≠ s := by
    intro heq
    subst q
    exact outage_later_tick_not_writer_phase hv hij hi hj rfl rfl
  change s ≤ coverLabel sp b₀ at hs
  have hq : q + 1 ≤ coverLabel sp b₀ := by omega
  have hts : sp.ts (q + 1 : Nat) ≤ sp.ts (coverLabel sp b₀) :=
    (ts_le_iff sp).mpr (by exact_mod_cast hq)
  rw [hit]
  exact (add_le_add_left hts (2 * sp.Δ)).trans (coverLabel_gates (sp := sp) hstop).1

/-- Exclude a second regular write after an indexed writer. In the writer's
own event the native tick is at index zero; in a later event the tick is unique. -/
theorem outage_after_writer_not_regular_tick (hv : (epbsSystem ep V).Valid r)
    {y : V} {i j p s : Nat} {u : Time}
    (hi : r.2.events[i]? = some (.tick y u))
    (hu : u = 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)
    (later : i < j ∨ i = j ∧ 0 < p)
    (native : p = 0 ∧ ∃ t, r.2.events[j]? = some (.tick y t)) :
    let sp := Family.params (Reads.atCut r y j)
    s + 1 = sp.slot (evtTime r j) →
      evtTime r j ≠ sp.ts (sp.slot (evtTime r j)) + 2 * sp.Δ := by
  intro sp hslot
  rw [← hslot]
  obtain ⟨hp, t, ht⟩ := native
  have hij := later.resolve_right (fun h => h.2.ne' hp)
  have htime : evtTime r j = t := by simp only [evtTime, Model.Run.cutTime, ht, Model.Event.time]
  rw [htime]
  exact outage_later_tick_not_writer_phase hv hij hi ht hu

/-- From the regular writer onward, no call is still in the lock's own slot.
Equality of event times is allowed, including for entries after the writer. -/
theorem outage_writer_slot_lt (hv : (epbsSystem ep V).Valid r)
    {y : V} {i j s : Nat} {u : Time} (hi : r.2.events[i]? = some (.tick y u))
    (hu : u = 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)
    (hij : i ≤ j) (hj : j < r.2.events.length) :
    s < (Family.params (Reads.atCut r y j)).slot (evtTime r j) := by
  let sp := Family.params (Reads.atCut r y j)
  have hphase : u = sp.ts ↑(s + 1) + 2 * sp.Δ := hu
  have hΔ := sp.toParams.hΔ
  have hslot : sp.slot u = s + 1 := by
    apply ProtocolBlocks.slot_of_mem sp (s + 1) <;> rw [hphase]
    · linarith
    · simp only [Goldilocks.AC.ACParams.ts]
      push_cast
      linarith
  have htime : evtTime r i = u := by simp only [evtTime, Model.Run.cutTime, hi, Model.Event.time]
  have hbefore : u ≤ evtTime r j := htime ▸ evtTime_mono hv hij hj
  have ht : sp.slot u ≤ sp.slot (evtTime r j) :=
    Family.clock_slot_mono (L := Reads.atCut r y j) hbefore
  rw [hslot] at ht
  exact (Nat.lt_succ_self s).trans_le ht

/-- Shortening the pre-service interval restricts the recipient deadlines, not
the times of the later consuming calls. -/
theorem preService_mono {c b : Time} (h : ACServiceBefore r b) (hc : c ≤ b) :
    ACServiceBefore r c where
  deltaF := h.deltaF
  message x i m hx hm hi y j q e ℓ hy he hℓ hb hj :=
    h.message x i m hx hm hi y j q e ℓ hy he hℓ (hb.trans hc) hj
  relay x i B hx hB hi y j q hy hq hb hj ha :=
    h.relay x i B hx hB hi y j q hy hq (hb.trans hc) hj ha

theorem outage_selected_in_slot (s : Nat) {t : Time}
    (ht : 4 * r.1.ΔAC * s ≤ t ∧ t < 4 * r.1.ΔAC * s + 4 * r.1.ΔAC) :
    (epbsProgress ep V).toExternal.selected r.1 (r.2.key, r.2.sel) t =
      (r.2.sel (.c1 s)).map r.2.key.toEmbedding := by
  let Δ := r.1.ΔAC
  have hn : 4 * Δ ≠ 0 := (Int.mul_pos (by decide) r.1.ΔAC_pos).ne'
  have hd : t / (4 * Δ) = s := by
    calc
      _ = (4 * Δ * s + (t - 4 * Δ * s)) / (4 * Δ) := by rw [add_sub_cancel]
      _ = _ := by
        rw [Int.mul_add_ediv_left _ _ hn, Int.ediv_eq_zero_of_lt (by linarith [ht.1])
          (by linarith [ht.2]), add_zero]
  change (Model.sysExternal epbsSchema (epbsFamily ep) V).selected r.1 (r.2.key, r.2.sel) _ = _
  simp only [Model.sysExternal]
  have hrole : (Model.protoOf (epbsFamily ep) r.1).participationRole t =
      some (.c1 s) := by
    change some (Role.c1 (t / (4 * Δ)).toNat) = _
    simp only [hd, Int.toNat_natCast]
    rfl
  rw [hrole]

/-- At the voting phase, the current slot's participation committee is C1 for that slot. -/
theorem outage_selected_at_vote (s : Nat) :
    let t : Time := 4 * r.1.ΔAC * s + r.1.ΔAC
    (epbsProgress ep V).toExternal.selected r.1 (r.2.key, r.2.sel) t =
      (r.2.sel (.c1 s)).map r.2.key.toEmbedding :=
  outage_selected_in_slot s ⟨by linarith [r.1.ΔAC_pos], by linarith [r.1.ΔAC_pos]⟩

/-- Observe at the window end but count the actual C1 seats at their earlier vote time.
Opponents include both faults through the window end and awake honest non-holders. -/
private theorem outage_opponents_lt_at (h : OutagePolicy r T b₀ b₁) (s : Nat) (z u : Time)
    (hz : z ≤ r.2.horizon) (hne : (r.2.sel (.c1 s)).Nonempty)
    (selected : (epbsProgress ep V).toExternal.selected r.1 (r.2.key, r.2.sel) u =
      (r.2.sel (.c1 s)).map r.2.key.toEmbedding)
    (hvote : max 0 (z - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ u ∧ u ≤ z) :
    let p := r.2.point
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
    let R := (p.retain z).readyAt c z
    let O := ((p.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ p.faultyAt z
    (O ∩ K).card < (R ∩ K).card := by
  classical
  dsimp only at hvote ⊢
  let Δ := r.1.ΔAC
  let η := (12 * (ep.k : Time) + 7) * Δ
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hη : 0 < η := by dsimp only [η]; positivity
  have hu : 0 ≤ u := (le_max_left _ _).trans hvote.1
  have huz : u ≤ z := hvote.2
  have hδ : z - u ≤ η := by
    have hzu : z - η ≤ u := (le_max_right _ _).trans hvote.1
    linarith
  have hsel : max 0 (z - (z - u)) = u := by rw [sub_sub_cancel, max_eq_right hu]
  have hne' : ((r.2.sel (.c1 s)).map r.2.key.toEmbedding).Nonempty := hne.map
  have hη_eq : (((epbsContract ep).params.η : Nat) : Time) * r.1.ΔAC = η := by
    change ((12 * ep.k + 7 : Nat) : Time) * Δ = η
    push_cast
    rfl
  have hcount := h.2.2.2 (z - u) (sub_nonneg.mpr huz) (hη_eq.symm ▸ hδ)
  have hcount' := hcount z (hu.trans huz) hz (by
    change ((epbsProgress ep V).toExternal.selected r.1 (r.2.key, r.2.sel)
      (max 0 (z - (z - u)))).Nonempty
    rw [hsel]
    exact selected.symm ▸ hne')
  change (if η ≤ 0 then _ else _) at hcount'
  dsimp only at hcount'
  have hK : (epbsProgress ep V).toExternal.selected ((epbsSystem ep V).pt r).env
      ((epbsProgress ep V).toExternal.ext r) u = _ := selected
  rw [ite_eq_right hη.not_ge, hsel, hK] at hcount'
  change ((epbsContract ep).params.θ * _ < _) at hcount'
  have hη_eq' : ((epbsContract ep).params.η : Time) * ((epbsSystem ep V).pt r).env.ΔAC = η := hη_eq
  rw [show (epbsContract ep).params.θ = 1 / 2 from rfl, hη_eq'] at hcount'
  exact EnvPoint.opponents_inter_lt_of_retain _ (show z ≤ r.2.point.lookAhead (5 * Δ) z from
    le_min (le_add_of_nonneg_right (by positivity)) hz) hcount'

/-- Observe at the window end but count the actual C1 seats at their earlier vote time. -/
theorem outage_vote_opponents_lt (h : OutagePolicy r T b₀ b₁) (s : Nat) (z : Time)
    (hz : z ≤ r.2.horizon) (hne : (r.2.sel (.c1 s)).Nonempty)
    (hvote : let u : Time := 4 * r.1.ΔAC * s + r.1.ΔAC
      max 0 (z - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ u ∧ u ≤ z) :
    let p := r.2.point
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
    let R := (p.retain z).readyAt c z
    let O := ((p.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ p.faultyAt z
    (O ∩ K).card < (R ∩ K).card :=
  outage_opponents_lt_at h s z _ hz hne (outage_selected_at_vote s) hvote

open Classical in
/-- Count holders and opponents in the signer-index space of the declaration,
by pulling the outage populations back along the run's key bijection. The
unlock threshold is measured against all assigned seats, not only participants. -/
theorem outage_signer_counts_in_slot (h : OutagePolicy r T b₀ b₁) (s : Nat) (z : Time)
    (hz : z ≤ r.2.horizon) (hne : (r.2.sel (.c1 s)).Nonempty)
    {u : Time} (hslot : 4 * r.1.ΔAC * s ≤ u ∧ u < 4 * r.1.ΔAC * s + 4 * r.1.ΔAC)
    (hu : max 0 (z - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ u ∧ u ≤ z) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    let O := ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
    let K := r.2.sel (.c1 s)
    let H := K.filter fun k => r.2.key k ∈ R
    let B := K.filter fun k => r.2.key k ∈ O
    B.card < H.card ∧ 2 * B.card < K.card := by
  intro η c R O
  let K := r.2.sel (.c1 s)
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
  let B := K.filter fun k => r.2.key k ∈ O
  have hlt : B.card < H.card := by
    change (K.filter (fun k => r.2.key k ∈ O)).card < (K.filter (fun k => r.2.key k ∈ R)).card
    rw [cards O, cards R]
    exact outage_opponents_lt_at h s z u hz hne (outage_selected_in_slot s hslot) hu
  refine ⟨hlt, ?_⟩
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
  change 2 * B.card < K.card
  omega

open Classical in
theorem outage_vote_signer_counts (h : OutagePolicy r T b₀ b₁) (s : Nat) (z : Time)
    (hz : z ≤ r.2.horizon) (hne : (r.2.sel (.c1 s)).Nonempty)
    (hvote : let u : Time := 4 * r.1.ΔAC * s + r.1.ΔAC
      max 0 (z - (12 * (ep.k : Time) + 7) * r.1.ΔAC) ≤ u ∧ u ≤ z) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain z).readyAt c z
    let O := ((r.2.point.retain z).awakeIn (max 0 (z - η)) z \ R) ∪ r.2.point.faultyAt z
    let K := r.2.sel (.c1 s)
    let H := K.filter fun k => r.2.key k ∈ R
    let B := K.filter fun k => r.2.key k ∈ O
    B.card < H.card ∧ 2 * B.card < K.card :=
  outage_signer_counts_in_slot h s z hz hne
    ⟨by linarith [r.1.ΔAC_pos], by linarith [r.1.ΔAC_pos]⟩ hvote

open Classical in
/-- An FG quorum whose signers are all charged in one outage lookback contains
a retained-ready signer. The charge must be supplied for the actual rows, not
inferred from their inclusion in a later block. -/
theorem outage_fg_quorum_holder_of_charged (h : OutagePolicy r T b₀ b₁) {t : Time}
    (ht : 0 ≤ t) (horizon : t ≤ r.2.horizon) (Q : Finset (Fin (Fintype.card V)))
    (hQ : (2 * Fintype.card V + 2) / 3 ≤ Q.card) :
    let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
    let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
    let R := (r.2.point.retain t).readyAt c t
    let A := (r.2.point.retain t).awakeIn (max 0 (t - η)) t
    Q.map r.2.key.toEmbedding ⊆ R ∪ A ∪ r.2.point.faultyAt t →
    ∃ k ∈ Q, r.2.key k ∈ R := by
  intro η c R A hcharged
  let p := r.2.point
  let d := p.lookAhead (5 * r.1.ΔAC) t
  have hΔ := r.1.ΔAC_pos
  have hη : 0 < η := by dsimp [η]; positivity
  have hη_eq : ((epbsContract ep).params.η : Time) * r.1.ΔAC = η := by
    change ((12 * ep.k + 7 : Nat) : Time) * r.1.ΔAC = η
    push_cast
    rfl
  have hcount := h.2.2.1 t ht horizon
  change (p.retain d).EtaReadyAbove (1 / 2) (((epbsContract ep).params.η : Time) * r.1.ΔAC)
    (max ((epbsSystem ep V).cDur (epbsContract ep) r)
      (((epbsContract ep).params.η : Time) * r.1.ΔAC - 1)) t at hcount
  rw [hη_eq, EnvPoint.EtaReadyAbove, ite_eq_right hη.not_ge] at hcount
  have htd : t ≤ d := le_min (le_add_of_nonneg_right (by have := r.1.ΔAC_pos; positivity)) horizon
  let O := (A \ R) ∪ p.faultyAt t
  have hlt : O.card < R.card := by
    simpa only [Finset.inter_univ, EnvPoint.retain, O, A, R, p] using
      (EnvPoint.opponents_inter_lt_of_retain (p := p) (η := η) (c := c) (t := t) Finset.univ htd
        (by simpa only [Finset.inter_univ] using hcount))
  have hdis : Disjoint R O := Finset.disjoint_left.mpr fun k hk ho => by
    rcases Finset.mem_union.mp ho with ho | hf
    · exact (Finset.mem_sdiff.mp ho).2 hk
    · exact (Finset.mem_filter.mp hk).2.1 (by simpa only [EnvPoint.retain] using hf)
  have hsum : R.card + O.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdis]
    exact Finset.card_le_univ _
  by_contra! hnone
  have hsub : Q.map r.2.key.toEmbedding ⊆ O := by
    intro k hk
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hk
    rcases Finset.mem_union.mp (hcharged hk) with ha | hf
    · rcases Finset.mem_union.mp ha with hr | ha
      · exact (hnone v hv hr).elim
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, hnone v hv⟩)
    · exact Finset.mem_union_right _ hf
  have hle := Finset.card_le_card hsub
  rw [Finset.card_map] at hle
  omega

/-- Outage population readiness bounds faulty validators below the FG quorum,
including at cuts without a C1 committee bound for the attesting signers. -/
theorem outage_fg_faults_lt (h : OutagePolicy r T b₀ b₁) {t : Time}
    (ht : 0 ≤ t) (horizon : t ≤ r.2.horizon) :
    (r.2.point.faultyAt t).card < (2 * Fintype.card V + 2) / 3 := by
  classical
  let p := r.2.point
  let q := p.retain (p.lookAhead (5 * r.1.ΔAC) t)
  have hready := (h.2.2.1 t ht horizon).readyAbove (by change 0 ≤ (1 : ℚ) / 2; norm_num)
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r)
    (((epbsContract ep).params.η : Time) * r.1.ΔAC - 1)
  change (1 / 2 : ℚ) * (((q.readyAt c t).card : ℚ) + (q.faultyAt t).card) <
    ((q.readyAt c t).card : ℚ) at hready
  have hfr : (q.faultyAt t).card < (q.readyAt c t).card := by
    exact_mod_cast (show ((q.faultyAt t).card : ℚ) < (q.readyAt c t).card by linarith)
  have hdis : Disjoint (q.readyAt c t) (q.faultyAt t) := Finset.disjoint_left.mpr fun v hv =>
    (Finset.mem_filter.mp (show v ∈ Finset.univ.filter (fun v => q.Ready c v t) from hv)).2.1
  have hsum : (q.readyAt c t).card + (q.faultyAt t).card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdis]
    exact Finset.card_le_univ _
  have htq : t ≤ p.lookAhead (5 * r.1.ΔAC) t :=
    le_min (le_add_of_nonneg_right (by have := r.1.ΔAC_pos; positivity)) horizon
  have hf : (p.faultyAt t).card ≤ (q.faultyAt t).card := Finset.card_le_card (p.faultyAt_mono htq)
  change (p.faultyAt t).card < _
  omega

/-- An FG-size quorum contains a signer honest at the observation time. -/
theorem outage_fg_quorum_honest (h : OutagePolicy r T b₀ b₁) {t : Time}
    (ht : 0 ≤ t) (horizon : t ≤ r.2.horizon) (Q : Finset (Fin (Fintype.card V)))
    (hQ : (2 * Fintype.card V + 2) / 3 ≤ Q.card) :
    ∃ v ∈ Q, r.2.point.HonestAt (r.2.key v) t := by
  classical
  by_contra! hbad
  have hsub : Q.map r.2.key.toEmbedding ⊆ r.2.point.faultyAt t := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact Classical.not_not.mp (hbad v hv)
  have hbound := Finset.card_le_card hsub
  rw [Finset.card_map] at hbound
  exact (outage_fg_faults_lt h ht horizon).not_ge (hQ.trans hbound)

end Consensus.EpbsGoldilocks

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ETime)

open Classical in
/-- The saved row belongs to the tally, not to the confirmation record: a veto
does not erase it, and an update for a different label cannot overwrite it. -/
theorem regular_saved {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (s : Nat) :
    (regular sp A Φ t s).saved = Function.update A.saved (s : Int)
      (Confirmation.getConfirmation Φ s
        { A.headView Φ s ⊤ with
          support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support }) := by
  unfold regular
  dsimp only
  split
  · rename_i h
    rw [h]
  · rename_i x h
    rw [h]
    dsimp only
    split
    · rfl
    · unfold record
      split <;> rfl

private theorem optimistic_saved {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : (optimistic sp A Φ t).saved = A.saved := by
  classical
  unfold optimistic
  dsimp only
  split <;> split_ifs <;> first | rfl | (unfold record; split <;> rfl)

private theorem receive_saved {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (t : Time) (m : Message sp.n) : (receive sp A t m).saved = A.saved := by
  cases m <;> simp only [receive] <;> (try split) <;> rfl

private theorem tryHead_saved {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    (tryHead sp A Φ t self).1.saved = A.saved := by
  classical
  unfold tryHead
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  rw [optimistic_saved, receive_saved]
  rfl

/-- A saved regular result is not erased by a restart, receipt, or HEAD cast.
Only a joined regular tick of this very label may overwrite the row. -/
theorem step_keeps_saved {sp : Goldilocks.AC.ACParams} (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) (c : (epbsAC sp).Call) (j : Int)
    (other : c = .tick → joined sp (eraseState A) t →
      t = sp.ts (sp.slot t) + 2 * sp.Δ → ↑(sp.slot t - 1) ≠ j) :
    ((epbsAC sp).step self A Φ t c).1.saved j = A.saved j := by
  classical
  cases c with
  | message m =>
    change Message sp.n at m
    change (tryHead sp (optimistic sp (receive sp (eraseState A) t m) (eraseFrame Φ) t)
      (eraseFrame Φ) t self).1.saved j = _
    rw [tryHead_saved, optimistic_saved, receive_saved]
    rfl
  | block B =>
    let S := eraseState A
    let D := eraseBlock B
    let U := if ∃ C u, (C, u) ∈ S.blocks ∧ C.root = D.root then S else
        {S with blocks := (D, t) :: S.blocks}
    change (tryHead sp (optimistic sp U (eraseFrame Φ) t) (eraseFrame Φ) t self).1.saved j = _
    rw [tryHead_saved, optimistic_saved]
    unfold U
    split <;> rfl
  | toFG | restart => rfl
  | proposal =>
    change (proposal sp (eraseState A) (eraseFrame Φ) t).1.saved j = _
    unfold proposal
    split <;> rfl
  | tick =>
    change (tick sp (eraseState A) (eraseFrame Φ) t self).1.saved j = _
    unfold tick
    dsimp only
    split
    · rfl
    · rename_i hjoin
      split
      · rw [tryHead_saved]; rfl
      · split
        · rename_i hphase
          have hne := other rfl (not_not.mp hjoin) hphase
          generalize hU : (if sp.slot t = 0 then eraseState A else
            regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1)) = U
          have hsave : U.saved j = A.saved j := by
            rw [← hU]
            split
            · rfl
            · rw [regular_saved, Function.update_of_ne (Ne.symm hne)]
              rfl
          split <;> exact hsave
        · rfl

end Consensus.EpbsGoldilocks.AC

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- The saved row is unchanged at an actual logged call, unless it can write
that exact label's regular confirmation. -/
theorem logged_call_keeps_saved (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : e ∈ eventLog r y i) (hcut : e.cut = .ac ℓ) (s : Int)
    (other : let sp := Family.params (Reads.atCut r y i)
      let t := evtTime r i
      ℓ.call = .tick → AC.joined sp (eraseState e.acPre) t →
        t = sp.ts (sp.slot t) + 2 * sp.Δ → ↑(sp.slot t - 1) ≠ s) :
    e.acPost.saved s = e.acPre.saved s := by
  obtain ⟨self, hs⟩ := eventLog_ac_step r hv he hcut
  have h := AC.step_keeps_saved e.acPre ℓ.frame (evtTime r i) self ℓ.call s other
  rwa [hs] at h

section SavedRow

open Family

variable {p : Public} (s : Int)

private def savedRow (L : Local ep p) := L.node.ac.saved s

private theorem onMessage_savedRow (L : Local ep p) (m : Message p.n) :
    savedRow s (publish L none (Goldilocks.Node.onMessage L.key L.node L.time m)) =
      savedRow s L :=
  AC.step_keeps_saved L.node.ac (Goldilocks.Node.frame L.node) L.time L.key
    (.message m) s (by intro h; cases h)

private theorem onBlock_savedRow (L : Local ep p) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.saved s = savedRow s L := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · rfl
  split
  · rfl
  rename_i fg _
  exact AC.step_keeps_saved L.node.ac (Goldilocks.Node.frame {L.node with fg}) L.time L.key
    (.block B) s (by intro h; cases h)

set_option backward.isDefEq.respectTransparency false in
private theorem ingest_savedRow (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : savedRow s (ingest L o ds) = savedRow s L := by
  classical
  unfold ingest
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · split
    · exact onMessage_savedRow s _ _
    · rfl
  · split <;> rfl
  · rfl
  · rename_i i _
    split
    · rename_i k j digest _ _
      split
      · let B := i.beacon ep.genesisRoot digest k
        let held := i.header.heads.held.filter fun v => v.slot + 1 = j
        let decl := Function.update L.node.ac.declarations B.root
          (⟨held, i.header.heads.support ∩ held⟩ : Declaration p.n Node)
        let U : Local ep p := {L with
          seen := o :: L.seen
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        split <;> exact onBlock_savedRow s U B
      · rfl
    · rfl

private theorem release_savedRow (L : Local ep p) : savedRow s (release L) = savedRow s L := by
  unfold release
  dsimp only
  split <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem retry_savedRow (L : Local ep p) (k : Nat) :
    savedRow s (retry k L) = savedRow s L := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    unfold retry
    split
    · rfl
    · rw [ih, release_savedRow, ingest_savedRow]
      rfl

set_option backward.isDefEq.respectTransparency false in
private theorem process_savedRow (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : savedRow s (process L o ds) = savedRow s L := by
  unfold process
  apply List.foldlRecOn (motive := fun U => savedRow s U = savedRow s L) _ _
    (show savedRow s (noteProposals L o.parts ds) = savedRow s L from rfl)
  intro U hu x _
  rwa [retry_savedRow, release_savedRow, ingest_savedRow]

set_option backward.isDefEq.respectTransparency false in
private theorem recordOwn_savedRow (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : savedRow s (recordOwn L o ds) = savedRow s L := by
  let W := release (ingest (noteProposals L [o] ds) o ds)
  have hw : savedRow s (retry (if L.atTick then 0 else W.pending.length) W) = savedRow s L := by
    rw [retry_savedRow, show savedRow s W = _ from
      (release_savedRow s _).trans (ingest_savedRow s (noteProposals L [o] ds) o ds)]
    rfl
  unfold recordOwn
  dsimp only
  generalize retry (if L.atTick then 0 else W.pending.length) W = U at hw ⊢
  split
  · split
    · rw [retry_savedRow, onMessage_savedRow, hw]
    · exact hw
  · exact hw

set_option backward.isDefEq.respectTransparency false in
private theorem act_savedRow (L : Local ep p) (d : Duty)
    (other : ∀ t, d = .tick t → t = (params L).ts ((params L).slot t) + 2 * (params L).Δ →
      ↑((params L).slot t - 1) ≠ s) : savedRow s (act L d).1 = savedRow s L := by
  cases d with
  | tick t =>
    exact AC.step_keeps_saved L.node.ac (Goldilocks.Node.frame L.node) t L.key .tick s
      (fun _ _ => other t rfl)
  | receive t =>
    exact List.foldlRecOn (motive := fun U : Local ep p => savedRow s U = savedRow s L) L.inbox
      (fun U (o, ds) => process U o ds) (Eq.refl (savedRow s L))
      (fun U h (o, ds) _ => (process_savedRow s U o ds).trans h)
  | retry => exact retry_savedRow s L _
  | release => exact release_savedRow s L
  | propose j =>
    have h := AC.step_keeps_saved L.node.ac (Goldilocks.Node.frame L.node) L.time L.key
      .proposal s (by intro h; cases h)
    simp only [act]
    split <;> exact h
  | offer j => simp only [act]; split <;> rfl
  | attest => simp only [act]; split <;> (try split) <;> (try split) <;> rfl

omit [DecidableEq V] in
private theorem tick_duty_time (E : Env V) {t u : Time} (hd : Duty.tick u ∈
    (Model.protoOf (epbsFamily ep) E).duties t) : u = t := by
  classical
  change Duty.tick u ∈ [.tick t] ++ (if _ then [.propose _] else []) ++
    (if _ then [.offer _] else []) ++ [.receive t, .release, .attest, .retry] at hd
  split_ifs at hd <;> simpa using hd

set_option backward.isDefEq.respectTransparency false in
private theorem savedRow_succ (y : V) {i : Nat} {e}
    (he : r.2.events[i]? = some e)
    (other : ∀ t, e = .tick y t →
      let sp := params (Reads.atCut r y i)
      t = sp.ts (sp.slot t) + 2 * sp.Δ → ↑(sp.slot t - 1) ≠ s) :
    savedRow s (Reads.atCut r y (i+1)) = savedRow s (Reads.atCut r y i) := by
  let Q : Local ep (pubOf r.1) → Prop := fun L => savedRow s L = savedRow s (Reads.atCut r y i)
  have hr (L : Local ep (pubOf r.1)) o ds (h : Q L) : Q (recordOwn L o ds) :=
    (recordOwn_savedRow s L o ds).trans h
  change Q (r.2.stateBefore (i+1) y).st
  rw [r.2.stateBefore_succ he]
  by_cases hw : e.node = y
  · cases e with
    | tick w t =>
      change w = y at hw
      subst w
      rw [Run.step, Function.update_self]
      refine r.2.tick_invariant Q _ y t ?_ (fun L o ds _ => hr L o ds) rfl
      intro L d hd hL
      refine (act_savedRow s L d ?_).trans hL
      intro u hdu
      subst d
      rw [tick_duty_time r.1 hd]
      exact other t rfl
    | deliver w o t =>
      change w = y at hw
      subst w
      rw [Run.step, Function.update_self]
      refine r.2.deliver_invariant Q _ y o t ?_ (fun L x ds _ => hr L x ds) rfl
      intro L d hd hL
      refine (act_savedRow s L d ?_).trans hL
      intro u hdu
      subst d
      change Duty.tick u ∈ [.receive t, .release] at hd
      simp at hd
    | restart w u =>
      change w = y at hw
      subst w
      rw [Run.step, Function.update_self]
      rfl
  · cases e <;> simp only [Event.node] at hw <;>
      rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> rfl

/-- A saved regular result is durable across a segment without a regular
tick for that row. The half-open interval contains the intervening events. -/
theorem saved_eq_between_cuts (y : V) {a b : Nat} (hab : a ≤ b) (hb : b ≤ r.2.events.length)
    (other : ∀ i, a ≤ i → i < b → ∀ t, r.2.events[i]? = some (.tick y t) →
      let sp := params (Reads.atCut r y i)
      t = sp.ts (sp.slot t) + 2 * sp.Δ → ↑(sp.slot t - 1) ≠ s) :
    (Reads.atCut r y b).node.ac.saved s = (Reads.atCut r y a).node.ac.saved s := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have hlt : b < r.2.events.length := hb
    have he : r.2.events[b]? = some r.2.events[b] := List.getElem?_eq_getElem hlt
    have hs := savedRow_succ s y he (fun t ht =>
      other b hab (Nat.lt_succ_self b) t (he.trans (congrArg some ht)))
    exact hs.trans (ih (Nat.le_of_lt hlt) (fun i hai hib => other i hai (Nat.lt_succ_of_lt hib)))

/-- Positive labels have exactly one possible writing time. Once that tick
has occurred, uniqueness of events rules out another write, even on restart. -/
theorem saved_eq_after_gate (hv : (epbsSystem ep V).Valid r) (y : V) {j a b : Nat}
    (hj : 0 < j) (hab : a + 1 ≤ b) (hb : b ≤ r.2.events.length)
    (he : r.2.events[a]? = some (.tick y (4 * r.1.ΔAC * j + 6 * r.1.ΔAC))) :
    (Reads.atCut r y b).node.ac.saved j = (Reads.atCut r y (a+1)).node.ac.saved j := by
  apply saved_eq_between_cuts _ y hab hb
  intro i hai _ t ht sp hphase hlabel
  have hlabel' : (sp.slot t - 1 : Nat) = j := by exact_mod_cast hlabel
  have hslot : sp.slot t = j + 1 := by omega
  have ht' : t = 4 * r.1.ΔAC * j + 6 * r.1.ΔAC := by
    rw [hslot] at hphase
    change t = 4 * r.1.ΔAC * ↑(j + 1 : Nat) + 2 * r.1.ΔAC at hphase
    rw [hphase]
    push_cast
    ring
  subst t
  obtain ⟨hl, hg⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨hi, hgi⟩ := List.getElem?_eq_some_iff.mp ht
  have := (List.Nodup.getElem_inj_iff hv.nodup (hi := hl) (hj := hi)).mp (hg.trans hgi.symm)
  omega

set_option backward.isDefEq.respectTransparency false in
/-- The first tick duty is the sole writer inside its awake event. -/
theorem saved_after_tick_duty (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    {t : Time} (he : r.2.events[i]? = some (.tick y t)) (haw : r.1.awake y t) :
    let L := (protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i y).st t
      (mempool r.2.inbox y t)
    (Reads.atCut r y (i+1)).node.ac.saved s = (act L (.tick t)).1.node.ac.saved s := by
  classical
  let P := protoOf (epbsFamily ep) r.1
  let nd := r.2.stateBefore i y
  let start : Model.Node P := ⟨P.clock nd.st t (mempool r.2.inbox y t), nd.seen⟩
  let Q : P.State → Prop := fun L => savedRow s L = savedRow s (act start.st (.tick t)).1
  have hr (L : P.State) o ds (h : Q L) : Q (P.recordOwn L o ds) :=
    (recordOwn_savedRow s L o ds).trans h
  change Q (r.2.stateBefore (i+1) y).st
  rw [r.2.stateBefore_succ he, Run.step, Function.update_self, r.2.tick_of_awake nd y t haw]
  apply releaseAll_invariant Q _ _ _ _ (fun L o ds _ => hr L o ds)
  obtain ⟨tail, htail, hd⟩ : ∃ tail, P.duties t = .tick t :: tail ∧
      ∀ u, Duty.tick u ∉ tail := by
    refine ⟨_, rfl, ?_⟩
    intro u hu
    change Duty.tick u ∈ (if _ then [.propose _] else []) ++
      (if _ then [.offer _] else []) ++ [.receive t, .release, .attest, .retry] at hu
    split_ifs at hu <;> simp at hu
  rw [show (protoOf (epbsFamily ep) r.1).duties t = _ from htail, r.2.runDuties_cons]
  refine r.2.runDuties_invariant Q y tail _ ?_ (fun L o ds _ => hr L o ds) ?_
  · intro L d hm hL
    refine (act_savedRow s L d ?_).trans hL
    rintro u rfl
    exact (hd u hm).elim
  · have hsel : r.2.ownKey y ∈ r.2.sel (P.role (.tick t)) := by
      change r.2.ownKey y ∈ r.2.sel .localDuty
      rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
      exact Finset.mem_univ _
    rw [r.2.dutyStep_eq, ite_eq_left hsel]
    exact releaseAll_invariant Q _ _ _ _ (fun L o ds _ => hr L o ds) rfl

end SavedRow

end Consensus.EpbsGoldilocks

end
