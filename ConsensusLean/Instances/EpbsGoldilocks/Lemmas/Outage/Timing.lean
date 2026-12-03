module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.ProtocolBlocks.Lemmas.Outage.Window
import ConsensusLean.ProtocolBlocks.Lemmas.Outage.GateSlot
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith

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

/-- Shortening the pre-service interval restricts the recipient deadlines, not
the times of the later consuming calls. -/
theorem preService_mono {c b : Time} (h : ACServiceBefore r b) (hc : c ≤ b) :
    ACServiceBefore r c where
  deltaF := h.deltaF
  message x i m hx hm hi y j q e ℓ hy he hℓ hb hj :=
    h.message x i m hx hm hi y j q e ℓ hy he hℓ (hb.trans hc) hj
  relay x i B hx hB hi y j q hy hq hb hj ha :=
    h.relay x i B hx hB hi y j q hy hq (hb.trans hc) hj ha

/-- The native participation selector takes C1 at the voting phase, not at slot start. -/
theorem outage_selected_at_vote (s : Nat) :
    let t : Time := 4 * r.1.ΔAC * s + r.1.ΔAC
    (epbsProgress ep V).toExternal.selected r.1 (r.2.key, r.2.sel) t =
      (r.2.sel (.c1 s)).map r.2.key.toEmbedding := by
  dsimp only
  let Δ := r.1.ΔAC
  have hΔ : 0 < Δ := r.1.ΔAC_pos
  have hlt : Δ < 4 * Δ := by linarith
  have hn : 4 * Δ ≠ 0 := (Int.mul_pos (by decide) hΔ).ne'
  have he : (4 * Δ * s + Δ) % (4 * Δ) = Δ := by
    rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hΔ.le hlt]
  have hd : (4 * Δ * s + Δ) / (4 * Δ) = s := by
    rw [Int.mul_add_ediv_left _ _ hn, Int.ediv_eq_zero_of_lt hΔ.le hlt, add_zero]
  change (Model.sysExternal epbsSchema (epbsFamily ep) V).selected r.1 (r.2.key, r.2.sel) _ = _
  simp only [Model.sysExternal]
  have hrole : (Model.protoOf (epbsFamily ep) r.1).participationRole (4 * r.1.ΔAC * s + r.1.ΔAC) =
      some (.c1 s) := by
    change (if (4 * Δ * s + Δ) % (4 * Δ) = Δ then
      some (Role.c1 ((4 * Δ * s + Δ) / (4 * Δ)).toNat) else none) = _
    simp only [he, ite_true, hd, Int.toNat_natCast]
    rfl
  rw [hrole]

/-- Observe at the window end but count the actual C1 seats at their earlier vote time.
Opponents include both faults through the window end and awake honest non-holders. -/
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
    (O ∩ K).card < (R ∩ K).card := by
  classical
  dsimp only at hvote ⊢
  let Δ := r.1.ΔAC
  let η := (12 * (ep.k : Time) + 7) * Δ
  let c := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
  let u : Time := 4 * Δ * s + Δ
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
    exact (outage_selected_at_vote (r := r) s).symm ▸ hne')
  change (if η ≤ 0 then _ else _) at hcount'
  dsimp only at hcount'
  have hK : (epbsProgress ep V).toExternal.selected ((epbsSystem ep V).pt r).env
      ((epbsProgress ep V).toExternal.ext r) u = _ := outage_selected_at_vote (r := r) s
  rw [ite_eq_right hη.not_ge, hsel, hK] at hcount'
  change ((epbsContract ep).params.θ * _ < _) at hcount'
  have hη_eq' : ((epbsContract ep).params.η : Time) * ((epbsSystem ep V).pt r).env.ΔAC = η := hη_eq
  rw [show (epbsContract ep).params.θ = 1 / 2 from rfl, hη_eq'] at hcount'
  exact EnvPoint.opponents_inter_lt_of_retain _ (show z ≤ r.2.point.lookAhead (5 * Δ) z from
    le_min (le_add_of_nonneg_right (by positivity)) hz) hcount'

/-- An FG-size quorum contains a signer honest at the observation time. Use the
population bound, not the C1 bound: FG rows need not belong to a C1 committee. -/
theorem outage_fg_quorum_honest (h : OutagePolicy r T b₀ b₁) {t : Time}
    (ht : 0 ≤ t) (horizon : t ≤ r.2.horizon) (Q : Finset (Fin (Fintype.card V)))
    (hQ : (2 * Fintype.card V + 2) / 3 ≤ Q.card) :
    ∃ v ∈ Q, r.2.point.HonestAt (r.2.key v) t := by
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
  by_contra! hbad
  have hsub : Q.map r.2.key.toEmbedding ⊆ p.faultyAt t := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact Classical.not_not.mp (hbad v hv)
  have hbound := Finset.card_le_card hsub
  rw [Finset.card_map] at hbound
  omega

end Consensus.EpbsGoldilocks

end
