module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Regime
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

@[expose] public section

/-! # Healthy kit: the FG drain of a kit run

`DrainedAt` (`Statements/Protocol.lean`) reads the run's component calls through `eventLog`.
`LogFacts hz` collects what the drain reads of that log for the run to `hz`, each fact local to
the time of its event: every networked message an honest node sends or admits is called or held
by every node by that time, every block it accepts or proposes is accepted by every node by then,
every attestation it signs is processed by every node by then, and no node restarts. From these,
`netService_of` gives `NetService` for every `z` (with no restart the deadline is the time plus
the delay, and events are sorted by time, so a witness at the time comes before the reader's
event), and `drainedAt_of` gives `DrainedAt` at GST `0` from the reset facts (`ResetFacts`). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

variable {hz : Nat}

/-- The log facts of the run to `hz`, each at the time of its event. -/
structure LogFacts (hz : Nat) : Prop where
  message : ∀ x i m, SendOrAdmitAt (RHof hz) x i m → ∀ y, ∃ k < (esOf hz).length,
    evtTime (RHof hz) k ≤ evtTime (RHof hz) i ∧
    (MsgCallAt (RHof hz) y k m ∨ (epbsAC (Family.params (Reads.atCut (RHof hz) y k))).holdsMsg
      (Reads.atCut (RHof hz) y k).node.ac m)
  block : ∀ x i B, AcceptAt (RHof hz) x i B ∨ OwnBlockAt (RHof hz) x i B → ∀ y,
    ∃ k < (esOf hz).length, evtTime (RHof hz) k ≤ evtTime (RHof hz) i ∧ AcceptAt (RHof hz) y k B
  signed : ∀ x i a, SignAt (RHof hz) x i a → ∀ y, ∃ k < (esOf hz).length,
    evtTime (RHof hz) k ≤ evtTime (RHof hz) i ∧ ProcessAttAt (RHof hz) y k a
  noRestart : ∀ y k, ¬ RestartAt (RHof hz) y k

/-- The FG signatures of the reset: the first signature at height `h` is at `a`. -/
structure ResetFacts (hz : Nat) (h : Nat) (a : Time) : Prop where
  first : ∃ y k att, SignAt (RHof hz) y k att ∧ att.h = h ∧ evtTime (RHof hz) k = a
  least : ∀ y k att, SignAt (RHof hz) y k att → att.h = h → a ≤ evtTime (RHof hz) k

/-! ## Event times -/

theorem evtTime_eq (k : Nat) :
    evtTime (RHof hz) k = (((esOf hz)[k]?).map Event.time).getD 0 := by
  unfold evtTime Run.cutTime
  rw [show (RHof hz).2.events = esOf hz from rfl]
  dsimp only
  cases (esOf hz)[k]? <;> rfl

theorem evtTime_lt {k : Nat} (hk : k < (esOf hz).length) :
    evtTime (RHof hz) k = ((esOf hz)[k]'hk).time := by
  rw [evtTime_eq, List.getElem?_eq_getElem hk]; rfl

theorem evtTime_ge {k : Nat} (hk : (esOf hz).length ≤ k) : evtTime (RHof hz) k = 0 := by
  rw [evtTime_eq, List.getElem?_eq_none hk]; rfl

theorem evtTime_nonneg (h : HKOkOf hz) (k : Nat) : 0 ≤ evtTime (RHof hz) k := by
  by_cases hk : k < (esOf hz).length
  · rw [evtTime_lt hk]; exact (h.2.2.2.1.2.2.1 _ (List.getElem_mem hk)).1
  · rw [evtTime_ge (by omega)]

theorem evtTime_mono (h : HKOkOf hz) {k j : Nat} (hkj : k ≤ j) (hj : j < (esOf hz).length) :
    evtTime (RHof hz) k ≤ evtTime (RHof hz) j := by
  rw [evtTime_lt (lt_of_le_of_lt hkj hj), evtTime_lt hj]
  rcases Nat.lt_or_eq_of_le hkj with hlt | rfl
  · rcases List.pairwise_iff_getElem.1 h.2.2.2.1.1 k j (by omega) hj hlt with h' | ⟨h', -⟩
    · exact h'.le
    · exact h'.le
  · exact le_rfl

/-- A witness at the time of `i` comes before every event of a later time. -/
theorem le_of_time (h : HKOkOf hz) {k j : Nat} {τ : Time} (hk' : k < (esOf hz).length)
    (hk : evtTime (RHof hz) k ≤ τ) (hτ : τ < evtTime (RHof hz) j) : k ≤ j := by
  by_contra hkj
  have := evtTime_mono h (Nat.le_of_lt (Nat.lt_of_not_le hkj)) hk'
  exact absurd (lt_of_lt_of_le hτ (le_trans this hk)) (lt_irrefl _)

theorem lastRestart_none (hl : LogFacts hz) (y : VH) (k : Nat) :
    lastRestart (RHof hz) y k = none := by
  unfold lastRestart
  rw [List.filter_eq_nil_iff.2 (fun j _ => by simpa using hl.noRestart y j)]
  rfl

theorem deadline_eq (hl : LogFacts hz) (y : VH) (k : Nat) (τ δ : Time) :
    deadline (RHof hz) y k τ δ = τ + δ := by
  unfold deadline; rw [lastRestart_none hl]; rfl

/-! ## Service -/

theorem netService_of (h : HKOkOf hz) (hl : LogFacts hz) (z : Time) :
    NetService (RHof hz) 0 z := by
  have hτ : ∀ i, max (evtTime (RHof hz) i) 0 = evtTime (RHof hz) i :=
    fun i => max_eq_left (evtTime_nonneg h i)
  refine ⟨one_pos, ?_, ?_, ?_⟩
  · intro x i m _ hs y j _ hc _ hd
    rw [deadline_eq hl, hτ] at hd
    change evtTime (RHof hz) i + 1 ≤ _ at hd
    obtain ⟨k, hk, hkt, hm⟩ := hl.message x i m hs y
    refine ⟨k, le_of_time h hk hkt (Int.lt_iff_add_one_le.2 hd), hm, ?_⟩
    rw [deadline_eq hl, hτ]; exact Int.lt_add_one_iff.2 hkt
  · intro x i B _ hb y j _ hc _ hd _
    rw [deadline_eq hl, hτ] at hd
    change evtTime (RHof hz) i + 1 ≤ _ at hd
    obtain ⟨k, hk, hkt, ha⟩ := hl.block x i B hb y
    refine ⟨k, le_of_time h hk hkt (Int.lt_iff_add_one_le.2 hd), ha, ?_⟩
    rw [deadline_eq hl, hτ]; exact Int.lt_add_one_iff.2 hkt
  · intro x i a _ hs y j _ hc _ hd
    rw [deadline_eq hl, hτ] at hd
    change evtTime (RHof hz) i + 1 ≤ _ at hd
    obtain ⟨k, hk, hkt, ha⟩ := hl.signed x i a hs y
    refine ⟨k, le_of_time h hk hkt (Int.lt_iff_add_one_le.2 hd), ha, ?_⟩
    rw [deadline_eq hl, hτ]; exact Int.lt_add_one_iff.2 hkt

/-! ## The reset -/

theorem loc_fg (S : Sym) (rc : List (Family.ReleaseCheck N)) : (S.loc rc).node.fg = S.fg := rfl

theorem resetCut_zero : resetCut (RHof hz) 0 = 12 := rfl

/-- At GST `0` the reset height is the common `hmax` of the nodes at the end of `12`. -/
theorem resetHeight_eq (h : HKOkOf hz) (he : EndOkOf hz) (h12 : 12 < hz + 1) {H : Nat}
    (hH : ∀ v : VH, (worldH 12 v).S.fg.hmax = H) : resetHeight (RHof hz) 0 = H := by
  unfold resetHeight
  rw [resetCut_zero]
  have hc : ((epbsSystem epH VH).trace (RHof hz)).endCut 12 = cutH 12 := endCut_eq he h12
  have hset : {x | ∃ y, (RHof hz).2.point.HonestAt y 12 ∧ (Reads.atCut (RHof hz) y
      (((epbsSystem epH VH).trace (RHof hz)).endCut 12)).node.fg.hmax = x} = {H} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, -, hy⟩
      rw [hc, atCut_cutH h h12, loc_fg] at hy
      rw [← hy]; exact hH y
    · rintro rfl
      refine ⟨0, honest_H 0 12, ?_⟩
      rw [hc, atCut_cutH h h12, loc_fg]
      exact hH 0
  rw [hset, csSup_singleton]

theorem isReset_of (h : HKOkOf hz) (he : EndOkOf hz) (h12 : 12 < hz + 1) {H : Nat}
    (hH : ∀ v : VH, (worldH 12 v).S.fg.hmax = H) {a : Time} (hr : ResetFacts hz (H + 1) a) :
    IsReset (RHof hz) 0 a := by
  rw [IsReset, resetHeight_eq h he h12 hH]
  obtain ⟨y, k, att, hs, hh, ht⟩ := hr.first
  exact ⟨⟨y, k, att, honest_H _ _, hs, hh, ht⟩,
    fun y k att _ hs hh => hr.least y k att hs hh⟩

/-! ## The drain -/

theorem catchRun_zero (h : HKOkOf hz) (κ : Time) : CatchRun (RHof hz) 0 κ := by
  intro x i B _ _ hi
  have := evtTime_nonneg h i
  simp only [max_self] at hi
  exact absurd hi (not_lt.2 this)

/-- `DrainedAt` at GST `0` on the run to `hz`: from the log facts, the reset facts at `a`, a
snapshot event after `12`, and the slot bounds. -/
theorem drainedAt_of (h : HKOkOf hz) (he : EndOkOf hz) (hl : LogFacts hz) (h12 : 12 < hz + 1)
    {H : Nat} (hH : ∀ v : VH, (worldH 12 v).S.fg.hmax = H) {a : Time}
    (hr : ResetFacts hz (H + 1) a) {u : Nat} {z : Time}
    (hsnap : ∃ k < (esOf hz).length, 12 < evtTime (RHof hz) k ∧ evtTime (RHof hz) k ≤ z)
    (haz : a ≤ z) (hu1 : (0 : Time) ≤ 4 * (RHof hz).1.ΔAC * u - (RHof hz).1.ΔAC)
    (hdrain : drainTime epH (RHof hz) a ≤ u) (hzh : z ≤ hz) :
    DrainedAt epH (RHof hz) 0 a u z := by
  refine ⟨by decide, hu1, healthy_H h, ⟨netService_of h hl z, isReset_of h he h12 hH hr, haz,
    ?_, catchRun_zero h _, fun y k _ hk => absurd hk (hl.noRestart y k)⟩, hdrain, hzh⟩
  rw [resetCut_zero]; exact hsnap

/-! ## A positive GST

The run is synchronous from `0`, so it is Healthy from any GST, and the log facts give service and
catch-up from any GST: a block accepted before GST is accepted by every node by its time. -/

theorem healthy_Hg (h : HKOkOf hz) (g : Time) :
    (epbsSystem epH VH).Healthy (epbsProgress epH VH).toExternal (epbsContract epH) g
      (RHof hz) := by
  refine ⟨psync_H h g, ⟨?_, fun _ _ _ _ _ => rfl⟩, ?_, ?_⟩
  · change ((∅ : Finset VH).card : ℚ) < 1 / 3 * Fintype.card VH
    simp
  · change (1 : Time) ≤ ((4 * 2 - 6 : Nat) : Time) * 1; decide
  · intro t _ _ hK
    change (((∅ : Finset VH) ∩ _).card : ℚ) < 1 / 2 * _
    simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
    have := Finset.card_pos.2 hK
    positivity

theorem netService_of_g (h : HKOkOf hz) (hl : LogFacts hz) (g z : Time) :
    NetService (RHof hz) g z := by
  have hle : ∀ i k, evtTime (RHof hz) k ≤ evtTime (RHof hz) i →
      evtTime (RHof hz) k ≤ max (evtTime (RHof hz) i) g :=
    fun _ _ hk => le_trans hk (le_max_left _ _)
  refine ⟨one_pos, ?_, ?_, ?_⟩
  · intro x i m _ hs y j _ hc _ hd
    rw [deadline_eq hl] at hd
    change max (evtTime (RHof hz) i) g + 1 ≤ _ at hd
    obtain ⟨k, hk, hkt, hm⟩ := hl.message x i m hs y
    refine ⟨k, le_of_time h hk (hle i k hkt) (Int.lt_iff_add_one_le.2 hd), hm, ?_⟩
    rw [deadline_eq hl]; exact Int.lt_add_one_iff.2 (hle i k hkt)
  · intro x i B _ hb y j _ hc _ hd _
    rw [deadline_eq hl] at hd
    change max (evtTime (RHof hz) i) g + 1 ≤ _ at hd
    obtain ⟨k, hk, hkt, ha⟩ := hl.block x i B hb y
    refine ⟨k, le_of_time h hk (hle i k hkt) (Int.lt_iff_add_one_le.2 hd), ha, ?_⟩
    rw [deadline_eq hl]; exact Int.lt_add_one_iff.2 (hle i k hkt)
  · intro x i a _ hs y j _ hc _ hd
    rw [deadline_eq hl] at hd
    change max (evtTime (RHof hz) i) g + 1 ≤ _ at hd
    obtain ⟨k, hk, hkt, ha⟩ := hl.signed x i a hs y
    refine ⟨k, le_of_time h hk (hle i k hkt) (Int.lt_iff_add_one_le.2 hd), ha, ?_⟩
    rw [deadline_eq hl]; exact Int.lt_add_one_iff.2 (hle i k hkt)

/-- Catch-up from any GST: a block accepted before GST is accepted by every node by then. -/
theorem catchRun_of (h : HKOkOf hz) (hl : LogFacts hz) (g κ : Time) (hκ : 0 ≤ κ) :
    CatchRun (RHof hz) g κ := by
  intro x i B _ hB hi y j _ hj _
  obtain ⟨k, hk, hkt, ha⟩ := hl.block x i B (Or.inl hB) y
  have hlt : evtTime (RHof hz) k < evtTime (RHof hz) j :=
    lt_of_lt_of_le (lt_of_le_of_lt hkt hi) (le_trans (le_add_of_nonneg_right hκ) hj.2.1)
  refine ⟨k, lt_of_le_of_ne (le_of_time h hk le_rfl hlt) ?_, ha⟩
  rintro rfl; exact lt_irrefl _ hlt

/-- The reset height at a GST whose reset cut is the end of time `c`. -/
theorem resetHeight_eq_of (h : HKOkOf hz) (he : EndOkOf hz) {g : Time} {c : Nat}
    (hcut : resetCut (RHof hz) g = (c : Time)) (hc : c < hz + 1) {H : Nat}
    (hH : ∀ v : VH, (worldH c v).S.fg.hmax = H) : resetHeight (RHof hz) g = H := by
  unfold resetHeight
  rw [hcut]
  have hc' : ((epbsSystem epH VH).trace (RHof hz)).endCut (c : Time) = cutH c := endCut_eq he hc
  have hset : {x | ∃ y, (RHof hz).2.point.HonestAt y (c : Time) ∧ (Reads.atCut (RHof hz) y
      (((epbsSystem epH VH).trace (RHof hz)).endCut (c : Time))).node.fg.hmax = x} = {H} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, -, hy⟩
      rw [hc', atCut_cutH h hc, loc_fg] at hy
      rw [← hy]; exact hH y
    · rintro rfl
      refine ⟨0, honest_H 0 _, ?_⟩
      rw [hc', atCut_cutH h hc, loc_fg]
      exact hH 0
  rw [hset, csSup_singleton]

/-- `DrainedAt` at a GST `g` whose reset cut is the end of time `c`. -/
theorem drainedAt_of_g (h : HKOkOf hz) (he : EndOkOf hz) (hl : LogFacts hz) {g : Time}
    {c : Nat} (hcut : resetCut (RHof hz) g = (c : Time)) (hc : c < hz + 1) {H : Nat}
    (hH : ∀ v : VH, (worldH c v).S.fg.hmax = H) {a : Time} (hr : ResetFacts hz (H + 1) a)
    {u : Nat} {z : Time}
    (hsnap : ∃ k < (esOf hz).length, (c : Time) < evtTime (RHof hz) k ∧ evtTime (RHof hz) k ≤ z)
    (haz : a ≤ z) (hu1 : g ≤ 4 * (RHof hz).1.ΔAC * u - (RHof hz).1.ΔAC)
    (hdrain : drainTime epH (RHof hz) a ≤ u) (hzh : z ≤ hz) :
    DrainedAt epH (RHof hz) g a u z := by
  have hreset : IsReset (RHof hz) g a := by
    rw [IsReset, resetHeight_eq_of h he hcut hc hH]
    obtain ⟨y, k, att, hs, hh, ht⟩ := hr.first
    exact ⟨⟨y, k, att, honest_H _ _, hs, hh, ht⟩,
      fun y k att _ hs hh => hr.least y k att hs hh⟩
  refine ⟨by decide, hu1, healthy_Hg h g, ⟨netService_of_g h hl g z, hreset, haz,
    ?_, catchRun_of h hl g _ (by change (0 : Time) ≤ 2 * 1; decide),
    fun y k _ hk => absurd hk (hl.noRestart y k)⟩,
    hdrain, hzh⟩
  rw [hcut]; exact hsnap

end Consensus.EpbsGoldilocks.Healthy

end
