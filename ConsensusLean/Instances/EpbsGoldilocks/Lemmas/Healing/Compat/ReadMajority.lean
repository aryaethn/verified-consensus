module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.RegularSupport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkViews
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # An honest regular read counts an honest majority of its participants

`HonestReadMajority` in a drained run. Each seat of slot `s`'s HEAD committee honest at the
horizon casts a slot-`s` HEAD; an honest regular read of slot `s` holds and supports it
(`regular_read_supports_honest_cast`), and holds no other ballot of that seat, since every held
ballot of an honest signer was emitted (`pool_ballot_emitted`) and honest seats emit once per
slot (`honestEmitsOnce_of_run`). Every participant is a seat (`seated_atCut`), and fewer than half
of the seats are faulty by the horizon (`seatHonestMajority_of_healthy`), so the honest seats are
more than half of the participants (stock: Goldilocks/Lemmas/Growing/Healing/Clean/
ResetSuppliers.lean, `honest_votes_carry_reset_at`). -/

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **`HonestReadMajority` from the honest seats' casts** in a drained run: given that every
seat of slot `s`'s HEAD committee honest at the horizon emits a slot-`s` HEAD, whenever
`g ≤ ts(s-1)` and the freeze `ts(s) + 3Δ` is within `z`. -/
theorem honestReadMajority_of_casts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z)
    (hcast : ∀ s, 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z → ∀ k ∈ r.2.sel (.c1 s),
        r.2.point.HonestAt (r.2.key k) r.2.horizon →
        ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s) :
    HonestReadMajority r g z := by
  classical
  refine honestReadMajority_iff.mpr fun v i q s hi hvh hq hk hs hs1 hg hdz hFB hShape => ?_
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hnet : NetService r g z := hD.2.2.2.1.1
  have hzH : z ≤ r.2.horizon := hD.2.2.2.2.2
  have hss : (4 * r.1.ΔAC * (s - 1 : Nat) : Time) ≤ 4 * r.1.ΔAC * s :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le s 1) (by linarith)
  have hgs : g ≤ 4 * r.1.ΔAC * s := hg.trans hss
  -- the read: at `ts(s) + 6Δ`, its held ballots pooled after the event
  obtain ⟨-, -, -, hqt, A, hR, -, hAU, -, -⟩ := regular_event hv v hq hk
  obtain ⟨htime, -, -, -, hheldP, -⟩ := AC.regTally_iff.mp hR
  rw [hs] at htime
  have hS6 : (4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC : Time) =
      4 * r.1.ΔAC * s + 6 * r.1.ΔAC := by push_cast; ring
  have hqt' : 4 * r.1.ΔAC * s + 6 * r.1.ΔAC ≤ r.2.cutTime (i + 1) := by
    have h : q.time ≤ evtTime r i := hqt
    have h' : q.time = 4 * r.1.ΔAC * s + 6 * r.1.ΔAC := htime.trans hS6
    change _ ≤ evtTime r i
    linarith
  have pooled : ∀ b ∈ q.heads.held,
      ∃ w, (b, w) ∈ (Reads.atCut r v (i + 1)).node.ac.heads ∧ b.slot = s := by
    intro b hb
    obtain ⟨w, hw, hbs⟩ := hheldP b hb
    exact ⟨w, hAU _ hw, hbs.trans hs⟩
  have hcutH : r.2.cutTime (i + 1) ≤ r.2.horizon := by
    change evtTime r i ≤ _
    rw [evtTime_of (List.getElem?_eq_getElem hi)]
    exact (hv.in_horizon _ (List.getElem_mem hi)).2
  -- each honest seat holds exactly one held, supported, honestly emitted ballot
  let H := (r.2.sel (.c1 s)).filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  have seat : ∀ k ∈ H, ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
      (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧ ∃ j ≤ i, EmittedAt r a j := by
    intro k hkH
    obtain ⟨hkS, hkh⟩ := Finset.mem_filter.mp hkH
    obtain ⟨a, j, ha, hak, has⟩ := hcast s hs1 hg hdz k hkS hkh
    obtain ⟨q₁, hq₁, he₁, hh₁⟩ := emittedAt_iff.mp ha
    have uniq : ∀ a' ∈ q.heads.held, a'.signer = k → a' = a := by
      intro a' ha' hk'
      obtain ⟨w, hw, hs'⟩ := pooled a' ha'
      obtain ⟨j', -, he'⟩ := pool_ballot_emitted hv (i := i + 1) hi hw (by
        rw [hk']; exact fun hf => hkh (r.2.point.faultyAt_mono hcutH hf))
      exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a' a j' j he' ha
        (hk'.trans hak.symm) (hs'.trans has.symm)
    have hjle : j ≤ i := by
      by_contra hn
      have hjl := emittedAt_lt_length hv ha
      have h1 := cutTime_le hv (show i + 1 ≤ j + 1 by omega) (by omega)
      have h2 := (emittedAt_time hv ha).2
      rw [has] at h2
      linarith
    rcases regular_read_supports_honest_cast hv hnc hnet hq₁ he₁ hh₁ has hgs hq hk hs hvh hdz
        (fun B hB hBr => hFB a j ha has B hB hBr) (fun B hB hBr => hShape a j ha has B hB hBr)
      with ⟨hh, hsu⟩ | ⟨a₁, h₁, a₂, h₂, h12, -, -, hs1', hs2', -, -⟩
    · exact ⟨a, hh, hak, has, hsu, uniq, j, hjle, ha⟩
    · exact absurd ((uniq a₁ h₁ (hs1'.trans hak)).trans (uniq a₂ h₂ (hs2'.trans hak)).symm) h12
  refine ⟨H, fun k hk => ?_, ?_, seat⟩
  · obtain ⟨a, ha, hak, -⟩ := seat k hk
    exact Finset.mem_image.mpr ⟨a, ha, hak⟩
  -- participants are seats, fewer than half of them faulty
  have hsub : q.heads.participants ⊆ r.2.sel (.c1 s) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨w, hw, hbs⟩ := pooled b hb
    exact hbs ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv v (i + 1))).2 _ hw
  have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hcard]; exact lt_min (Fintype.card_pos_iff.mpr ⟨v⟩) ep.headSeats_pos)
  have hSM := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hD.2.2.1 (s := s)
    (max_le (by linarith) (by positivity)) (by linarith)) hne
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := r.2.sel (.c1 s)) (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hle := Finset.card_le_card hsub
  change q.heads.participants.card < 2 * ((r.2.sel (.c1 s)).filter
    fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon).card
  omega

/-- **`HonestViewMajorityH` from the honest seats' casts** in a drained run, as
`honestReadMajority_of_casts`: each horizon-honest seat's cast is held and supported in the
walk's views (`voter_view_supports_honest_cast`), and every held name of the views counts in the
walk's pool (`AC.views_held_counts`), so it is pooled or one of a pooled pair of its signer, which
for an honest signer is its one emission. -/
theorem honestViewMajorityH_of_casts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z)
    (hcast : ∀ s, 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z → ∀ k ∈ r.2.sel (.c1 s),
        r.2.point.HonestAt (r.2.key k) r.2.horizon →
        ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s) :
    HonestViewMajorityH r g z := by
  classical
  refine honestViewMajorityH_iff.mpr fun v i q s hi hvh hq hk hs hs1 hg hdz hFB hShape => ?_
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hnet : NetService r g z := hD.2.2.2.1.1
  have hss : (4 * r.1.ΔAC * (s - 1 : Nat) : Time) ≤ 4 * r.1.ΔAC * s :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le s 1) (by linarith)
  have hgs : g ≤ 4 * r.1.ΔAC * s := hg.trans hss
  -- the walk: of slot `s + 1`, at most at the event's time, its pool kept after the event
  obtain ⟨-, -, -, hqt, W, hV, -, hWU, -, -⟩ := voter_event hv v hq hk
  obtain ⟨hheads, hslq, -⟩ := AC.voterTally_iff.mp hV
  have hsl : (params (Reads.atCut r v i)).slot q.time = s + 1 := by omega
  have h0 : 0 ≤ q.time := by
    by_contra hn
    have h' : (params (Reads.atCut r v i)).slot q.time = 0 := by
      change Nat.findGreatest
        (fun x => (params (Reads.atCut r v i)).toParams.slotTime x ≤ q.time) q.time.toNat = 0
      rw [Int.toNat_eq_zero.mpr (le_of_lt (not_le.mp hn))]; rfl
    omega
  have hts : 4 * r.1.ΔAC * (s + 1 : Nat) ≤ q.time :=
    (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r v i)) h0 ((s + 1 : Nat) : Int)).mpr
      (by rw [hsl])
  have hS4 : (4 * r.1.ΔAC * (s + 1 : Nat) : Time) = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    push_cast; ring
  have hqt' : 4 * r.1.ΔAC * s + 4 * r.1.ΔAC ≤ r.2.cutTime (i + 1) := by
    have h : q.time ≤ evtTime r i := hqt
    change _ ≤ evtTime r i
    linarith
  have hcutH : r.2.cutTime (i + 1) ≤ r.2.horizon := by
    change evtTime r i ≤ _
    rw [evtTime_of (List.getElem?_eq_getElem hi)]
    exact (hv.in_horizon _ (List.getElem_mem hi)).2
  -- every held name counts in the walk's pool, kept after the event
  have counts : ∀ b ∈ q.heads.held, b.slot = s ∧
      ((∃ w, (b, w) ∈ (Reads.atCut r v (i + 1)).node.ac.heads) ∨
        ∃ b₁ b₂ : HeadVote (Fintype.card V), b₁ ≠ b₂ ∧ b₁.slot = b.slot ∧ b₂.slot = b.slot ∧
          b₁.signer = b.signer ∧ b₂.signer = b.signer ∧
          (∃ w, (b₁, w) ∈ (Reads.atCut r v (i + 1)).node.ac.heads) ∧
          ∃ w, (b₂, w) ∈ (Reads.atCut r v (i + 1)).node.ac.heads) := by
    intro b hb
    rw [hheads] at hb
    obtain ⟨hbs, hc⟩ := AC.views_held_counts hb
    refine ⟨by omega, ?_⟩
    rcases hc with hc | ⟨b₁, h₁, b₂, h₂, h12, hs1', hs2', hg1, hg2⟩
    · obtain ⟨⟨_, w⟩, hw, rfl⟩ := List.mem_map.mp hc
      exact Or.inl ⟨w, hWU _ hw⟩
    · obtain ⟨⟨_, w₁⟩, hw₁, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨⟨_, w₂⟩, hw₂, rfl⟩ := List.mem_map.mp h₂
      exact Or.inr ⟨_, _, h12, hs1', hs2', hg1, hg2, ⟨w₁, hWU _ hw₁⟩, w₂, hWU _ hw₂⟩
  let H := (r.2.sel (.c1 s)).filter fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon
  have seat : ∀ k ∈ H, k ∈ r.2.sel (.c1 s) ∧ r.2.point.HonestAt (r.2.key k) r.2.horizon ∧
      ∃ a ∈ q.heads.held, a.signer = k ∧ a.slot = s ∧ a ∈ q.heads.support ∧
        (∀ a' ∈ q.heads.held, a'.signer = k → a' = a) ∧
        (∃ X ∈ q.frame.tree, X.root = a.target.root) ∧ ∃ j < i, EmittedAt r a j := by
    intro k hkH
    obtain ⟨hkS, hkh⟩ := Finset.mem_filter.mp hkH
    obtain ⟨a, j, ha, hak, has⟩ := hcast s hs1 hg hdz k hkS hkh
    have pooled : ∀ c : HeadVote (Fintype.card V), c.signer = k → c.slot = s →
        ∀ w, (c, w) ∈ (Reads.atCut r v (i + 1)).node.ac.heads → c = a := by
      intro c hcs hcl w hw
      obtain ⟨j', -, he'⟩ := pool_ballot_emitted hv (i := i + 1) hi hw (by
        rw [hcs]; exact fun hf => hkh (r.2.point.faultyAt_mono hcutH hf))
      exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) c a j' j he' ha
        (hcs.trans hak.symm) (hcl.trans has.symm)
    have uniq : ∀ a' ∈ q.heads.held, a'.signer = k → a' = a := by
      intro a' ha' hk'
      obtain ⟨hs', hc⟩ := counts a' ha'
      rcases hc with ⟨w, hw⟩ | ⟨b₁, b₂, h12, hs1', hs2', hg1, hg2, ⟨w₁, hw₁⟩, w₂, hw₂⟩
      · exact pooled a' hk' hs' w hw
      · exact absurd ((pooled b₁ (hg1.trans hk') (hs1'.trans hs') w₁ hw₁).trans
          (pooled b₂ (hg2.trans hk') (hs2'.trans hs') w₂ hw₂).symm) h12
    have hjlt : j < i := by
      by_contra hn
      have hjl := emittedAt_lt_length hv ha
      have h1 := cutTime_le hv (show i + 1 ≤ j + 1 by omega) (by omega)
      have h2 := (emittedAt_time hv ha).2
      rw [has] at h2
      linarith
    obtain ⟨hh, hsu, hX⟩ := voter_view_supports_honest_cast hv hnc hnet ha (hak ▸ hkh) hs1 has
      hgs hq hk hs hvh hdz (fun B hB hBr => hFB a j ha has (hak ▸ hkh) B hB hBr)
      (fun B hB hBr => hShape a j ha has (hak ▸ hkh) B hB hBr)
    exact ⟨hkS, hkh, a, hh, hak, has, hsu, uniq, hX, j, hjlt, ha⟩
  have hsub : q.heads.participants ⊆ r.2.sel (.c1 s) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hbs, hc⟩ := counts b hb
    rcases hc with ⟨w, hw⟩ | ⟨b₁, -, -, hs1', -, hg1, -, ⟨w₁, hw₁⟩, -⟩
    · exact hbs ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv v (i + 1))).2 _ hw
    · rw [← hg1, ← hbs, ← hs1']
      exact (Compat.seated_iff.mp (Compat.seated_atCut hv v (i + 1))).2 _ hw₁
  have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hcard]; exact lt_min (Fintype.card_pos_iff.mpr ⟨v⟩) ep.headSeats_pos)
  have hzH : z ≤ r.2.horizon := hD.2.2.2.2.2
  have hSM := seatHonestMajority_iff.mp (seatHonestMajority_of_healthy hD.2.2.1 (s := s)
    (max_le (by linarith) (by positivity)) (by linarith)) hne
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := r.2.sel (.c1 s)) (fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon)
  have hle := Finset.card_le_card hsub
  refine ⟨H, fun k hk => ?_, ?_, ?_, seat⟩
  · obtain ⟨-, -, a, ha, hak, -⟩ := seat k hk
    exact Finset.mem_image.mpr ⟨a, ha, hak⟩
  · change q.heads.participants.card < 2 * ((r.2.sel (.c1 s)).filter
      fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon).card
    omega
  · change (r.2.sel (.c1 s)).card < 2 * ((r.2.sel (.c1 s)).filter
      fun k => r.2.point.HonestAt (r.2.key k) r.2.horizon).card
    omega

/-- `honestViewMajorityH_of_casts` for the target premises at every honest signer. -/
theorem honestViewMajority_of_casts (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z)
    (hcast : ∀ s, 1 ≤ s → g ≤ 4 * r.1.ΔAC * (s - 1 : Nat) →
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z → ∀ k ∈ r.2.sel (.c1 s),
        r.2.point.HonestAt (r.2.key k) r.2.horizon →
        ∃ a j, EmittedAt r a j ∧ a.signer = k ∧ a.slot = s) :
    HonestViewMajority r g z :=
  honestViewMajority_iff.mpr fun v i q s hi hvh hq hk hs hs1 hg hdz hFB hShape =>
    honestViewMajorityH_iff.mp (honestViewMajorityH_of_casts hv hnc hD hcast) v i q s hi hvh hq
      hk hs hs1 hg hdz (fun a j ha has _ => hFB a j ha has)
      (fun a j ha has _ => hShape a j ha has)

/-- **`HonestReadMajority` in a drained run**: `honestReadMajority_of_casts` with the honest
seats' casts from `honest_seat_casts` (Healthy's awake clause and `z ≤ horizon`). -/
theorem honestReadMajority_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) : HonestReadMajority r g z :=
  honestReadMajority_of_casts hv hnc hD (honest_seat_casts hv hD.2.2.2.2.2 hD.2.2.1.2.1.2)

/-- **`HonestViewMajority` in a drained run**: `honestViewMajority_of_casts` with the honest
seats' casts from `honest_seat_casts`. -/
theorem honestViewMajority_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) : HonestViewMajority r g z :=
  honestViewMajority_of_casts hv hnc hD (honest_seat_casts hv hD.2.2.2.2.2 hD.2.2.1.2.1.2)

/-- **`HonestViewMajorityH` in a drained run**: the target premises at horizon-honest signers
only. -/
theorem honestViewMajorityH_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) : HonestViewMajorityH r g z :=
  honestViewMajorityH_of_casts hv hnc hD (honest_seat_casts hv hD.2.2.2.2.2 hD.2.2.1.2.1.2)

end Consensus.EpbsGoldilocks

end
