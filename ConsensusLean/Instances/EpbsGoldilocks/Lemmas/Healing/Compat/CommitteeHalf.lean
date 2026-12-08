module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares

/-! # Fewer than half of each HEAD committee is faulty after the GST

`CommitteeHonestHalf r σ` from Healthy alone, for every `σ` whose slot starts at or after the GST.
The HEAD committee of slot `s` is the participation committee at every time of the slot
(`participationRole t = some (.c1 (slot t))`), in particular at the slot start `ts s`. So
Healthy's committee clause (`βK = 1/2`), applied at `ts s`, bounds the seats faulty by the
horizon for every slot that starts within the horizon. No horizon padding is needed:
`committeeHonestHalf_of_healthy` (JointRun.lean) observes the committee at `ts s + Δ` and so needs
`ts s + Δ ≤ horizon`. Stock Goldilocks states the committee bound directly
(Goldilocks/Statements, the `βK` clause of its healthy model). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- **Healthy bounds each HEAD committee at its slot start**: Healthy's committee clause at
`ts s` (where the participation committee is slot `s`'s HEAD committee) counts fewer than half
of its seats faulty by the horizon. -/
theorem seatHonestMajority_at_slotStart {g : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {s : Nat} (hg : max g 0 ≤ 4 * r.1.ΔAC * s)
    (hz : 4 * r.1.ΔAC * s ≤ r.2.horizon) : SeatHonestMajority r s := by
  rw [seatHonestMajority_iff]
  intro hne
  have hK := hH.2.2.2 (4 * r.1.ΔAC * s) hg hz
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hd : ((4 * r.1.ΔAC * s) / (4 * r.1.ΔAC)).toNat = s := by
    rw [Int.mul_ediv_cancel_left _ (by linarith)]
    simp
  have hsel : (epbsProgress ep V).selected ((epbsSystem ep V).pt r).env ((epbsProgress ep V).ext r)
      (4 * r.1.ΔAC * s) = (r.2.sel (.c1 s)).map r.2.key.toEmbedding := by
    change (Model.sysExternal epbsSchema (epbsFamily ep) V).selected r.1 (r.2.key, r.2.sel) _ = _
    simp only [Model.sysExternal]
    have hp : (Model.protoOf (epbsFamily ep) r.1).participationRole
        (4 * r.1.ΔAC * s) = some (Role.c1 s) := by
      change some (Role.c1 ((4 * r.1.ΔAC * s) / (4 * (Model.pubOf r.1).ΔAC)).toNat) = _
      rw [show (Model.pubOf r.1).ΔAC = r.1.ΔAC from rfl, hd]
    rw [hp]
  have hβ : (epbsContract ep).params.βK = 1 / 2 := rfl
  rw [hsel, hβ] at hK
  change (_ → ((r.2.point.faultyAt r.2.horizon ∩ _).card : ℚ) < _) at hK
  have hK := hK hne.map
  have hcard : (r.2.point.faultyAt r.2.horizon ∩ (r.2.sel (.c1 s)).map r.2.key.toEmbedding).card =
      ((r.2.sel (.c1 s)).filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_map, Finset.card_map]
    congr 1
    apply Finset.filter_congr
    intro k _
    simp [EnvPoint.HonestAt]
  rw [hcard, Finset.card_map] at hK
  have hK' : (2 : ℚ) * ((r.2.sel (.c1 s)).filter
      fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < (r.2.sel (.c1 s)).card := by
    linarith
  exact_mod_cast hK'

/-- **Fewer than half of each HEAD committee from the GST's slot on is faulty** (Healthy alone):
for `σ` with `g ≤ ts σ`, every slot `s ≥ σ` starting within the horizon has fewer than half of
its HEAD committee faulty by the horizon (`seatHonestMajority_at_slotStart`). -/
theorem committeeHonestHalf_of_healthy_gst (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    {g : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hg : g ≤ 4 * r.1.ΔAC * σ) : CommitteeHonestHalf r σ := by
  rw [committeeHonestHalf_iff]
  intro s hs hsh
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hcard : (r.2.sel (.c1 s)).card = min (Fintype.card V) ep.headSeats := by
    have h := (show r.2.ExecutionValid from hv).selValid (.c1 s)
    change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at h
    rw [h, min_comm]
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hcard]; exact lt_min Fintype.card_pos ep.headSeats_pos)
  have hσs : 4 * r.1.ΔAC * (σ : Int) ≤ 4 * r.1.ΔAC * s :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by linarith)
  have hs0 : (0 : Int) ≤ 4 * r.1.ΔAC * s := by positivity
  have hM := seatHonestMajority_iff.mp (seatHonestMajority_at_slotStart hH (s := s)
    (max_le (by linarith) hs0) hsh) hne
  rw [hcard] at hM
  exact hM

/-- **The reset's first height-`H + 1` signature is after the reset cut**: its signer is honest at
the cut, and a share signed by then is at most the reset height
(`signed_height_le_at_resetCut`). -/
theorem resetCut_lt_of_isReset {g a : Time} (h : IsReset r g a) : resetCut r g < a := by
  obtain ⟨⟨y, k, att, hy, hs, hh, hka⟩, -⟩ := h
  by_contra hle
  push Not at hle
  have hyc : r.2.point.HonestAt y (resetCut r g) :=
    fun hf => hy (r.2.point.faultyAt_mono (le_max_left _ _) hf)
  have := signed_height_le_at_resetCut hyc hs (hka ▸ hle)
  omega

/-- **A drained slot is `2k + 8` slots past the GST's slot** (stock: `clean_window_timing_at`,
Goldilocks/Lemmas/Growing/Healing/Clean/Timing.lean:25-28, from `cutZ_lt_reset_at`): the reset's
signature is after the reset cut `ts(slot(max g 0) + 3)` (`resetCut_lt_of_isReset`), and the
drain time is the signature's slot plus `2k + 5`. -/
theorem gstSlot_add_le_of_drained {g a : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g a u z) :
    ((max g 0) / (4 * r.1.ΔAC)).toNat + 2 * ep.k + 8 ≤ u := by
  obtain ⟨-, -, -, ⟨-, hR, -⟩, hdr, -⟩ := hD
  have hlt := resetCut_lt_of_isReset hR
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  set q := ((max g 0) / (4 * r.1.ΔAC)).toNat
  change 4 * r.1.ΔAC * ((q + 3 : Nat) : Time) < a at hlt
  have hq : q + 3 ≤ (a / (4 * r.1.ΔAC)).toNat := by
    have h1 : ((q + 3 : Nat) : Time) * (4 * r.1.ΔAC) ≤ a := by
      rw [mul_comm]; exact hlt.le
    have h2 : ((q + 3 : Nat) : Int) ≤ a / (4 * r.1.ΔAC) := (Int.le_ediv_iff_mul_le hL).mpr h1
    have h3 := Int.toNat_le_toNat h2
    rwa [Int.toNat_natCast] at h3
  have hdr' : (a / (4 * r.1.ΔAC)).toNat + 2 * ep.k + 5 ≤ u := hdr
  omega

/-- **`g` is before every slot from `u − k` on, for a drained slot `u`.** -/
theorem gst_le_of_drained {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z) :
    g ≤ 4 * r.1.ΔAC * ((u - ep.k : Nat) : Time) := by
  have h := gstSlot_add_le_of_drained hD
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  set q := ((max g 0) / (4 * r.1.ΔAC)).toNat
  have hq0 : 0 ≤ max g 0 / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right g 0) hL.le
  have hlt : max g 0 < 4 * r.1.ΔAC * ((q + 1 : Nat) : Time) := by
    have := Int.lt_ediv_add_one_mul_self (max g 0) hL
    push_cast
    rw [Int.toNat_of_nonneg hq0]
    linarith
  have hmono : (4 * r.1.ΔAC * ((q + 1 : Nat) : Time)) ≤ 4 * r.1.ΔAC * ((u - ep.k : Nat) : Time) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : q + 1 ≤ u - ep.k)) hL.le
  linarith [le_max_left g 0]

/-- **Fewer than half of each HEAD committee from slot `u − k` on is faulty, for a drained slot
`u`** (`gst_le_of_drained`, `committeeHonestHalf_of_healthy_gst`): the committee premise of
`fastLocksComparable_of_high(_carry)` at an honest proposal of slot `u`. -/
theorem committeeHonestHalf_of_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    {g a : Time} {u : Nat} {z : Time} (hD : DrainedAt ep r g a u z) :
    CommitteeHonestHalf r (u - ep.k) :=
  committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (gst_le_of_drained hD)

/-- `CommitteeHonestHalf` is inherited by later slots. -/
theorem CommitteeHonestHalf.mono {σ σ' : Nat} (h : CommitteeHonestHalf r σ) (hσ : σ ≤ σ') :
    CommitteeHonestHalf r σ' :=
  committeeHonestHalf_iff.mpr fun s hs hsh => committeeHonestHalf_iff.mp h s (hσ.trans hs) hsh

end Consensus.EpbsGoldilocks

end
