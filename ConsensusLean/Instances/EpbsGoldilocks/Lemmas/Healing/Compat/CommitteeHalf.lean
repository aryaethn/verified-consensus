module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Lemmas.Tactic.Linarith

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

end Consensus.EpbsGoldilocks

end
