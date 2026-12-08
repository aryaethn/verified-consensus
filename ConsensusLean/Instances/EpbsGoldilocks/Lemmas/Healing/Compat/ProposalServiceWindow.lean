module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- **Service window for an honest proposer.** With Healthy from no later than the previous
slot start `w`, take the admission cutoff `T₀ = w + Δ` (an upper bound, not an admission stamp).
Then the proposer is awake through the sampling deadline `max w (T₀ + Δ) + Δ = w + 3Δ`,
strictly before the proposal. This cutoff also covers GST and all proposer restarts. -/
theorem proposal_service_window (hv : (epbsSystem ep V).Valid r) {g : Time}
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hg : g ≤ slotStart r (C.slot - 1)) :
    let w := slotStart r (C.slot - 1)
    let T₀ := w + r.1.ΔAC
    let d := max w (T₀ + r.1.ΔAC) + r.1.ΔAC
    0 ≤ w ∧ g ≤ T₀ ∧ d < slotStart r C.slot ∧ d ≤ r.2.horizon ∧
      r.2.point.HonestAt (r.2.key C.proposer) d ∧
      r.2.point.AwakeOnClosed (r.2.key C.proposer) w d ∧
      ∀ k, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ T₀ := by
  intro w T₀ d
  have hΔ : (0 : Time) < r.1.ΔAC := r.1.ΔAC_pos
  have hw : 0 ≤ w := Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
  have hg' : max g 0 ≤ w := max_le hg hw
  have hwT : w ≤ T₀ + r.1.ΔAC := by dsimp [T₀]; linarith only [hΔ]
  have hstep : slotStart r C.slot = w + 4 * r.1.ΔAC := by
    have hs : C.slot = (C.slot - 1) + 1 := by omega
    conv_lhs => rw [hs]
    simp [slotStart, w, Int.mul_add]
  have hd : d < slotStart r C.slot := by
    dsimp [d, T₀] at hwT ⊢
    rw [max_eq_right hwT, hstep]
    linarith only [hΔ]
  have ht : evtTime r i = slotStart r C.slot := evtTime_of hC.1
  have hiH : evtTime r i ≤ r.2.horizon :=
    ht.trans_le (hv.in_horizon _ (List.mem_of_getElem? hC.1)).2
  have hdi : d ≤ evtTime r i := ht ▸ hd.le
  have hdH := hdi.trans hiH
  have hw₀ : w ≤ T₀ := by dsimp [T₀]; linarith only [hΔ]
  refine ⟨hw, (le_max_left g 0).trans (hg'.trans hw₀), hd, hdH,
    fun hf => hy (r.2.faultyAt_mono hdi hf), ?_, ?_⟩
  · intro t hwt htd
    exact hh.2.1.2 _ t (hg'.trans hwt) (htd.trans hdH)
      (fun hf => hy (r.2.faultyAt_mono (htd.trans hdi) hf))
  · intro k hk
    obtain ⟨t, hkt⟩ := restart_event hv hk
    rw [evtTime_of hkt]
    exact (restart_event_le_gst_of_healthy hv hh (List.mem_of_getElem? hkt)).trans (hg'.trans hw₀)

/-- **A recovered drain covers the previous slot start.** This is the GST bound for
`proposal_service_window`; the service premise is for the same `g` as the drain. -/
theorem recoveredDrained_service_gst {s : Nat} {z : Time} (hs : 0 < s)
    (h : RecoveredDrained ep r s z) :
    ∃ g a, DrainedAt ep r g a s z ∧ g ≤ slotStart r (s - 1) := by
  obtain ⟨g, a, hD, hrec⟩ := h
  have hΔ : (0 : Time) < r.1.ΔAC := r.1.ΔAC_pos
  have hw : 0 ≤ slotStart r (s - 1) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
  have hstep : slotStart r s = slotStart r (s - 1) + 4 * r.1.ΔAC := by
    have hs' : s = (s - 1) + 1 := by omega
    conv_lhs => rw [hs']
    simp [slotStart, Int.mul_add]
  change max g 0 ≤ max 0 (slotStart r s - 19 * r.1.ΔAC - 1) at hrec
  have hle : slotStart r s - 19 * r.1.ΔAC - 1 ≤ slotStart r (s - 1) := by
    rw [hstep]
    linarith only [hΔ]
  exact ⟨g, a, hD, (le_max_left g 0).trans (hrec.trans (max_le hw hle))⟩

end Consensus.EpbsGoldilocks
