module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Groups
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks runs: the event order (F.5 (run)) and joining (F.4)

F.4: a node awake on `[max(0, t − c − 1), t]` with `c + 1 ≥ 8Δ` restarted, if ever by `t`, after
a sleep before that window; the window holds the public time `t_{slot(t)−1}`, where the node
ticks, so the restart (which follows the sleep with no call between) is not after it. -/

namespace Consensus.Goldilocks.Compose

open AC

/-- **F.5 (run).** -/
theorem event_order : EventOrder := by
  intro P A proposer dg H sg tr h
  refine ⟨fun i j hij => h.time_mono hij, h.phase_order, fun y hy j t x f ht k hk => ?_,
    h.block_unforgeable, fun y hy i a ha haH => ?_, h.msg_unforgeable, h.finite⟩
  · exact (ht.2.1 k hk).2.2.2.2
  · refine h.att_unforgeable y hy i a ?_ haH
    rcases ha with ha | ⟨B, hB, haB⟩
    · exact Or.inl ha
    · exact Or.inr ⟨B, ⟨true, hB⟩, haB⟩

/-- Joining uses only time order and the sleep and public-tick laws through `t`. -/
theorem ready_implies_joined_of_cuts {sp : ACParams} {A : NodeAC sp.toParams}
    {tr : RunTrace A} {y : Fin sp.n} {t c : Time}
    (hmono : Monotone tr.time)
    (hsleep : ∀ k, tr.RestartAt y k → tr.time k ≤ t →
      ∃ u : Time, 0 ≤ u ∧ u < tr.time k ∧ ¬ tr.awake y u ∧
        ∀ j < k, tr.IsCall y j → tr.time j < u)
    (htick : ∀ u, 0 ≤ u → u ≤ t → sp.toParams.IsPublic u → tr.awake y u →
      ∃ j, tr.IsCall y j ∧ tr.time j = u)
    (ht : 0 ≤ t) (hc : 8 * sp.Δ ≤ c + 1)
    (hawake : ∀ u : Time, max 0 (t - c - 1) ≤ u → u ≤ t → tr.awake y u) :
    tr.awake y t ∧ tr.JoinedAt y t := by
  have hΔ := sp.toParams.hΔ
  have hm : max 0 (t - c - 1) ≤ t := max_le ht (by linarith only [hc, hΔ])
  refine ⟨hawake t hm le_rfl, fun k hk hkt => ?_⟩
  obtain ⟨u, hu, huk, hs, hb⟩ := hsleep k hk hkt
  -- the sleep is before the window, so the window starts after `8Δ`
  have hum : u < max 0 (t - c - 1) := by
    by_contra hle
    exact hs (hawake u (not_lt.1 hle) (huk.le.trans hkt))
  have hmax : max 0 (t - c - 1) = t - c - 1 := max_eq_right (by
    rcases lt_max_iff.1 hum with hlt | hlt <;> linarith only [hu, hlt])
  rw [hmax] at hum
  have hsl : 2 ≤ sp.slot t := by
    have := (ts_le_iff_le_slot sp ht 2).1
      (by simp only [ACParams.ts]; linarith only [hum, hu, hc])
    exact_mod_cast this
  refine ⟨by change 0 < sp.slot t; omega, ?_⟩
  -- `t_{slot(t) − 1}` is a public time of the window, so the restart is not after it
  have hup : t < sp.ts ((sp.slot t : Int) + 1) := by
    by_contra hle
    have := (ts_le_iff_le_slot sp ht _).1 (not_lt.1 hle)
    omega
  have hS : sp.toParams.slotTime (sp.toParams.slotOf t - 1) =
      4 * sp.Δ * ((sp.slot t : Int) - 1) := by
    rw [sp.slotTime_eq]
    push_cast [show 1 ≤ sp.slot t by omega]
    rfl
  have hSt : sp.toParams.slotTime (sp.toParams.slotOf t - 1) ≤ t := by
    have := (ts_le_iff_le_slot sp ht ((sp.slot t : Int) - 1)).2 (by omega)
    rw [hS]; exact this
  have hSw : t - c - 1 < sp.toParams.slotTime (sp.toParams.slotOf t - 1) := by
    simp only [ACParams.ts] at hup
    rw [hS]
    change t - c - 1 < 4 * sp.toParams.Δ * ((sp.slot t : Int) - 1)
    change t < 4 * sp.toParams.Δ * ((sp.slot t : Int) + 1) at hup
    linarith only [hup, hc]
  by_contra hgt
  push Not at hgt
  obtain ⟨j, hjc, hjt⟩ := htick _ (hu.trans (hum.trans hSw).le) hSt
    (sp.toParams.slotTime_public _) (hawake _ (by rw [hmax]; exact hSw.le) hSt)
  have hjk : j < k := by
    by_contra hkj
    have := hmono (not_lt.1 hkj)
    linarith only [this, hjt, hgt]
  have := hb j hjk hjc
  exact (not_le_of_gt this) (hjt ▸ (hum.trans hSw).le)

/-- **F.4** from any AC starts `ini`: joining reads only the run's sleep, restart and tick laws. -/
theorem ready_implies_joined_of {sp : ACParams}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : GoldilocksRun proposer dg H tr ini) {y : Fin sp.n} (hy : y ∈ H) {t c : Time}
    (ht : 0 ≤ t) (hc : 8 * sp.Δ ≤ c + 1)
    (hawake : ∀ u : Time, max 0 (t - c - 1) ≤ u → u ≤ t → tr.awake y u) :
    tr.awake y t ∧ tr.JoinedAt y t := by
  have h := hrun.toLocalRun
  refine ready_implies_joined_of_cuts h.time_mono
    (fun k hk _ => h.sleep_of_restart y hy k hk) ?_ ht hc hawake
  intro u hu _ hpub hw
  obtain ⟨j, x, f, hj⟩ := h.tick_of_awake y hy u hu hpub hw
  exact ⟨j, group_call hj⟩

/-- **F.4.** -/
theorem ready_implies_joined : ReadyImpliesJoined :=
  fun _ _ _ _ _ hrun _ hy _ _ ht hc hawake => ready_implies_joined_of hrun hy ht hc hawake

end Consensus.Goldilocks.Compose

end
