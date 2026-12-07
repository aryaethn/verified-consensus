module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.CommitteeFaults
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Selected committee counts after the reset

Bounded held geometry locates high-origin labels within the healthy committee
window. The actual selected tick calendar bounds honest restarts; healthy
participation then supplies the awake and joined committee majority, without
stock FG execution or an assumed finite-domain conclusion.
-/

public section

namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {horizon : Time} {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- The healthy committee fault bound applies at every bounded charge of a
high-origin label, including its writer cut and the horizon. -/
theorem selected_high_origin_committee_count_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {g : Time}
    (hcf : CommitteeFaultsUpTo (P := sp.toParams) βK cm H g horizon)
    (hβ : βK ≤ 1 / 2) (hpos : 0 < sp.committeeSize)
    (hsize : ∀ s, ((dictOfTime sp cm).committee s).ncard = sp.committeeSize)
    {x : Fin sp.n} {i j c : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x i j B) (hib : tr.time i ≤ horizon)
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    {d : Time} (hd0 : 0 ≤ d) (hdb : d ≤ horizon) :
    2 * ((dictOfTime sp cm).committee j ∩ (H d)ᶜ).ncard < sp.committeeSize := by
  have hcut := selected_origin_cutZ_le_label_geometry G S hrun hac hpos ho hib hz0 hzb hsnap
  obtain ⟨ell, D, CV, _, hfl, _⟩ := selected_highOrigin_raw_head_at G S hrun ho hib
  have hstart : sp.ts j ≤ tr.time i := by
    rcases hfl with ⟨ell, C, hu, _⟩ | ⟨ell, A, _, hslot, _⟩
    · have hΔ := sp.toParams.hΔ
      have ht : tr.time i = sp.ts j + 6 * sp.Δ := hu.2.2.1
      linarith
    · exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) (j : Int)).mpr
        (by rw [show sp.slot (tr.time i) = j from hslot])
  exact hcf.committee_cs2_at hβ hpos (hsize j)
    (by have := Healing.lt_cutZ sp g; linarith [sp.toParams.hΔ])
    (hstart.trans hib) hd0 hdb

/-- An honest restart follows no later than the slot after stabilization:
otherwise an actual earlier selected tick contradicts its preceding sleep. -/
theorem selected_restart_le_before
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (calendar : Compose.TickCalendar labels) {g b : Time}
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ b → tr.awake y t)
    {y : Fin sp.n} {k : Nat} (hy : y ∈ H (tr.time k)) (hk : tr.RestartAt y k)
    (hkb : tr.time k ≤ b) : tr.time k ≤ sp.ts (sp.slot (AC.gbar g) + 1 : Nat) := by
  by_contra hlt
  obtain ⟨w, _, hwk, hw, hprev⟩ := hrun.sleep_of_restart y k hy hk
  have hp₀ : AC.gbar g ≤ sp.ts (sp.slot (AC.gbar g) + 1 : Nat) := by
    have h := (AC.ts_le_iff_le_slot sp (AC.gbar_nonneg g)
      ((sp.slot (AC.gbar g) + 1 : Nat) : Int)).not.mpr (by push_cast; omega)
    exact (not_le.mp h).le
  by_cases hgu : AC.gbar g ≤ w
  · exact hw (hawake y w (hrun.antitone hwk.le hy) hgu (hwk.le.trans hkb))
  · have htk : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) < tr.time k := lt_of_not_ge hlt
    have hy' := hrun.antitone htk.le hy
    obtain ⟨j, x, due, hg⟩ := hrun.tick_of_awake y _ hy'
      ((AC.gbar_nonneg g).trans hp₀)
      ⟨4 * ((sp.slot (AC.gbar g) + 1 : Nat) : Int), by simp only [AC.ACParams.ts]; ring⟩
      (hawake y _ hy' hp₀ (htk.le.trans hkb))
    have hm : false ∈ Compose.calendarCalls
        (labels y j (sp.ts (sp.slot (AC.gbar g) + 1 : Nat)) (.tick x due)) := by
      rw [(Compose.tickCalendar_iff labels).mp calendar]
      simp
    obtain ⟨ell, hm, _⟩ := (Compose.calendarCalls_mem _ false).mp hm
    obtain ⟨o, ho, he⟩ := List.getElem_of_mem hm
    obtain ⟨hc, ht⟩ := Compose.group_cutWith hg (List.getElem?_eq_some_iff.mpr ⟨ho, he⟩)
    have hjk : j + o < k := by
      by_contra h
      have h := hrun.time_mono (not_lt.mp h)
      rw [ht] at h
      exact (not_le_of_gt htk) h
    have := hprev (j + o) hjk ⟨_, hc⟩
    exact hgu (by linarith)

/-- Healthy committee members are awake and joined after the reset cut, so
the strict half-fault bound yields the AC committee participation bound. -/
theorem selected_faultBoundK_of_awake
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (calendar : Compose.TickCalendar labels) {g b : Time}
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ b → tr.awake y t)
    {K : AC.CommitteeDict sp.n} {s : Nat}
    (hsize : (K.committee s).ncard = sp.committeeSize)
    {t d : Time} (ht : Healing.cutZ sp.toParams g ≤ t) (htd : t ≤ d) (hdb : d ≤ b)
    (hf : 2 * (K.committee s ∩ (H d)ᶜ).ncard < sp.committeeSize) :
    AC.FaultBoundK K s tr.projAC (H d) t := by
  have hgt : AC.gbar g ≤ t := by
    have := Healing.lt_cutZ sp g
    linarith [sp.toParams.hΔ]
  have ht0 : 0 ≤ t := (AC.gbar_nonneg g).trans hgt
  have hst : sp.slot (AC.gbar g) + 3 ≤ sp.slot t := by
    have h := (AC.ts_le_iff_le_slot sp ht0 ((sp.slot (AC.gbar g) + 3 : Nat) : Int)).mp
      ((Healing.cutZ_eq sp g) ▸ ht)
    exact_mod_cast h
  have hsub : K.committee s ∩ H d ⊆ K.committee s ∩
      {y | y ∈ H d ∧ tr.projAC.awake y t ∧ AC.JoinedAt tr.projAC y t} := by
    rintro z ⟨hzK, hzd⟩
    have hz := hrun.antitone htd hzd
    refine ⟨hzK, hzd, hawake z t hz hgt (htd.trans hdb), ?_⟩
    apply (Compose.projAC_joinedAt_iff hrun.time_nonneg z t).mp
    intro k hk hkt
    change 0 < sp.slot t ∧ tr.time k ≤ sp.toParams.slotTime (sp.slot t - 1)
    rw [sp.slotTime_eq]
    refine ⟨by omega, (selected_restart_le_before hrun calendar hawake
      (hrun.antitone hkt hz) hk (hkt.trans (htd.trans hdb))).trans ?_⟩
    exact (AC.ts_le_iff sp).mpr
      (by exact_mod_cast (show sp.slot (AC.gbar g) + 1 ≤ sp.slot t - 1 by omega))
  have hsplit : (K.committee s ∩ H d).ncard + (K.committee s ∩ (H d)ᶜ).ncard =
      sp.committeeSize := by
    rw [← hsize]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _)
  exact lt_of_lt_of_le (by omega) (Set.ncard_le_ncard hsub)

end Consensus.Goldilocks.Generic

end
