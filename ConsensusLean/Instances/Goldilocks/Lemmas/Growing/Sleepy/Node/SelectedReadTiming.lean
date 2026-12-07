module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedEventLaws
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedSourceCalls
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected read timing

Calendar calls are located by their actual offsets, not by a stock handler.
The latest view supplies a completed earlier tick and excludes later restarts.
-/

namespace Consensus.Goldilocks.Generic

open AC (ACParams Payload)

variable {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- Selected honest cut laws identify the AC projection at an observation. -/
theorem selected_read_ac_state
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    (tr.projAC.upTo t).state y i = (tr.state y i).ac := by
  have h := Compose.projAC_stateWith (hrun.upTo ht) hy i
  rwa [RunTrace.upTo_projAC, Trace.upTo_state tr y hi] at h

/-- A selected tick contains an actual AC tick at its own local offset. -/
theorem selected_tick_ac_call (hcal : Compose.TickCalendar labels)
    {y : Fin sp.n} {j : Nat} {t : Time}
    (hg : tr.TickAtWith labels y j t) :
    ∃ k, j ≤ k ∧ ∃ ell, tr.projAC.CallAt y k ell ∧ ell.call = .tick ∧ tr.time k = t := by
  obtain ⟨x, due, hg⟩ := hg
  have hm : false ∈ Compose.calendarCalls (labels y j t (.tick x due)) := by
    rw [Compose.tickCalendar_iff] at hcal
    rw [hcal y j t x due]
    simp
  obtain ⟨ell, hm, he⟩ := (Compose.calendarCalls_mem _ false).mp hm
  obtain ⟨off, ho, hoff⟩ := List.getElem_of_mem hm
  obtain ⟨hc, ht⟩ := Compose.group_cutWith hg
    (List.getElem?_eq_some_iff.mpr ⟨ho, hoff⟩)
  exact ⟨j + off, Nat.le_add_right _ _, ell, Compose.projAC_callAt.mpr hc, he, ht⟩

/-- Restarts of a joined reader precede the latest view's slot start. -/
theorem selected_read_restarts
    {y : Fin sp.n} {i L : Nat} {t : Time} (ht0 : 0 ≤ t)
    (hj : tr.JoinedAt y t)
    (hL : (L : Int) = (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2) :
    sp.ts L + 2 * sp.Δ ≤ t ∧
      ∀ r, tr.RestartAt y r → tr.time r ≤ t → tr.time r ≤ sp.ts L := by
  have hwin := (AC.latestView_snd_eq_iff sp ht0).mp hL.symm
  have hσ := (AC.ts_le_iff_le_slot sp ht0 (sp.slot t)).mpr le_rfl
  have hslot : (sp.slot t : Int) ≤ L + 1 := by
    by_contra hn
    have hm := mul_le_mul_of_nonneg_left (show (L : Int) + 2 ≤ sp.slot t by omega)
      (AC.four_delta_pos sp).le
    simp only [ACParams.ts] at hσ hwin
    nlinarith
  refine ⟨hwin.1, fun r hr hrt => ?_⟩
  obtain ⟨_, h⟩ := hj r hr hrt
  rw [sp.slotTime_eq] at h
  refine h.trans ?_
  simp only [ACParams.ts]
  have : ((sp.toParams.slotOf t - 1 : Nat) : Int) ≤ L := by
    simp only [ACParams.slot] at hslot
    omega
  exact mul_le_mul_of_nonneg_left this (by linarith [sp.toParams.hΔ])

/-- The latest slot's service tick exists, including when its time equals
the read time. Its cut need not precede the observation. -/
theorem selected_latest_tick_at_read
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (hcal : Compose.TickCalendar labels)
    {y : Fin sp.n} {i L : Nat} {t : Time} (ht0 : 0 ≤ t) (hy : y ∈ H t)
    (hw : tr.awake y t) (hj : tr.JoinedAt y t)
    (hL : (L : Int) = (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2) :
    ∃ k, ∃ ell, tr.projAC.CallAt y k ell ∧ ell.call = .tick ∧
      tr.time k = sp.ts L + 2 * sp.Δ := by
  have hΔ := sp.toParams.hΔ
  have h0 : 0 ≤ sp.ts L + 2 * sp.Δ := by simp only [ACParams.ts]; positivity
  have hle := (selected_read_restarts ht0 hj hL).1
  have haw : tr.awake y (sp.ts L + 2 * sp.Δ) := by
    rcases hle.lt_or_eq with hlt | heq
    · by_contra hn
      obtain ⟨r, hr, hrt, hrt'⟩ := hrun.restart_at_wake y _ _ hy h0 hlt hn hw
      have hb := (selected_read_restarts ht0 hj hL).2 r hr hrt'
      linarith
    · rwa [heq]
  obtain ⟨j, hg⟩ := hrun.tick_of_awake y _ (hrun.antitone hle hy) h0
    (Dvd.intro (4 * (L : Int) + 2) (by simp only [ACParams.ts]; ring)) haw
  obtain ⟨k, _, ell, hc, he, ht⟩ := selected_tick_ac_call hcal hg
  exact ⟨k, ell, hc, he, ht⟩

/-- Before a read strictly after the latest slot's service point, its AC tick
has really executed. No stock event offset is used. -/
theorem selected_latest_tick_before_read
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (hcal : Compose.TickCalendar labels)
    {y : Fin sp.n} {i L : Nat} {t : Time} (ht0 : 0 ≤ t) (hy : y ∈ H t)
    (hti : t ≤ tr.time i) (hw : tr.awake y t) (hj : tr.JoinedAt y t)
    (hL : (L : Int) = (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2)
    (hlt : sp.ts L + 2 * sp.Δ < t) :
    ∃ k < i, ∃ ell, tr.projAC.CallAt y k ell ∧ ell.call = .tick ∧
      tr.time k = sp.ts L + 2 * sp.Δ := by
  obtain ⟨k, ell, hc, he, ht⟩ := selected_latest_tick_at_read hrun hcal ht0 hy hw hj hL
  refine ⟨k, ?_, ell, hc, he, ht⟩
  by_contra hn
  have hm := hrun.time_mono (Nat.le_of_not_gt hn)
  rw [ht] at hm
  linarith

/-- A first-call native tick handles the equal-time boundary: if the service
call is later than the observation, the reader's whole state is unchanged. -/
theorem selected_read_service_call
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (hcal : Compose.TickCalendar labels)
    {y : Fin sp.n} {i L : Nat} {t : Time} (ht0 : 0 ≤ t) (hy : y ∈ H t)
    (hle : ∀ q < i, tr.time q ≤ t) (hti : t ≤ tr.time i)
    (hw : tr.awake y t) (hj : tr.JoinedAt y t)
    (hL : (L : Int) = (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2)
    (hfirst : ∀ j, tr.TickAtWith labels y j t →
      (∃ ell, tr.projAC.CallAt y j ell ∧ ell.call = .tick ∧ tr.time j = t) ∧
      ∀ q < j, tr.time q = t → ¬ tr.IsCall y q) :
    ∃ k ell, tr.projAC.CallAt y k ell ∧ ell.call = .tick ∧
      tr.time k = sp.ts L + 2 * sp.Δ ∧
      (k ≤ i ∨ tr.state y k = tr.state y i) ∧
      (∀ q < k, tr.time q ≤ t) := by
  have hT := (selected_read_restarts ht0 hj hL).1
  rcases hT.lt_or_eq with hlt | heq
  · obtain ⟨k, hki, ell, hc, he, ht⟩ :=
      selected_latest_tick_before_read hrun hcal ht0 hy hti hw hj hL hlt
    exact ⟨k, ell, hc, he, ht, Or.inl hki.le, fun q hq => hle q (hq.trans hki)⟩
  · obtain ⟨j, hg⟩ := hrun.tick_of_awake y t hy ht0
      (by
        rw [← heq]
        exact Dvd.intro (4 * (L : Int) + 2) (by simp only [ACParams.ts]; ring)) hw
    obtain ⟨⟨ell, hc, he, ht⟩, hn⟩ := hfirst j hg
    refine ⟨j, ell, hc, he, ht.trans heq.symm, ?_,
      fun q hq => (hrun.time_mono hq.le).trans ht.le⟩
    by_cases hji : j ≤ i
    · exact Or.inl hji
    · right
      have hij : i ≤ j := by omega
      have hs : ∀ m, i ≤ m → m ≤ j → tr.state y m = tr.state y i := by
        intro m him
        induction m, him using Nat.le_induction with
        | base => exact fun _ => rfl
        | succ m him ih =>
          intro hmj
          rw [tr.state_succ_of_not fun c hcc => ?_, ih (by omega)]
          apply hn m (by omega)
          · exact le_antisymm ((hrun.time_mono (by omega : m ≤ j)).trans ht.le)
              (hti.trans (hrun.time_mono him))
          · exact ⟨c, hcc⟩
      exact hs j hij le_rfl

end Consensus.Goldilocks.Generic

end
