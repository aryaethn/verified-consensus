module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedReader
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Gate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Order
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.OutageGateSlot
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing
open AC (ACParams Payload)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

private theorem ready_joined {y : Fin sp.n} {t c : Time}
    (hy : y ∈ H t) (ht : 0 ≤ t) (hc : 8 * sp.Δ ≤ c + 1)
    (hw : ∀ u, max 0 (t - c - 1) ≤ u → u ≤ t → tr.awake y u) :
    tr.awake y t ∧ tr.JoinedAt y t := by
  refine Compose.ready_implies_joined_of_cuts D.hrun.time_mono
    (fun k hk hkt => D.hrun.sleep_of_restart y k (D.hrun.antitone hkt hy) hk) ?_ ht hc hw
  intro u hu hut hpub hawake
  obtain ⟨j, x, due, hg⟩ := D.hrun.tick_of_awake y u (D.hrun.antitone hut hy) hu hpub hawake
  have hm : false ∈ Compose.calendarCalls (labels y j u (.tick x due)) := by
    rw [(Compose.tickCalendar_iff labels).mp D.calendar y j u x due]
    simp
  obtain ⟨ℓ, hm, -⟩ := (Compose.calendarCalls_mem _ false).mp hm
  obtain ⟨o, ho, he⟩ := List.getElem_of_mem hm
  obtain ⟨hc, ht⟩ := Compose.group_cutWith hg (List.getElem?_eq_some_iff.mpr ⟨ho, he⟩)
  exact ⟨j + o, ⟨_, hc⟩, ht⟩

private theorem joined_prestate {y : Fin sp.n} {i : Nat} {t : Time}
    (ht0 : 0 ≤ t) (hy : y ∈ H t) (hi : tr.time i ≤ t)
    (hj : AC.JoinedAt tr.projAC y t) :
    AC.joined sp ((tr.projAC.upTo t).state y i) t := by
  have hr := (D.acRun.upTo ht0).localRun
  have hb : ∀ k < i, tr.time k ≤ t := fun k hk => (D.hrun.time_mono hk.le).trans hi
  unfold AC.joined
  induction i with
  | zero =>
    change ((tr.projAC.upTo t).init y).restartTime ≤ _
    rw [hr.init y hy]
    obtain ⟨m, hm⟩ := (D.acRun.upTo ht0).vstart y
    rw [hm]
    exact bot_le
  | succ i ih =>
    have hi' : tr.time i ≤ t := hb i (Nat.lt_succ_self i)
    have ih := ih hi' (fun k hk => hb k (hk.trans (Nat.lt_succ_self i)))
    rw [Trace.state]
    split_ifs with hn
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.mp hn.2
      have hc : (tr.projAC.upTo t).CallAt y i ℓ := ⟨hn.1, hℓ⟩
      have he := hr.exec i ℓ hℓ (hn.1 ▸ hy)
      rw [hn.1] at he
      change (AC.goldilocksAC sp (List (FG.Att sp.n))).step y _ _ (tr.time i) _ = _ at he
      by_cases hR : ℓ.call = .restart
      · have hΦ := (AC.frameIn_of_callAt hr hy hc).1
        have hs := AC.restart_state sp _ y ((tr.projAC.upTo t).state y i) ℓ.frame
          (tr.time i) hΦ (D.hrun.time_nonneg i)
        rw [hR] at he
        change AC.acRestart sp y _ _ _ = _ at he
        have hs := hs.2.2.2.2.2.1
        rw [he] at hs
        rw [hs]
        exact WithBot.coe_le_coe.mpr (hj i (ACTrace.upTo_restartAt.mp ⟨ℓ, hc, hR⟩).2 hi')
      · have hkeep := AC.step_restartTime y ((tr.projAC.upTo t).state y i) ℓ.frame
          (tr.time i) ℓ.call hR
        rw [he] at hkeep
        rw [hkeep]
        exact ih
    · exact ih

/-- The restored gate before a strict read, using the selected event calendar. -/
theorem outage_reader_gate_at_with {b c t : Time} (hc : Regimes.catchUp sp ≤ c)
    (hrec : D.b₁ + 9 * sp.Δ ≤ t) {y : Fin sp.n} {j : Nat}
    (hR : Consensus.Goldilocks.Generic.ReadyReadPoint tr H b c y j t)
    (hstrict : t < tr.time j) : Nonempty (OutageReaderGate tr H D.b₁ y j t) := by
  have hΔ := sp.toParams.hΔ
  have ht0 : 0 ≤ t := hR.1.2.2.1
  have hy : y ∈ H t := hR.1.1
  have hcu : Regimes.catchUp sp = 18 * sp.Δ := rfl
  have hb₁ : 0 ≤ D.b₁ := by
    have hs : (0 : Time) ≤ sp.ts D.j₀ := by simp only [ACParams.ts]; positivity
    linarith [D.hj₀.1, D.hb₀]
  obtain ⟨s, hrestored, hgate, hnext⟩ := Obligations.outage_latest_gate sp hb₁ hrec
  obtain ⟨hslu, hle⟩ := Obligations.outage_gate_restarts sp hgate hnext
  set u := sp.ts s + 6 * sp.Δ with hu_def
  have hu : u = 4 * sp.Δ * s + 6 * sp.Δ := rfl
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hut : u ≤ t := by linarith
  have hyu : y ∈ H u := D.hrun.antitone hut hy
  have hpub : sp.toParams.IsPublic u := ⟨4 * s + 6, by rw [hu]; ring⟩
  have hwin : ∀ v, max 0 (u - (14 * sp.Δ - 1) - 1) ≤ v → v ≤ u → tr.awake y v := by
    intro v h₁ h₂
    exact hR.2 v (le_trans (max_le_max le_rfl (by rw [hcu] at hc; linarith)) h₁)
      (by linarith)
  obtain ⟨hyuw, hJu⟩ := ready_joined D hyu hu0 (by linarith) hwin
  obtain ⟨c₁, x, due, hg⟩ := D.hrun.tick_of_awake y u hyu hu0 hpub hyuw
  have hm : false ∈ Compose.calendarCalls (labels y c₁ u (.tick x due)) := by
    rw [(Compose.tickCalendar_iff labels).mp D.calendar y c₁ u x due]
    simp
  obtain ⟨ℓ, hm, hℓ⟩ := (Compose.calendarCalls_mem _ false).mp hm
  obtain ⟨o, ho, he⟩ := List.getElem_of_mem hm
  obtain ⟨hcall, htime⟩ := Compose.group_cutWith hg (List.getElem?_eq_some_iff.mpr ⟨ho, he⟩)
  have hJu' := (Compose.projAC_joinedAt_iff D.hrun.time_nonneg y u).mp hJu
  have hjoined := joined_prestate D hu0 hyu htime.le hJu'
  have hstate : (tr.projAC.upTo u).state y (c₁ + o) = tr.projAC.state y (c₁ + o) :=
    Trace.upTo_state _ y (fun k hk => (D.hrun.time_mono hk.le).trans htime.le)
  rw [hstate] at hjoined
  have hupd : AC.UpdateAt tr.projAC y (c₁ + o) s ℓ :=
    ⟨projAC_callAt.mpr hcall, hℓ, htime.trans hu_def, by
      change AC.joined sp _ (tr.time (c₁ + o))
      rw [htime]
      exact hjoined⟩
  have hcj : c₁ + o < j := by
    by_contra hh
    have := D.hrun.time_mono (show j ≤ c₁ + o by omega)
    linarith
  obtain ⟨-, hJt⟩ := ready_joined D hy ht0 (by rw [hcu] at hc; linarith) hR.2
  have hJt' := (Compose.projAC_joinedAt_iff D.hrun.time_nonneg y t).mp hJt
  have hrestarts : ∀ k, tr.projAC.RestartAt y k → tr.time k ≤ t → tr.time k ≤ sp.ts s :=
    fun k hk hkt => (hJu' k hk ((hJt' k hk hkt).trans hle)).trans_eq hslu
  have hview := Obligations.latestView_label_of_gate sp (tr.state y j).ac
    (Node.frame (tr.state y j)) hgate hnext
  exact ⟨⟨s, hrestored, hgate, hnext, c₁ + o, ℓ, hupd, hcj, hrestarts,
    ⟨hR.1.2.1, hstrict⟩, hview⟩⟩

end Consensus.Goldilocks.Compose.Growing

end
