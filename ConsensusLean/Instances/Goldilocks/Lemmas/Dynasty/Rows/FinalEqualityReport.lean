module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalFramePersistence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportCandidate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshUpdate
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeLockInterval
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportJoined
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportPlacement
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.SelectedReport
import ConsensusLean.Lemmas.Tactic.Linarith
public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- Selection at an actual update supplies the same signer's later report,
preserving native ancestry across the same-clock admission interval. -/
theorem final_report_after_update_transport (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {k u : Nat} {B : Blk Q.params}
    {ell : ACLabel (goldilocksNode Q.params)}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hu : AC.UpdateAt Q.trace.projAC y k u ell)
    (hsign : S.sign (Model.pubOf Q.run.1) y (Q.trace.time k) = true)
    (hvi : B ∈ ell.frame.viableTree ell.frame.tree)
    (hconf : AC.getConfirmation Q.params (Q.trace.projAC.state y k) ell.frame u = some B)
    (hfast : AC.fastSelect Q.params (Q.trace.projAC.state y k) ell.frame u B = some B)
    (hva : ell.frame.viableAncestor B = B)
    (hnv : ¬ AC.conflictsWithLock Q.params (Q.trace.projAC.state y k).locks
      ell.frame (Q.trace.time k) B)
    {af bf : Time} {m : Nat} {top : Prop} {J : Blk Q.params}
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) af bf m top J)
    (hbf : bf ≤ Q.deadline) (hlo : af ≤ Q.trace.time k) (hhi : Q.trace.time k ≤ bf)
    (hcut : Healing.cutZ Q.params.toParams Q.gst ≤ Q.trace.time k)
    (hmargin : AC.gbar Q.gst ≤ Q.params.ts u)
    (hhead : B ∈ ell.frame.viableHeads) :
    ∃ j R, Q.run.2.key y ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time j)) ∧
      Generic.ReportAt Q.trace y j R ∧
      Q.trace.time j = Q.trace.time k ∧
      Anc (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R := by
  have hac := projectedTrace_acRun S (fun n => (cfg.policies M n).toFGPolicy)
    Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨j, next, hkj, hc, hcall, ht, _⟩ :=
    Simulation.projectedTrace_report_after_update S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid hu hsign
  have hjhi : Q.trace.time j ≤ bf := ht ▸ hhi
  obtain ⟨e, he, hl⟩ := Healing.Growing.fresh_fast_lock_of_selection_atWith
    hac hy hu hvi.1 hconf hnv hfast hva
  rw [← Trace.state_succ_of_call Q.trace.projAC hu.1] at hl
  have hj : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) := ht ▸ hy
  have hslot : Q.params.slot (Q.trace.time k) = u + 1 := by
    have hku : Q.trace.time k = Q.params.ts u + 6 * Q.params.Δ := hu.2.2.1
    rw [hku]
    apply AC.slot_of_mem Q.params (u + 1)
    all_goals simp only [AC.ACParams.ts]; push_cast; linarith [Q.params.toParams.hΔ]
  have htime : ∀ q, k ≤ q → q ≤ j → Q.trace.time q = Q.trace.time k := by
    intro q hkq hqj
    exact le_antisymm ((hac.localRun.time_mono hqj).trans ht.le)
      (hac.localRun.time_mono hkq)
  have hkeep (q : Nat) (hkq : k < q) (hqj : q < j)
      (c) (hcq : Q.trace.projAC.CallAt y q c) :=
    final_viable_head_persists Q win hbf
      (fun hf => hj (Q.run.2.faultyAt_mono (hac.localRun.time_mono hqj.le) hf))
      hkq.le hlo ((hac.localRun.time_mono hqj.le).trans hjhi) hu.1 hcq hhead
  obtain ⟨hread, hreadva⟩ := final_viable_head_persists Q win hbf hj hkj.le hlo hjhi
    hu.1 hc hhead
  have kept := Simulation.projectedTrace_lock_keep_interval S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision
    (by omega : k + 1 ≤ j) hj hl (by
      intro q hkq hqj c hcq
      obtain ⟨hBc, hvc⟩ := hkeep q (by omega) hqj c hcq
      refine ⟨?_, B, hBc.1, rfl, hvc, Or.inl ?_⟩
      · change Q.params.slot (Q.trace.time q) ≤ e
        rw [htime q (by omega) hqj.le, hslot]
        omega
      · change (Q.params.slot (Q.trace.time q) : Int) - 1 ≤ (u : Int)
        rw [htime q (by omega) hqj.le, hslot]
        omega)
  have recent : Q.params.slot (Q.trace.time j) ≤ u + 2 := by rw [ht, hslot]; omega
  have hjoin := Simulation.projectedTrace_joined_of_awake S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision hj
    (b := AC.gbar Q.gst) (by
      change AC.gbar Q.gst ≤ Q.params.ts ((Q.params.slot (Q.trace.time j) : Int) - 1)
      rw [ht, hslot]
      norm_num only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      exact hmargin) (by
      intro t hlo hti
      rw [projectedTrace_awake, Simulation.nativeTrace_awake_iff]
      have htd := hti.trans (hjhi.trans hbf)
      exact ⟨Q.healthy.2.1.2 _ t hlo (htd.trans Q.deadline_bounded)
          (fun hf => hj (Q.run.2.faultyAt_mono hti hf)),
        (le_max_right Q.gst 0).trans hlo, htd.trans Q.deadline_bounded⟩)
  have candidate := Simulation.projectedTrace_candidate_of_recent_lock S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision
    hj hread kept hread.1 rfl (congrArg (fun X => X.root) hreadva) rfl recent
  obtain ⟨R, hR, hBR⟩ := Healing.Growing.native_candidate_report
    hac hj hc hcall hjoin candidate
  have hreport : Generic.ReportAt Q.trace y j R := by
    refine ⟨next, Compose.projAC_callAt.mp hc, hcall, ?_⟩
    rw [projectedTrace_projAC] at hR
    rw [projectedTrace_ac_state]
    simpa only [Simulation.nativeACTrace_time_eq, ← projectedTrace_time] using hR.2.2
  refine ⟨j, R, ?_, hreport, ht, hBR⟩
  · rw [max_eq_right (ht ▸ hcut)]
    exact hj
end Consensus.Goldilocks.Dynasty.FinalProgress
end
