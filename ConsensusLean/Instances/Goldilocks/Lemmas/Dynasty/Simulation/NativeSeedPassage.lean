module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProposalPasses
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWarmParent
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftHonestRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ResetVoterFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedHighRow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SourceCoverDefs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeSeedSuppliers
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRowCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Completeness
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.RoundPlacement
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeedHeight
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedRowService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ReportPairing
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- A high report inside its own quarantine is held below a later native
proposal's actual parent. The later proposal uses the deadline cover, not a
quarantine extension to its own time; no warm frame window is required. -/
theorem final_high_report_parent_ancestry (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {z : Fin (Fintype.card V)} {r : Nat} {C : Blk Q.params}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)))
    (hrep : Generic.ReportAt Q.trace z r C)
    (hhigh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state z r).fg.σ C.root).h)
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst (Q.trace.time r))
    {x : Nat} {p : Fin (Fintype.card V)} {kX q : Nat} {X : Blk Q.params}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x)
    (hrx : Q.trace.time r < Q.params.ts x) (hxd : Q.params.ts x ≤ Q.deadline) :
    let st := ((Simulation.nativeTrace S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn).state p (q + 1)).fg
    ∀ pr, X.parent = some pr →
      ∃ P ∈ st.toStore.tree, P.root = pr ∧ C ∈ st.toStore.tree ∧ st.toStore.Anc C P := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨_, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  have hzr : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) :=
    fun hf => hz (Q.run.2.faultyAt_mono (le_max_right _ _) hf)
  obtain ⟨ell, hc, hcall, hresult⟩ := hrep
  have hto : AC.ToFGAt Q.trace.projAC z r ell C := by
    refine ⟨Compose.projAC_callAt.mpr hc, hcall, ?_⟩
    rw [Generic.selected_ac_state_at hr.toLocalRun (hr.time_nonneg r)
      (fun j hj => hr.time_mono hj.le) hzr]
    exact hresult
  obtain ⟨i, hir, j, O, _, _, hO, _, hCO, _⟩ :=
    Generic.selected_high_report_origin_of_geometry
      (heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision)
      (Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn _ Q.deadline)
      (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
      hr.toLocalRun hac.localRun hac.vstart hz0 hzd hsnap hz hto
      (hrx.le.trans hxd) hhigh hq
  apply final_warm_parent_ancestry Q hpX ho htq
  intro ellp d pay hcp hproposal hd
  obtain ⟨_, _, _, _, _, _, htime, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time q) := by
    rw [htime, htq]
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  exact hCO.trans (final_high_origin_below_proposal_head_of_cover Q hcover hp
    hcp hproposal hd (htime.trans htq) ((htime.trans htq) ▸ hxd) O
    ⟨z, i, j, hO, (hr.time_mono hir.le).trans_lt hrx⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The native high-report passage discharges the strict parent-growth
supplier at the actual acceptance pre-cut, without a warm frame window. -/
theorem final_seed_parent_above_high_report (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {z : Fin (Fintype.card V)} {r : Nat} {B C : Blk Q.params}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)))
    (hrep : Generic.ReportAt Q.trace z r C)
    (hhigh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state z r).fg.σ C.root).h)
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst (Q.trace.time r))
    (hC : C ∈ (Q.trace.state z r).fg.tree)
    (hBC : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C)
    (hhigher : ((Q.trace.state z r).fg.σ B.root).h <
      ((Q.trace.state z r).fg.σ C.root).h)
    {x : Nat} {p : Fin (Fintype.card V)} {kX q : Nat} {X : Blk Q.params}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x)
    (hrx : Q.trace.time r < Q.params.ts x) (hxd : Q.params.ts x ≤ Q.deadline) :
    ∀ pr, X.parent = some pr →
      ((Q.trace.state p (q + 1)).fg.σ B.root).h <
        ((Q.trace.state p (q + 1)).fg.σ pr).h := by
  intro pr hpr
  obtain ⟨Pr, hPr, hPrr, hCp, hCPr⟩ := final_high_report_parent_ancestry Q hcover
    hz hrep hhigh hq hpX ho htq hrx hxd pr hpr
  have hPr' : Pr ∈ (Q.trace.state p (q + 1)).fg.tree := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact hPr
  have hCp' : C ∈ (Q.trace.state p (q + 1)).fg.tree := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact hCp
  have hCPr' : (Q.trace.state p (q + 1)).fg.Anc C Pr := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact hCPr
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have hzr : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) :=
    fun hf => hz (Q.run.2.faultyAt_mono (le_max_right _ _) hf)
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time (q + 1)) := by
    rw [htq]
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  have hrb := hrx.le.trans hxd
  have hpb : Q.trace.time (q + 1) ≤ Q.deadline := htq ▸ hxd
  have ha := G.lift_anc z r (Q.trace.time r) (hr.time_nonneg r) hrb
    (fun j hj => hr.time_mono hj.le) hzr B C hBC hC
  have hb := G.lift_anc p (q + 1) (Q.trace.time (q + 1)) (hr.time_nonneg _) hpb
    (fun j hj => hr.time_mono hj.le) hp B C hBC hCp'
  have hBz : B ∈ (Q.trace.state z r).fg.tree := by
    by_cases he : B = C
    · exact he ▸ hC
    · exact (ha.mem he).1
  have hBp : B ∈ (Q.trace.state p (q + 1)).fg.tree := by
    by_cases he : B = C
    · exact he ▸ hCp'
    · exact (hb.mem he).1
  have shared (D) (hzD : D ∈ (Q.trace.state z r).fg.tree)
      (hpD : D ∈ (Q.trace.state p (q + 1)).fg.tree) :=
    G.shared_state z r (Q.trace.time r) p (q + 1) (Q.trace.time (q + 1))
      (hr.time_nonneg r) hrb (fun j hj => hr.time_mono hj.le) hzr
      (hr.time_nonneg _) hpb (fun j hj => hr.time_mono hj.le) hp D hzD hpD
  rw [shared B hBz hBp, shared C hC hCp'] at hhigher
  have hheight := (G.height p (q + 1) (Q.trace.time (q + 1)) (hr.time_nonneg _) hpb
    (fun j hj => hr.time_mono hj.le) hp C Pr hCPr').1
  rw [hPrr] at hheight
  exact hhigher.trans_le hheight

set_option backward.isDefEq.respectTransparency false in
/-- The fast-source arm of high-report passage needs no quarantine, even
after the deep cutoff. It retains the actual report and its fast candidate. -/
theorem final_fast_high_report_parent_ancestry (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {z : Fin (Fintype.card V)} {r : Nat} {C : Blk Q.params}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)))
    {ell : ACLabel (goldilocksNode Q.params)}
    (hrep : AC.ToFGAt Q.trace.projAC z r ell C)
    (hfast : C ∈ AC.toFGCandidates Q.params (Q.trace.state z r).ac ell.frame
      (Q.trace.time r))
    (hhigh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state z r).fg.σ C.root).h)
    {x : Nat} {p : Fin (Fintype.card V)} {kX q : Nat} {X : Blk Q.params}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x)
    (hrx : Q.trace.time r < Q.params.ts x) (hxd : Q.params.ts x ≤ Q.deadline) :
    let st := ((Simulation.nativeTrace S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn).state p (q + 1)).fg
    ∀ pr, X.parent = some pr →
      ∃ P ∈ st.toStore.tree, P.root = pr ∧ C ∈ st.toStore.tree ∧ st.toStore.Anc C P := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hzr : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) :=
    fun hf => hz (Q.run.2.faultyAt_mono (le_max_right _ _) hf)
  obtain ⟨i, hir, j, O, _, CV, hw, hf, _, hCO, _, hh⟩ :=
    Generic.selected_fast_report_stored_origin_of_geometry
      (heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision)
      (Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn _ Q.deadline)
      hr.toLocalRun hac.localRun.coherent hac.localRun hac.vstart hzr
      (hrx.le.trans hxd) hrep.1 hfast
  have hit := hr.time_mono hir.le
  have hzi := hr.antitone hit hzr
  have hO : Healing.Growing.HighOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z i j O :=
    ⟨hr.antitone (max_le_max le_rfl hit) hz,
      Generic.selected_joinedAt_of_fastLockAt hr.toLocalRun hac.localRun hzi hf,
      ⟨CV, hw⟩, hhigh.trans hh⟩
  apply final_warm_parent_ancestry Q hpX ho htq
  intro ellp d pay hcp hproposal hd
  obtain ⟨_, _, _, _, _, _, htime, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time q) := by
    rw [htime, htq]
    intro hfault
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hfault
  exact hCO.trans (final_high_origin_below_proposal_head_of_cover Q hcover hp
    hcp hproposal hd (htime.trans htq) ((htime.trans htq) ▸ hxd) O
    ⟨z, i, j, hO, hit.trans_lt hrx⟩)

set_option backward.isDefEq.respectTransparency false in
/-- A post-drain native report is below a healed member already written before
the report, or is its actual finalized fallback. The lock arm uses only the
shared AC handlers and does not require report-time quarantine. -/
theorem final_report_healed_member_or_finalized (Q : HealthyQueryAt S A V cfg M cap)
    {a : Time} {z : Fin (Fintype.card V)} {r : Nat}
    {ell : ACLabel (goldilocksNode Q.params)} {C : Blk Q.params}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r))
    (hrb : Q.trace.time r ≤ Q.deadline)
    (hdrain : Healing.drainTime Q.params a ≤ Q.trace.time r)
    (hrep : AC.ToFGAt Q.trace.projAC z r ell C) :
    (∃ D s, Healing.Growing.HealedMemberBefore Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline D s r ∧
      Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C D) ∨
    C = (Q.trace.state z r).fg.F ∧ C.root ≠ Q.params.genesisRoot := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have hfr := src.frame z r ell hz hrb (Compose.projAC_callAt.mp hrep.1)
  have hPhi := G.frameOK z r (Q.trace.time r) (hr.time_nonneg r) hrb
    (fun j hj => hr.time_mono hj.le) hz
  have hPhiU : ell.frame.tree ⊆ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) := by
    intro B hB
    rw [hfr] at hB
    exact ⟨z, r, Q.trace.time r, hr.time_nonneg r,
      fun j hj => hr.time_mono hj.le, hz, hB.1⟩
  have hst : (Q.trace.projAC.upTo (Q.trace.time r)).state z r =
      (Q.trace.state z r).ac := by
    rw [Trace.upTo_state Q.trace.projAC z (fun j hj => hr.time_mono hj.le)]
    exact Generic.selected_ac_state_at hr.toLocalRun (hr.time_nonneg r)
      (fun j hj => hr.time_mono hj.le) hz
  obtain ⟨_, hlock | ⟨heq, _, hng⟩⟩ :=
    Compose.Growing.selected_source_lock_after_drain_at
      (hac.localRun.upTo (hr.time_nonneg r)) hac.vstart hz
      (hfr ▸ hPhi) hPhiU (by
        rw [hst, Trace.upTo_time]
        have hresult := hrep.2.2
        rw [Generic.selected_ac_state_at hr.toLocalRun (hr.time_nonneg r)
          (fun j hj => hr.time_mono hj.le) hz] at hresult
        exact hresult) hdrain
  · obtain ⟨c, hcr, s, D, hfloor, hw, hCD⟩ := hlock
    have hw' : (∃ CV, AC.FastLockAt Q.trace.projAC z c s D CV) ∨
        AC.SlowLockAt Q.trace.projAC z c s D := by
      rcases hw with hf | ⟨ell', B, hu, hB, hD⟩
      · exact Or.inl (hf.imp fun _ h => ((AC.upTo_fastLockAt hr.time_mono).mp h).2)
      · obtain ⟨hct, hu'⟩ := (AC.upTo_updateAt hr.time_mono).mp hu
        have hsc := Trace.upTo_state (projectedTrace S policy Q.run.2 Q.hn).projAC z
          (fun j hj => (hr.time_mono hj.le).trans hct)
        exact Or.inr ⟨ell', B, hu', by rwa [hsc] at hB,
          by simpa only [hsc, Trace.upTo_time] using hD⟩
    exact Or.inl ⟨D, s, Healing.Growing.healedMemberBefore_iff.mpr
      (Or.inr (Or.inl ⟨hfloor, z, c, hcr, hr.antitone (hr.time_mono hcr.le) hz,
        (hr.time_mono hcr.le).trans hrb, hw'⟩)), hCD⟩
  · exact Or.inr ⟨by simpa only [hfr, Node.frame, Store.toFrame] using heq, hng⟩

set_option backward.isDefEq.respectTransparency false in
/-- A high native finalized fallback is below a healed origin written before
the reader cut. Its actual result or optimistic event is retained for later
label-order transport; the reader itself need not be in quarantine. -/
theorem final_high_finalized_origin (Q : HealthyQueryAt S A V cfg M cap)
    {a T : Time}
    (hpre : ∀ k, Q.trace.time k ≤ T →
      Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst (Q.trace.time k))
    (hdrain : Healing.drainTime Q.params a ≤ T)
    {z : Fin (Fintype.card V)} {r : Nat}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r))
    (hrb : Q.trace.time r ≤ Q.deadline)
    (hzr : Healing.cutZ Q.params.toParams Q.gst ≤ Q.trace.time r)
    (hng : (Q.trace.state z r).fg.F.root ≠ Q.params.genesisRoot)
    (hhigh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state z r).fg.σ (Q.trace.state z r).fg.F.root).h) :
    ∃ w < r, ∃ C l O OV,
      Compose.Growing.HealedOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C l (Q.trace.time w) ∧
      (∃ v, Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
        Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time w) ∧
        (AC.ResultAt Q.trace.projAC v w l O OV ∨
          AC.OptimisticLockAt Q.trace.projAC v w l O OV)) ∧
      Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) (Q.trace.state z r).fg.F C := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac.localRun.coherent
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  have pairing := Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn Q.trace
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
  have ht := hr.time_nonneg r
  have hrh := hrb.trans Q.deadline_bounded
  have hle : ∀ j < r, Q.trace.time j ≤ Q.trace.time r := fun j hj => hr.time_mono hj.le
  obtain ⟨_, hz0, _, c, hsnap⟩ := final_cutZ_snapshot Q
  have hF := (G.cache z r _ ht hrh hle hz).1
  obtain ⟨X, hX, att, ha, hav, haT⟩ := native_cache_honest_row S (cfg.policies M)
    Q.run Q.hn Q.valid Q.observationBudget.1 z r (Q.trace.time r) ht
    (fun j hj => by simpa only [projectedTrace_time] using hle j hj) hz
    (Or.inr rfl) hng
  have havr : Q.run.2.key att.val ∉ Q.run.2.faultyAt (Q.trace.time r) :=
    fun hf => hav (Q.run.2.faultyAt_mono hrh hf)
  obtain ⟨_, _, _, _, _, hrow, hheight⟩ :=
    Generic.selected_observed_row_entry_of_geometry G src hU hr.toLocalRun
      ht le_rfl hrh hle hz hF hX ha haT havr
  have hah : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤ att.h := by
    rw [← hrow, hheight]
    exact hhigh
  obtain ⟨m, hmr, _, k, hkm, _, D, ⟨q, hqk, hD, hDT⟩,
      w, hwk, C, l, O, OV, hC, hO, hDC, _⟩ :=
    native_high_row_member S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
      Q.observationBudget.1 Q.gst _ _ _ _ _ _ hr.toLocalRun pairing _ hac.localRun
      hac.vstart a T (Q.trace.time r) c ht hrh hzr hz0 hsnap hpre hdrain
      z r hle hz X hX att ha havr hah
  have hqt : ∀ j < q, Q.trace.time j ≤ Q.trace.time r :=
    fun j hj => hle j (by omega)
  have hFD := Compose.Growing.selected_source_link_of_geometry G hU ht hle hz
    ht hrh hqt havr hF hD (hDT.trans haT)
  exact ⟨w, by omega, C, l, O, OV, hC, hO, hFD.trans hDC⟩

set_option backward.isDefEq.respectTransparency false in
/-- Outside report-time quarantine, the deadline cover pays the actual deep
cutoff needed by native finalized-cache provenance. No additional pre-drain
quarantine premise is imposed on the final query. -/
theorem final_high_finalized_origin_of_cover (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.HighSourceCover Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {z : Fin (Fintype.card V)} {r : Nat}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r))
    (hrb : Q.trace.time r ≤ Q.deadline)
    (hq : ¬ Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst (Q.trace.time r))
    (hng : (Q.trace.state z r).fg.F.root ≠ Q.params.genesisRoot)
    (hhigh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state z r).fg.σ (Q.trace.state z r).fg.F.root).h) :
    ∃ w < r, ∃ C l O OV,
      Compose.Growing.HealedOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C l (Q.trace.time w) ∧
      (∃ v, Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
        Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time w) ∧
        (AC.ResultAt Q.trace.projAC v w l O OV ∨
          AC.OptimisticLockAt Q.trace.projAC v w l O OV)) ∧
      Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) (Q.trace.state z r).fg.F C := by
  classical
  simp only [Healing.Growing.ResetPremisesUpTo.InQuarantine, not_forall] at hq
  obtain ⟨D, hD, hDt⟩ := hq
  have hzr : Healing.cutZ Q.params.toParams Q.gst ≤ Q.trace.time r := by
    have hΔ := Q.params.toParams.hΔ
    have hD0 : (0 : Time) ≤ D := Nat.cast_nonneg _
    have : (0 : Time) ≤ 4 * D * Q.params.Δ := by positivity
    linarith [not_le.mp hDt]
  apply final_high_finalized_origin Q
    (T := Healing.cutZ Q.params.toParams Q.gst + 4 * D * Q.params.Δ)
    (fun k hk D' hD' => by
      obtain rfl : D' = D := Option.some.inj (hD'.symm.trans hD)
      exact hk)
    (by have := hcover.drain_le D hD; linarith [Q.params.toParams.hΔ])
    hz hrb hzr hng hhigh

set_option backward.isDefEq.respectTransparency false in
private theorem final_healed_member_before_of_time (Q : HealthyQueryAt S A V cfg M cap)
    {a t : Time} {i s : Nat} {C : Blk Q.params}
    (hti : t < Q.trace.time i) (hib : Q.trace.time i ≤ Q.deadline)
    (hC : Compose.Growing.HealedOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
      (Healing.Growing.healedLockFloor Q.params a)
      (Healing.Growing.healedOriginFloor Q.params a) C s t) :
    Healing.Growing.HealedMemberBefore Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline C s i := by
  have hr := Simulation.projectedTrace_goldilocksRun S _ Q.run.2 Q.hn Q.valid Q.noCollision
  have before {j} (hj : Q.trace.time j ≤ t) : j < i :=
    lt_of_not_ge fun hij => (hr.time_mono hij).not_gt (hj.trans_lt hti)
  refine Healing.Growing.healedMemberBefore_iff.mpr ?_
  rcases Compose.Growing.healedOrigin_iff.mp hC with ⟨hf, ho⟩ | ⟨hf, hl⟩ | ⟨x, j, hj, ho⟩
  · obtain ⟨x, j, CV, hx, hj, ho⟩ := Compose.Growing.originWithin_iff.mp ho
    exact Or.inl ⟨hf, x, j, CV, before hj, hx, hj.trans (hti.le.trans hib), ho⟩
  · obtain ⟨x, j, hx, hj, hl⟩ := Compose.Growing.lockWithin_iff.mp hl
    exact Or.inr (Or.inl ⟨hf, x, j, before hj, hx, hj.trans (hti.le.trans hib), hl⟩)
  · exact Or.inr (Or.inr ⟨x, j, before hj, hj.trans (hti.le.trans hib), ho⟩)

set_option backward.isDefEq.respectTransparency false in
/-- A high finalized fallback outside quarantine passes a later native proposal.
The actual earlier healed write supplies its label bound through the native
committee regime, not through an added timing premise. -/
theorem final_high_finalized_below_proposal_head (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.HighSourceCover Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a)
    {z p : Fin (Fintype.card V)} {r i u : Nat}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r))
    (hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hq : ¬ Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst (Q.trace.time r))
    (hng : (Q.trace.state z r).fg.F.root ≠ Q.params.genesisRoot)
    (hhigh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state z r).fg.σ (Q.trace.state z r).fg.F.root).h)
    {ell : ACLabel (goldilocksNode Q.params)}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))}
    {pay : AC.Payload (Fintype.card V)}
    (hc : Q.trace.projAC.CallAt p i ell) (hcall : ell.call = .proposal)
    (hd : (AC.acProposal Q.params (Q.trace.projAC.state p i) ell.frame
      (Q.trace.time i)).2 = some (d, pay))
    (hti : Q.trace.time i = Q.params.ts u) (hib : Q.trace.time i ≤ Q.deadline)
    (hri : Q.trace.time r < Q.trace.time i)
    (hgu : AC.gbar Q.gst ≤ Q.params.ts u)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts u) :
    Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) (Q.trace.state z r).fg.F d.head := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨w, hwr, C, l, O, OV, hC, ⟨v, _, hv, hw⟩, hFC⟩ :=
    final_high_finalized_origin_of_cover Q hcover hz (hri.le.trans hib) hq hng hhigh
  have hwi : Q.trace.time w < Q.trace.time i := (hr.time_mono hwr.le).trans_lt hri
  have hwi' : w < i := lt_of_not_ge fun hiw => (hr.time_mono hiw).not_gt hwi
  obtain ⟨_, _, _, _, _, hfrac, _, _⟩ := final_native_regime Q (le_refl Q.deadline)
  have hl := native_label_lt_at_proposal S (cfg.policies M) Q.run Q.hn Q.valid
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot) _ hac
    (native_committeeFacts S policy Q.run.2 Q.hn Q.valid Q.noCollision)
    hfrac hc hcall hti hgu hib hv hwi' (by
      rcases hw with ⟨ell', hu, _⟩ | hop
      · exact Or.inl hu.2.2.1
      · exact Or.inr ⟨O, OV, hop⟩)
  exact hFC.trans (final_healed_member_below_proposal_head Q hcover ha hqa hp hR
    hc hcall hd hti hib (final_healed_member_before_of_time Q hwi hib hC) hl)

set_option backward.isDefEq.respectTransparency false in
/-- Every high native report passes a later post-drain proposal. The quarantine
arm uses its high origin; after quarantine the actual report is below a prior
healed lock or is the finalized fallback. No warm frame window is required. -/
theorem final_report_parent_ancestry (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.HighSourceCover Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a)
    {z : Fin (Fintype.card V)} {r : Nat} {C : Blk Q.params}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)))
    (hrep : Generic.ReportAt Q.trace z r C)
    (hhigh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state z r).fg.σ C.root).h)
    {x : Nat} {p : Fin (Fintype.card V)} {kX q : Nat} {X : Blk Q.params}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x)
    (hrx : Q.trace.time r < Q.params.ts x) (hxd : Q.params.ts x ≤ Q.deadline)
    (hg : AC.gbar Q.gst ≤ Q.params.ts x)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts x) :
    let st := ((Simulation.nativeTrace S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn).state p (q + 1)).fg
    ∀ pr, X.parent = some pr →
      ∃ P ∈ st.toStore.tree, P.root = pr ∧ C ∈ st.toStore.tree ∧ st.toStore.Anc C P := by
  classical
  by_cases hqr : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst (Q.trace.time r)
  · exact final_high_report_parent_ancestry Q (Or.inr hcover) hz hrep hhigh hqr
      hpX ho htq hrx hxd
  have hr := Simulation.projectedTrace_goldilocksRun S _ Q.run.2 Q.hn Q.valid Q.noCollision
  have hac := projectedTrace_acRun S _ Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hzr : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) :=
    fun hf => hz (Q.run.2.faultyAt_mono (le_max_right _ _) hf)
  have hdrain : Healing.drainTime Q.params a ≤ Q.trace.time r := by
    have hnot := hqr
    simp only [Healing.Growing.ResetPremisesUpTo.InQuarantine, not_forall] at hnot
    obtain ⟨D, hD, hDt⟩ := hnot
    have := hcover.drain_le D hD
    linarith [not_le.mp hDt, Q.params.toParams.hΔ]
  obtain ⟨ell, hc, hcall, hout⟩ := hrep
  have hto : AC.ToFGAt Q.trace.projAC z r ell C := by
    refine ⟨Compose.projAC_callAt.mpr hc, hcall, ?_⟩
    rw [Generic.selected_ac_state_at hr.toLocalRun (hr.time_nonneg r)
      (fun j hj => hr.time_mono hj.le) hzr]
    exact hout
  have hsplit := final_report_healed_member_or_finalized Q hzr (hrx.le.trans hxd) hdrain hto
  apply final_warm_parent_ancestry Q hpX ho htq
  intro ellp d pay hcp hproposal hd
  obtain ⟨_, _, _, _, _, _, htime, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have ht : Q.trace.time q = Q.params.ts x := htime.trans htq
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time q) := by
    rw [ht]
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  have hrq : r < q := lt_of_not_ge fun h => (hr.time_mono h).not_gt (hrx.trans_eq ht.symm)
  rcases hsplit with ⟨D, s, hmember, hCD⟩ | ⟨rfl, hng⟩
  · obtain ⟨_, _, _, _, _, hfrac, _, _⟩ := final_native_regime Q (le_refl Q.deadline)
    have label {v : Fin (Fintype.card V)} {w s : Nat}
        (hv : Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time w))
        (hw : w < r) (he : Q.trace.time w = Q.params.ts s + 6 * Q.params.Δ ∨
          ∃ O OV, AC.OptimisticLockAt Q.trace.projAC v w s O OV) : s < x := by
      apply native_label_lt_at_proposal S (cfg.policies M) Q.run Q.hn Q.valid
        (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
        (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot) _ hac
        (native_committeeFacts S _ Q.run.2 Q.hn Q.valid Q.noCollision)
        hfrac hcp hproposal ht hg (ht ▸ hxd) hv (hw.trans hrq)
      exact he
    have hs : s < x := by
      rcases Healing.Growing.healedMemberBefore_iff.mp hmember with
        ⟨_, v, w, CV, hw, hv, _, he⟩ | ⟨_, v, w, hw, hv, _, he⟩ | ⟨v, w, hw, _, he⟩
      · rcases he with ⟨ell', hu, _⟩ | hop
        · exact label hv hw (Or.inl hu.2.2.1)
        · exact label hv hw (Or.inr ⟨D, CV, hop⟩)
      · rcases he with ⟨CV, hf | hop⟩ | ⟨ell', O, hu, hO, hD⟩
        · obtain ⟨ell', O, hu, _⟩ := hf
          exact label hv hw (Or.inl hu.2.2.1)
        · exact label hv hw (Or.inr ⟨D, CV, hop⟩)
        · exact label hv hw (Or.inl hu.2.2.1)
      · obtain ⟨hv, _, ⟨CV, ell', O, _, hf, _⟩, _⟩ := he
        rcases hf with ⟨ell'', B, hu, _⟩ | hop
        · exact label (hr.antitone (le_max_right _ _) hv) hw (Or.inl hu.2.2.1)
        · exact label (hr.antitone (le_max_right _ _) hv) hw (Or.inr ⟨O, CV, hop⟩)
    exact hCD.trans (final_healed_member_below_proposal_head Q hcover ha hqa hp hR
      hcp hproposal hd ht (ht ▸ hxd) (hmember.mono hrq.le) hs)
  · exact final_high_finalized_below_proposal_head Q hcover ha hqa hzr hp hqr hng hhigh
      hcp hproposal hd ht (ht ▸ hxd) (hrx.trans_eq ht.symm) hg hR

set_option backward.isDefEq.respectTransparency false in
/-- A higher report forces strict growth at the actual native parent, under
the deadline cover rather than a warm frame window. -/
theorem final_seed_parent_above_report_of_cover (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hcover : Healing.Growing.HighSourceCover Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a)
    {z : Fin (Fintype.card V)} {r : Nat} {B C : Blk Q.params}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)))
    (hrep : Generic.ReportAt Q.trace z r C)
    (hhigh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state z r).fg.σ C.root).h)
    (hC : C ∈ (Q.trace.state z r).fg.tree)
    (hBC : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C)
    (hhigher : ((Q.trace.state z r).fg.σ B.root).h <
      ((Q.trace.state z r).fg.σ C.root).h)
    {x : Nat} {p : Fin (Fintype.card V)} {kX q : Nat} {X : Blk Q.params}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x)
    (hrx : Q.trace.time r < Q.params.ts x) (hxd : Q.params.ts x ≤ Q.deadline)
    (hg : AC.gbar Q.gst ≤ Q.params.ts x)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts x) :
    ∀ pr, X.parent = some pr →
      ((Q.trace.state p (q + 1)).fg.σ B.root).h <
        ((Q.trace.state p (q + 1)).fg.σ pr).h := by
  intro pr hpr
  obtain ⟨Pr, hPr, hPrr, hCp, hCPr⟩ := final_report_parent_ancestry Q hcover ha hqa
    hz hrep hhigh hpX ho htq hrx hxd hg hR pr hpr
  have hCp' : C ∈ (Q.trace.state p (q + 1)).fg.tree := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact hCp
  have hCPr' : (Q.trace.state p (q + 1)).fg.Anc C Pr := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact hCPr
  have hr := Simulation.projectedTrace_goldilocksRun S _ Q.run.2 Q.hn Q.valid Q.noCollision
  have G := heldStoreGeometry S _ Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have hzr : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) :=
    fun hf => hz (Q.run.2.faultyAt_mono (le_max_right _ _) hf)
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time (q + 1)) := by
    rw [htq]
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  have hrb := hrx.le.trans hxd
  have hpb : Q.trace.time (q + 1) ≤ Q.deadline := htq ▸ hxd
  have ha := G.lift_anc z r (Q.trace.time r) (hr.time_nonneg r) hrb
    (fun j hj => hr.time_mono hj.le) hzr B C hBC hC
  have hb := G.lift_anc p (q + 1) (Q.trace.time (q + 1)) (hr.time_nonneg _) hpb
    (fun j hj => hr.time_mono hj.le) hp B C hBC hCp'
  have hBz : B ∈ (Q.trace.state z r).fg.tree := by
    by_cases he : B = C
    · exact he ▸ hC
    · exact (ha.mem he).1
  have hBp : B ∈ (Q.trace.state p (q + 1)).fg.tree := by
    by_cases he : B = C
    · exact he ▸ hCp'
    · exact (hb.mem he).1
  have shared (D) (hzD : D ∈ (Q.trace.state z r).fg.tree)
      (hpD : D ∈ (Q.trace.state p (q + 1)).fg.tree) :=
    G.shared_state z r (Q.trace.time r) p (q + 1) (Q.trace.time (q + 1))
      (hr.time_nonneg r) hrb (fun j hj => hr.time_mono hj.le) hzr
      (hr.time_nonneg _) hpb (fun j hj => hr.time_mono hj.le) hp D hzD hpD
  rw [shared B hBz hBp, shared C hC hCp'] at hhigher
  have hheight := (G.height p (q + 1) (Q.trace.time (q + 1)) (hr.time_nonneg _) hpb
    (fun j hj => hr.time_mono hj.le) hp C Pr hCPr').1
  rw [hPrr] at hheight
  exact hhigher.trans_le hheight

set_option backward.isDefEq.respectTransparency false in
/-- The actual native own step raises a seed above the snapshot floor another
height under the deadline cover; no warm frame window is required. A higher
report is high because the seed is, and its reporter is honest at the cutoff
either by the cover time `d` or as the higher-report witness. Report
acquisition, `cutZ ≤ d` and equal-height placed rows remain explicit: the
acquisition supplier that fixes the cover time `d`, or the composer that
chooses it, discharges `cutZ ≤ d`. -/
theorem final_seed_height_of_cover (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hsrc : Healing.Growing.HighSourceCover Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a)
    {u x : Nat} {c d : Time} {B Pr X : Blk Q.params}
    (hc : c < Q.params.ts x) (hxd : Q.params.ts x ≤ Q.deadline)
    (hg : AC.gbar Q.gst ≤ Q.params.ts x)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts x)
    (hzd : Healing.cutZ Q.params.toParams Q.gst ≤ d) (hd : d ≤ Q.run.2.horizon)
    (hBs : B.slot = u) (hgap : u + S.δt ≤ x)
    {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x)
    (hpar : X.parent = some Pr.root)
    (hB : B ∈ (Q.trace.state p (q + 1)).fg.tree)
    (hBP : (Q.trace.state p (q + 1)).fg.Anc B Pr)
    (hhigh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state p (q + 1)).fg.σ B.root).h)
    (hcover :
      (∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
        ∃ r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
          Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
          R ∈ (Q.trace.state z r).fg.tree ∧
          Anc (Q.trace.HonestBlocksAt
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B R) ∨
      ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
        Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
        R ∈ (Q.trace.state z r).fg.tree ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B R ∧
        ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h)
    (hrows : ∀ T ∈ (Q.trace.state p (q + 1)).fg.tree,
      T.root = ((Q.trace.state p (q + 1)).fg.σ B.root).Th →
      (Q.trace.state p (q + 1)).fg.Anc T B →
      ((Q.trace.state p (q + 1)).fg.σ T.root).h =
        ((Q.trace.state p (q + 1)).fg.σ B.root).h →
      ((Q.trace.state p (q + 1)).fg.σ T.root).Th = T.root →
      ((Q.trace.state p (q + 1)).fg.σ Pr.root).h =
        ((Q.trace.state p (q + 1)).fg.σ B.root).h →
      ∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d → ∀ r R,
        Generic.ReportAt Q.trace z r R → Q.trace.time r ≤ c →
        Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) →
        R ∈ (Q.trace.state z r).fg.tree →
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) T R →
        ((Q.trace.state z r).fg.σ R.root).h =
          ((Q.trace.state p (q + 1)).fg.σ T.root).h →
        z ∈ ((Q.trace.state p (q + 1)).fg.σ Pr.root).prog ∨
          ∃ a ∈ X.fgPayload, a.val = z ∧
            a.h = ((Q.trace.state p (q + 1)).fg.σ Pr.root).h ∧
            a.T = ((Q.trace.state p (q + 1)).fg.σ Pr.root).Th) :
    Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
      ((Q.trace.state p (q + 1 + 1)).fg.σ X.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let st := ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p (q + 1)).fg
  let E := FGExecution.dynasty { Q.params.toParams.fg with
    registry := policyRegistry (policy _) }
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.params.ts x) := by
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  have hk : ∀ j < q + 1, Q.trace.time j ≤ Q.params.ts x :=
    fun j hj => (hr.time_mono hj.le).trans_eq htq
  obtain ⟨pr, t, hpr, _, hstep, _⟩ := own_proposal_complete S policy Q.run.2 Q.hn ho
  have he : pr = Pr.root := Option.some.inj (hpr.symm.trans hpar)
  subst pr
  have view : E.view (st.chainState Pr.root) =
      (Q.trace.state p (q + 1)).fg.σ Pr.root := by
    rw [projectedTrace_state, Simulation.project_eq]
    rfl
  have hbudget := final_step_live_budget Q ho (by simpa only [hpX.slot] using htq)
    (by simpa only [hpX.slot] using hp) hd Pr.root hpar
  have result := Generic.selected_seed_height_of_reporters G
    (selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget) E hstep (hc.le.trans hxd) hbudget
    (htq ▸ hr.time_nonneg _) hxd hk hp hB hBP hhigh (congrArg FG.ChainState.h view)
    (fun z r => Q.run.2.key z ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)))
    (by
      intro z hzd' r _ hzr
      rcases max_choice (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r) with hm | hm
      · rw [hm]
        exact fun hf => hzd' (Q.run.2.faultyAt_mono hzd hf)
      · rw [hm]
        exact hzr)
    hcover hr.time_nonneg (fun _ _ hj => hr.time_mono hj.le)
    (by
      intro z r R hrep hrc hz hRm hBR hlt
      change ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h at hlt
      have hzr : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) :=
        fun hf => hz (Q.run.2.faultyAt_mono (le_max_right _ _) hf)
      have hrb : Q.trace.time r ≤ Q.deadline := hrc.trans (hc.le.trans hxd)
      have hlift := G.lift_anc z r (Q.trace.time r) (hr.time_nonneg r) hrb
        (fun j hj => hr.time_mono hj.le) hzr B R hBR hRm
      have hBz : B ∈ (Q.trace.state z r).fg.tree := by
        by_cases he : B = R
        · exact he ▸ hRm
        · exact (hlift.mem he).1
      have shared : ((Q.trace.state z r).fg.σ B.root).h =
          ((Q.trace.state p (q + 1)).fg.σ B.root).h :=
        congrArg FG.ChainState.h (G.shared_state z r (Q.trace.time r) p (q + 1)
          (Q.params.ts x) (hr.time_nonneg r) hrb (fun j hj => hr.time_mono hj.le) hzr
          (htq ▸ hr.time_nonneg _) hxd hk hp B hBz hB)
      have hhighR : Healing.Growing.HZ Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
          ((Q.trace.state z r).fg.σ R.root).h := by
        omega
      exact final_seed_parent_above_report_of_cover Q hsrc ha hqa hz hrep hhighR hRm hBR
        hlt hpX ho htq (hrc.trans_lt hc) hxd hg hR Pr.root hpar)
    (by
      intro T hT hTr hTB hTh hTe heq z hz r R hrep hrc hzr hRm hTR hRh
      change z ∈ (E.view (st.chainState Pr.root)).prog ∨
        ∃ a ∈ X.fgPayload, a.val = z ∧
          a.h = (E.view (st.chainState Pr.root)).h ∧
          a.T = (E.view (st.chainState Pr.root)).Th
      rw [view]
      exact hrows T hT hTr hTB hTh hTe heq z hz r R hrep hrc hzr hRm hTR hRh)
    (by
      intro heq
      rw [view]
      exact native_seed_parent_maturity S policy Q.run.2 Q.hn hB hBP hBs hpX.slot hgap heq)
  have post := own_proposal_post_view S policy Q.run.2 Q.hn ho hpar hstep
  exact post ▸ result

set_option backward.isDefEq.respectTransparency false in
/-- The equal-height placed rows of `final_seed_height_of_cover` from each
equal-height reporter's signed target row and its delivery to the proposer
before the proposal. The signature and delivery inputs have the shapes of
`final_anchor_rows_of_reports`; placement in the actual payload or the
parent's progress is the native own-proposal completeness. -/
theorem final_seed_rows_of_signatures (Q : HealthyQueryAt S A V cfg M cap)
    {x : Nat} {c d : Time} {B Pr X : Blk Q.params}
    (hxd : Q.params.ts x ≤ Q.deadline)
    {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x)
    (hpar : X.parent = some Pr.root)
    (hBP : (Q.trace.state p (q + 1)).fg.Anc B Pr)
    (hsign : ∀ T ∈ (Q.trace.state p (q + 1)).fg.tree,
      T.root = ((Q.trace.state p (q + 1)).fg.σ B.root).Th →
      (Q.trace.state p (q + 1)).fg.Anc T B →
      ((Q.trace.state p (q + 1)).fg.σ T.root).h =
        ((Q.trace.state p (q + 1)).fg.σ B.root).h →
      ((Q.trace.state p (q + 1)).fg.σ T.root).Th = T.root →
      ((Q.trace.state p (q + 1)).fg.σ Pr.root).h =
        ((Q.trace.state p (q + 1)).fg.σ B.root).h →
      ∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d → ∀ r R,
        Generic.ReportAt Q.trace z r R → Q.trace.time r ≤ c →
        Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) →
        R ∈ (Q.trace.state z r).fg.tree →
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) T R →
        ((Q.trace.state z r).fg.σ R.root).h =
          ((Q.trace.state p (q + 1)).fg.σ T.root).h →
        ∃ j a, Q.trace.SignAt z j a ∧ Q.trace.time j ≤ c ∧ a.val = z ∧
          a.h = ((Q.trace.state p (q + 1)).fg.σ T.root).h ∧ a.T = T.root)
    (hdeliver : ∀ z j a, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      Q.trace.SignAt z j a → Q.trace.time j ≤ c →
      ∃ i < q, Q.trace.ProcessAttAt p i a) :
    ∀ T ∈ (Q.trace.state p (q + 1)).fg.tree,
      T.root = ((Q.trace.state p (q + 1)).fg.σ B.root).Th →
      (Q.trace.state p (q + 1)).fg.Anc T B →
      ((Q.trace.state p (q + 1)).fg.σ T.root).h =
        ((Q.trace.state p (q + 1)).fg.σ B.root).h →
      ((Q.trace.state p (q + 1)).fg.σ T.root).Th = T.root →
      ((Q.trace.state p (q + 1)).fg.σ Pr.root).h =
        ((Q.trace.state p (q + 1)).fg.σ B.root).h →
      ∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d → ∀ r R,
        Generic.ReportAt Q.trace z r R → Q.trace.time r ≤ c →
        Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) →
        R ∈ (Q.trace.state z r).fg.tree →
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) T R →
        ((Q.trace.state z r).fg.σ R.root).h =
          ((Q.trace.state p (q + 1)).fg.σ T.root).h →
        z ∈ ((Q.trace.state p (q + 1)).fg.σ Pr.root).prog ∨
          ∃ a ∈ X.fgPayload, a.val = z ∧
            a.h = ((Q.trace.state p (q + 1)).fg.σ Pr.root).h ∧
            a.T = ((Q.trace.state p (q + 1)).fg.σ Pr.root).Th := by
  intro T hT hTr hTB hTh hTe heq z hz r R hrep hrc hzr hRm hTR hRh
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let st := ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p (q + 1)).fg
  let E := FGExecution.dynasty { Q.params.toParams.fg with
    registry := policyRegistry (policy _) }
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.params.ts x) := by
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  have hThPr := (G.height p (q + 1) (Q.params.ts x) (htq ▸ hr.time_nonneg _) hxd
    (fun j hj => (hr.time_mono hj.le).trans_eq htq) hp B Pr hBP).2 heq
  obtain ⟨j, a, _, hjc, hav, hah, haT⟩ :=
    hsign T hT hTr hTB hTh hTe heq z hz r R hrep hrc hzr hRm hTR hRh
  obtain ⟨i, hiq, hproc⟩ := hdeliver z j a hz ‹_› hjc
  obtain ⟨pr, _, hpr, _, _, hrows⟩ := own_proposal_complete S policy Q.run.2 Q.hn ho
  have he : pr = Pr.root := Option.some.inj (hpr.symm.trans hpar)
  subst pr
  have view : E.view (st.chainState Pr.root) =
      (Q.trace.state p (q + 1)).fg.σ Pr.root := by
    rw [projectedTrace_state, Simulation.project_eq]
    rfl
  have hah' : a.h = ((Q.trace.state p (q + 1)).fg.σ Pr.root).h := by
    rw [hah, hTh, heq]
  have haT' : a.T = ((Q.trace.state p (q + 1)).fg.σ Pr.root).Th := by
    rw [haT, hTr, hThPr]
  rcases hrows a ⟨i, by omega, hproc⟩ (by rw [← view] at hah'; exact hah')
      (by rw [← view] at haT'; exact haT') with ha | ha
  · exact Or.inr ⟨a, ha, hav, hah', haT'⟩
  · left
    rw [← view, ← hav]
    exact ha

set_option backward.isDefEq.respectTransparency false in
/-- Every row signed by `c` by a validator honest at `d` reaches the actual
proposer before its own proposal call: native healthy service, with the
proposal at least `ΔF` after `c` and `d` no earlier than the proposal. This
is the delivery input of `final_seed_rows_of_signatures`. -/
theorem final_seed_row_delivery (Q : HealthyQueryAt S A V cfg M cap)
    {x : Nat} {c d : Time} {X : Blk Q.params}
    (hxd : Q.params.ts x ≤ Q.deadline) (hgc : AC.gbar Q.gst ≤ c)
    (hcx : c + (Q.run.1.ΔFG + (A.releaseGap : Time) * Q.run.1.ΔAC) ≤ Q.params.ts x)
    (hdx : Q.params.ts x ≤ d)
    {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x) :
    ∀ z j a, Q.run.2.key z ∉ Q.run.2.faultyAt d →
      Q.trace.SignAt z j a → Q.trace.time j ≤ c →
      ∃ i < q, Q.trace.ProcessAttAt p i a := by
  intro z j a hz hs hjc
  obtain ⟨ell, hcall, _, _, _, _, htime, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have ht : Q.trace.time q = Q.params.ts x := htime.trans htq
  have svc0 := final_service Q
  have svc : Generic.Service Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst (Q.run.1.ΔFG + (A.releaseGap : Time) * Q.run.1.ΔAC) Q.deadline
      ((A.releaseGap : Time) * Q.run.1.ΔAC) :=
    ⟨svc0.deltaF, svc0.message, svc0.block, svc0.relay,
      fun x i att hx hs hh y j hy hc hj hd =>
        svc0.signedRow x i att hx hs hh y j hy hc (hj.trans Q.deadline_bounded) hd,
      svc0.hold_le⟩
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time q) := by
    rw [ht]
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  exact final_row_service_before_call Q svc hgc hp ⟨_, hcall⟩ (ht ▸ hcx) (ht ▸ hxd) hs hjc
    (fun hf => hz (Q.run.2.faultyAt_mono (ht ▸ hdx) hf))

set_option backward.isDefEq.respectTransparency false in
/-- Each equal-height reporter signs the seed entry's target row by its report.
Its record lock at the entry height is free or names the entry: every report
of the reporter that high is below the actual proposal parent
(`final_report_parent_ancestry`), so the lock names the entry on that chain.
This is the signature input of `final_seed_rows_of_signatures`. -/
theorem final_seed_signatures (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hsrc : Healing.Growing.HighSourceCover Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a)
    {x : Nat} {c d : Time} {B Pr X : Blk Q.params}
    (hc : c < Q.params.ts x) (hxd : Q.params.ts x ≤ Q.deadline)
    (hg : AC.gbar Q.gst ≤ Q.params.ts x)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts x)
    (hzd : Healing.cutZ Q.params.toParams Q.gst ≤ d)
    {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x)
    (hpar : X.parent = some Pr.root)
    (hB : B ∈ (Q.trace.state p (q + 1)).fg.tree)
    (hBP : (Q.trace.state p (q + 1)).fg.Anc B Pr)
    (hhigh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state p (q + 1)).fg.σ B.root).h) :
    ∀ T ∈ (Q.trace.state p (q + 1)).fg.tree,
      T.root = ((Q.trace.state p (q + 1)).fg.σ B.root).Th →
      (Q.trace.state p (q + 1)).fg.Anc T B →
      ((Q.trace.state p (q + 1)).fg.σ T.root).h =
        ((Q.trace.state p (q + 1)).fg.σ B.root).h →
      ((Q.trace.state p (q + 1)).fg.σ T.root).Th = T.root →
      ((Q.trace.state p (q + 1)).fg.σ Pr.root).h =
        ((Q.trace.state p (q + 1)).fg.σ B.root).h →
      ∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d → ∀ r R,
        Generic.ReportAt Q.trace z r R → Q.trace.time r ≤ c →
        Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) →
        R ∈ (Q.trace.state z r).fg.tree →
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) T R →
        ((Q.trace.state z r).fg.σ R.root).h =
          ((Q.trace.state p (q + 1)).fg.σ T.root).h →
        ∃ j a, Q.trace.SignAt z j a ∧ Q.trace.time j ≤ c ∧ a.val = z ∧
          a.h = ((Q.trace.state p (q + 1)).fg.σ T.root).h ∧ a.T = T.root := by
  intro T hT _ hTB hTh hTe _ z hz r R hrep hrc hzr _ hTR hRh
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn H Q.deadline
  have hcoh := Simulation.projectedTrace_honest_blocks_coherent S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time (q + 1)) := by
    rw [htq]
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  have hp0 := hr.time_nonneg (q + 1)
  have hpb : Q.trace.time (q + 1) ≤ Q.deadline := htq ▸ hxd
  have hpk : ∀ j < q + 1, Q.trace.time j ≤ Q.trace.time (q + 1) :=
    fun j hj => hr.time_mono hj.le
  have hrb : Q.trace.time r ≤ Q.deadline := hrc.trans (hc.le.trans hxd)
  have hzz : Q.run.2.key z ∉ Q.run.2.faultyAt
      (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) := by
    rcases max_choice (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r) with hm | hm
    · rw [hm]
      exact fun hf => hz (Q.run.2.faultyAt_mono hzd hf)
    · rw [hm]
      exact hzr
  have hsub : (Q.trace.state p (q + 1)).fg.tree ⊆ Q.trace.HonestBlocksAt H :=
    fun W hW => ⟨p, q + 1, Q.trace.time (q + 1), hp0, hpk, hp, hW⟩
  have hPr : Pr ∈ (Q.trace.state p (q + 1)).fg.tree := by
    by_cases he : B = Pr
    · exact he ▸ hB
    · exact (Anc.mem hBP he).2
  have hTPr' : (Q.trace.state p (q + 1)).fg.Anc T Pr := hTB.trans hBP
  have hTPr : Anc (Q.trace.HonestBlocksAt H) T Pr := hTPr'.mono hsub
  have h1 := (G.chain p (q + 1) _ hp0 hpb hpk hp T hT).1
  obtain ⟨ell, hcall, hcl, hres⟩ := id hrep
  obtain ⟨signed, hatt, htime, hfg⟩ :=
    projected_report_next S policy Q.run.2 Q.hn hcall hcl hres
  have hlock : (Q.trace.state z (r + 1)).record.lock
        ((Q.trace.state p (q + 1)).fg.σ T.root).h = none ∨
      (Q.trace.state z (r + 1)).record.lock
        ((Q.trace.state p (q + 1)).fg.σ T.root).h = some T.root := by
    rcases hl : (Q.trace.state z (r + 1)).record.lock
      ((Q.trace.state p (q + 1)).fg.σ T.root).h with _ | w
    · exact Or.inl rfl
    right
    congr 1
    apply Healing.Growing.selected_record_entry_eq G src hr
      (fun W => Anc (Q.trace.HonestBlocksAt H) W Pr)
      (fun _ _ hWV hV => hWV.trans hV) (fun _ _ hW hV => Anc.total hcoh hW hV)
      (hr.time_nonneg r) hrb (fun j hj => hr.time_mono (by omega)) hzr h1 ?_
      (Or.inr (Or.inr hl)) .refl hTPr hp0 hpb hpk hp hT rfl hTe
    intro k C hkr hrepC hhC
    change ((Q.trace.state p (q + 1)).fg.σ T.root).h ≤ ((Q.trace.state z k).fg.σ C.root).h
      at hhC
    have hzk : Q.run.2.key z ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time k)) :=
      fun hf => hzz (Q.run.2.faultyAt_mono (max_le_max le_rfl hkr) hf)
    obtain ⟨P, hP, hPr', _, hCP⟩ := final_report_parent_ancestry Q hsrc ha hqa hzk hrepC
      (by omega) hpX ho htq (hkr.trans_lt (hrc.trans_lt hc)) hxd hg hR Pr.root hpar
    have hP' : P ∈ (Q.trace.state p (q + 1)).fg.tree := by
      rw [projectedTrace_state, Simulation.project_eq]
      exact hP
    have hCP' : (Q.trace.state p (q + 1)).fg.Anc C P := by
      rw [projectedTrace_state, Simulation.project_eq]
      exact hCP
    obtain rfl : P = Pr := hcoh.1 (hsub hP') (hsub hPr) hPr'
    exact hCP'.mono hsub
  obtain ⟨j, att, hs, hjr, hah, haT⟩ := Healing.Growing.selected_sign_of_report_of_lock G src
    hr hzr hrb hrep hatt htime hfg hp0 hpb hpk hp hT hTe hTR hRh hlock
  obtain ⟨C', hc'⟩ := hs
  have hzj : z ∈ H (Q.trace.time j) := fun hf => hzr (Q.run.2.faultyAt_mono hjr hf)
  exact ⟨j, att, ⟨C', hc'⟩, hjr.trans hrc,
    (FG.Record.createAtt_some (hr.cutLaw z j _ hc' hzj).1).1, hah, haT⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The native seed height** on the actual own step: a seed with
`HZ + 1 ≤` its height rises to `HZ + 2` at the proposal. The equal-height rows
are native (`final_seed_signatures`, `final_seed_row_delivery`); report
acquisition, the high-source cover and the reset inputs remain explicit, with
the delivery timing `gbar ≤ c`, `c + ΔF ≤ ts x` and the cover time `d` from
the proposal on. -/
theorem final_seed_height_native (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hsrc : Healing.Growing.HighSourceCover Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a)
    {u x : Nat} {c d : Time} {B Pr X : Blk Q.params}
    (hc : c < Q.params.ts x) (hxd : Q.params.ts x ≤ Q.deadline)
    (hg : AC.gbar Q.gst ≤ Q.params.ts x)
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts x)
    (hzd : Healing.cutZ Q.params.toParams Q.gst ≤ d) (hd : d ≤ Q.run.2.horizon)
    (hBs : B.slot = u) (hgap : u + S.δt ≤ x)
    {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x)
    (hpar : X.parent = some Pr.root)
    (hB : B ∈ (Q.trace.state p (q + 1)).fg.tree)
    (hBP : (Q.trace.state p (q + 1)).fg.Anc B Pr)
    (hhigh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
      ((Q.trace.state p (q + 1)).fg.σ B.root).h)
    (hcover :
      (∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
        ∃ r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
          Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
          R ∈ (Q.trace.state z r).fg.tree ∧
          Anc (Q.trace.HonestBlocksAt
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B R) ∨
      ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
        Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
        R ∈ (Q.trace.state z r).fg.tree ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B R ∧
        ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h)
    (hgc : AC.gbar Q.gst ≤ c)
    (hcx : c + (Q.run.1.ΔFG + (A.releaseGap : Time) * Q.run.1.ΔAC) ≤ Q.params.ts x)
    (hdx : Q.params.ts x ≤ d) :
    Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
      ((Q.trace.state p (q + 1 + 1)).fg.σ X.root).h :=
  final_seed_height_of_cover Q hsrc ha hqa hc hxd hg hR hzd hd hBs hgap hpX ho htq hpar hB hBP
    hhigh hcover
    (final_seed_rows_of_signatures Q hxd hpX ho htq hpar hBP
      (final_seed_signatures Q hsrc ha hqa hc hxd hg hR hzd hpX ho htq hpar hB hBP hhigh)
      (final_seed_row_delivery Q hxd hgc hcx hdx hpX ho htq))

end Consensus.Goldilocks.Dynasty.FinalProgress
end
