module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalSeedFrontier
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HandoverCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalSeedRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeCatchRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedLowFinal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.SeedCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ChainAccountability
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The native final-query hand-over core -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- The accepted bounded native suppliers assemble the execution-independent
hand-over core. Only the split-slot timing remains as geometric input. -/
theorem final_seed_core (Q : HealthyQueryAt S A V cfg M cap) {a T : Time} {r σ : Nat}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (haT : a ≤ T) (hTd : T ≤ Q.deadline)
    (hT : T ≤ Healing.drainTime Q.params a + 4 * Q.params.Δ)
    (hr : r = Healing.cleanLabel Q.params a + Q.params.k + 2)
    (hσ : Q.params.ts σ + 8 * Q.params.Δ ≤ T) (hrσ : r + Q.params.k ≤ σ + 1) :
    Compose.Growing.SleepyKernel.HandoverCore Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst T r σ := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  obtain ⟨_, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  have hca := Generic.selected_cutZ_lt_reset_of_geometry
    (heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision)
    (Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn _ Q.deadline)
    hrun.toLocalRun hz0 hzd hsnap ha (haT.trans hTd)
  change Healing.cutZ Q.params.toParams Q.gst < a at hca
  have timing := Compose.Growing.SleepyKernel.handover_reset_timing hca hr hσ hrσ
  obtain ⟨_, hnet, hboot, hawake, _⟩ := final_native_regime Q hTd
  have floors : Healing.Growing.healedLockFloor Q.params a = r ∧
      Healing.Growing.healedOriginFloor Q.params a = r + Q.params.k - 1 := by
    exact ⟨hr.symm, congrArg (fun u => u + Q.params.k - 1) hr.symm⟩
  have hΔ := Q.params.toParams.hΔ
  have ha0 : 0 ≤ a := by linarith [Healing.lt_cutZ Q.params Q.gst, AC.gbar_nonneg Q.gst]
  have hsa : a < Q.params.ts ((Q.params.slot a : Int) + 1) :=
    not_le.mp ((AC.ts_le_iff_le_slot Q.params ha0 _).not.mpr (by omega))
  have hrt : Q.params.ts r = Q.params.ts ((Q.params.slot a : Int) + 1) +
      4 * Q.params.Δ * (Q.params.k + 4) := by
    rw [hr, Healing.cleanLabel_eq]
    simp only [AC.ACParams.ts]
    push_cast
    ring
  refine ⟨⟨a, hca, hr⟩, hawake,
    Simulation.projectedTrace_catchRun S policy Q.run.2 Q.hn Q.valid Q.noCollision hnet hboot,
    ⟨hσ, hrσ, ?_⟩, ?_, final_seed_rows Q ha hTd hT, ?_⟩
  · rw [hrt]
    have hk : (2 : Time) ≤ Q.params.k := by exact_mod_cast Q.params.two_le_k
    nlinarith [Healing.lt_cutZ Q.params Q.gst]
  · simpa only [floors.1, floors.2] using final_seed_frontier Q ha haT hTd hT (σ + 1)
  · obtain ⟨x, i, j, B, ho, hi, _, held⟩ := final_seed_held Q ha haT hTd
    exact ⟨x, i, j, B, ho, hi.trans haT, fun y k ell hy hc hcall hkT hF =>
      held y k ell hy hc (timing.2.1.le.trans hcall) hkT hF⟩

set_option backward.isDefEq.respectTransparency false in
/-- A low reader retains the actual reset seed, including its pre-floor label
and the earlier seed-time holding cut. No quarantine is needed at the read. -/
theorem final_low_seed_held (Q : HealthyQueryAt S A V cfg M cap) {a T t : Time} {r σ i : Nat}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (haT : a ≤ T) (hTd : T ≤ Q.deadline)
    (hr : r = Healing.cleanLabel Q.params a + Q.params.k + 2)
    (core : Compose.Growing.SleepyKernel.HandoverCore Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst T r σ)
    {y : Fin Q.params.n} (ht0 : 0 ≤ t) (htd : t ≤ Q.deadline)
    (hi : ∀ k < i, Q.trace.time k ≤ t)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    (hcall : ∃ c < i, ∃ ell : ACLabel (goldilocksNode Q.params),
      Q.trace.projAC.CallAt y c ell ∧ Q.params.ts (r - Q.params.k - 3 : Nat) ≤ Q.trace.time c)
    (hlow : (Q.trace.state y i).fg.hj ≤ Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst) :
    ∃ x q l B, Healing.Growing.HighOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x q l B ∧
      Q.trace.time q ≤ a ∧ l < r ∧ Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) (Q.trace.state y i).fg.F B ∧
      B ∈ (Q.trace.state y i).fg.tree ∧ ∃ c < i,
        Q.trace.time c = Q.params.ts (r - Q.params.k - 3 : Nat) ∧
        B ∈ (Q.trace.state y c).fg.tree := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  obtain ⟨x, q, l, B, ho, hqa, hl, held⟩ := final_seed_held Q ha haT hTd
  have floors : l < r := by rw [hr, Healing.cleanLabel_eq]; omega
  have hFB := Generic.selected_low_finalized_below_origin_geometry G src hrun.toLocalRun
    (nativeChainAccountabilityFacts S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
      Q.observationBudget _) ht0 htd hi hy hlow ho (hqa.trans (haT.trans hTd))
  obtain ⟨_, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  have hca := Generic.selected_cutZ_lt_reset_of_geometry G src hrun.toLocalRun
    hz0 hzd hsnap ha (haT.trans hTd)
  have timing := Compose.Growing.SleepyKernel.handover_reset_timing hca hr
    core.timing.1 core.timing.2.1
  obtain ⟨hBi, hBc⟩ := Compose.Growing.SleepyKernel.held_seed_at_read hrun
    (Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn Q.valid _ _ _) core G
    (fun y c ell hy hc hcall => src.frame y c ell hy hc (Compose.projAC_callAt.mp hcall))
    (fun y c ell hy hc hlo hi hF => held y c ell hy hc (timing.2.1.le.trans hlo) hi hF)
    ht0 htd hi hy hcall hFB
  exact ⟨x, q, l, B, ho, hqa, floors, hFB, hBi, hBc⟩

end Consensus.Goldilocks.Dynasty.FinalProgress
end
