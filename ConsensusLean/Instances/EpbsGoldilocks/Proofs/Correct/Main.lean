module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Adequate
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Final
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealedSafe
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealthyLive
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Laws
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Nested
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.NonFraming
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Realizable
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepySafe
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalParent
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety

public section

namespace Consensus.EpbsGoldilocks.Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Assemble the restricted-system theorem once its remaining behaviour rows hold. -/
theorem correct_of_rows (nonFraming : NonFraming ep V) (finalMonotone : FinalMonotone ep V)
    (finalAccountable : FinalAccountable ep V) (healthyLive : HealthyLive ep V)
    (sleepySafe : SleepySafe ep V) (sleepyLive : SleepyLive ep V) (healedSafe : HealedSafe ep V)
    (persists : Persists ep V) : EpbsGoldilocksCorrect (V := V) ep := by
  intro hfg htimeout
  exact ⟨⟨laws, contractAdmissible hfg htimeout, serves, nonFraming, nested, finalMonotone,
    finalAccountable, healthyLive, sleepySafe, sleepyLive, healedSafe, persists⟩,
    adequate, realizable hfg htimeout⟩

/-- Assemble the five AC rows, building the finalized liveness read from the
four fixed anchors and their proof-side suppliers. -/
theorem correct_of_readPoints (nonFraming : NonFraming ep V) (finalMonotone : FinalMonotone ep V)
    (finalAccountable : FinalAccountable ep V) (service : RegimeService ep V)
    (localRead : LocalReadPoint ep V) (sleepy : SleepyLayer1 ep V)
    (healing : ACHealing ep V) (healthy : HealthyReadPoint ep V) (outage : OutageReadPoint ep V)
    (own : ∀ (r : (epbsSystem ep V).Run) g a z, FinalAnchorOwnAccept r g a z)
    (cover : ∀ (r : (epbsSystem ep V).Run) g a z, FinalAnchorReportCover r g a z)
    (cross : ∀ (r : (epbsSystem ep V).Run) g a z, FinalCrossedParent r g a z)
    (unan : ∀ (r : (epbsSystem ep V).Run) g a z, FinalOpeningHeads r g a z)
    (origin : ∀ (r : (epbsSystem ep V).Run) g a z, FinalOpeningOrigin r g a z)
    (line : ∀ (r : (epbsSystem ep V).Run) g a z, FinalOpeningLine r g a z)
    (gapTwo : ∀ (r : (epbsSystem ep V).Run) g a z, FinalGapTwoInputs r g a z)
    (parentLine : ∀ (r : (epbsSystem ep V).Run) g a z, FinalParentLine r g a z) :
    EpbsGoldilocksCorrect (V := V) ep := by
  intro hfg htimeout
  have seed (r : (epbsSystem ep V).Run) g a z : FinalAnchorSeed r g a z := by
    rw [finalAnchorSeed_iff]
    intro j Q i B run
    have hs := finalAnchorSeed_of_suppliers (cover r g a z) (cross r g a z)
      (unan r g a z).supply (origin r g a z).supply
      (fun u dr => healing.heal_after_reset r g a u z run.1 run.2.1 dr) (line r g a z).supply
    exact (finalAnchorSeed_iff r g a z).mp hs j Q i B run
  exact correct_of_rows nonFraming finalMonotone finalAccountable
    (healthyLive_of_anchor_steps htimeout healing healthy localRead own seed
      (fun r g a z => finalParentTransfer_of_line r (gapTwo r g a z) (parentLine r g a z))
      finalProposalRows (fun r g a z =>
        finalCloseRows_of_report_cover r (cover r g a z) (cross r g a z)
          (unan r g a z) (line r g a z)))
    (sleepySafe_of (SleepyRowInputs.of_layer1 sleepy service))
    (sleepyLive_of_readPoint service sleepy localRead)
    (healedSafe_of_readPoint htimeout healing healthy localRead)
    (persists_of_outageReadPoint service outage (confirmed_ledger_prefix_at_times localRead))
    hfg htimeout

end Consensus.EpbsGoldilocks.Correct

end
