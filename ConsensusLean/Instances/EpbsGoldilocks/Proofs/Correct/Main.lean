module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Adequate
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealedSafe
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealthyLive
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Laws
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Nested
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Realizable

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

end Consensus.EpbsGoldilocks.Correct

end
