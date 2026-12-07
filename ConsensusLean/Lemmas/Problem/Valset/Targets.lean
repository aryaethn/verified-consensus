module
public import ConsensusLean.Dynamic.Statements

public section
namespace Consensus.Review

variable {V : Type} [Fintype V] [DecidableEq V]
  {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
  (C : Valset.Advertisement V) (F : Valset.DynamicShapeAdapter O Info V C)
  (K : Valset.CapabilityContract Blocks.ProgressReq)

theorem dynamic_obligations_sufficient : DynamicObligationsSufficient C F K := by
  sorry

theorem dynamic_obligations_sufficient_on (R : EnvPoint V → Prop) :
    DynamicObligationsSufficientOn C F K R := by
  sorry

theorem dynamic_regimes_realizable (h : Valset.DynamicShapeObligations C F K) :
    DynamicRegimesRealizable C F K.base := by
  exact h.active

theorem dynamic_extraction_faithful (h : Valset.DynamicShapeObligations C F K) :
    DynamicExtractionFaithful C F := by
  exact h.fidelity

end Consensus.Review
end
