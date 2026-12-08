module
public import ConsensusLean.Dynamic.Statements

public section
namespace Consensus.Review

variable {V : Type} [Fintype V] [DecidableEq V]
  {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
  (F : Valset.DynamicShapeAdapter O Info V)
  (K : Valset.CapabilityContract Blocks.ProgressReq)

theorem dynamic_obligations_sufficient : DynamicObligationsSufficient F K := by
  sorry

theorem dynamic_obligations_sufficient_on (R : EnvPoint V → Prop) :
    DynamicObligationsSufficientOn F K R := by
  sorry

theorem dynamic_regimes_realizable (h : Valset.DynamicShapeObligations F K) :
    DynamicRegimesRealizable F K.base := by
  exact h.active

theorem dynamic_extraction_faithful (h : Valset.DynamicShapeObligations F K) :
    DynamicExtractionFaithful F := by
  exact h.fidelity

end Consensus.Review
end
