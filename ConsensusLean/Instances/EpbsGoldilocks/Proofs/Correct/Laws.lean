module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Correct
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Problem.Facts.Regimes

/-! # Laws, service and parameter admissibility for direct ePBS -/

public section

namespace Consensus.EpbsGoldilocks.Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- The laws hold on the unrestricted system. -/
theorem laws_unrestricted : (epbsSystem ep V).Laws := Model.sysOf_laws epbsSchema (epbsFamily ep) V

theorem laws : Laws ep V := by
  have h := laws_unrestricted (ep := ep) (V := V)
  exact ⟨fun r hv => h.trace r hv.1, h.convicts_mono, h.view_mono⟩

theorem serves : Serves := by
  exact Or.inl (by decide)

theorem contractAdmissible : ContractAdmissible ep := by
  intro _ _
  have h := Params.standard_admissible (catchUp := 19) (lag := 4 * ep.k + 6)
    (budget := 4 * ep.k - 5) (Idx := ℕ+) (heal := (epbsContract ep).params.heal)
    (latency := (epbsContract ep).params.latency) (by decide) (by have := ep.two_le_k; omega)
  exact ⟨h.catchUp_pos, h.θ_range, h.β_range, h.α_range, h.budget_pos⟩

end Consensus.EpbsGoldilocks.Correct

end
