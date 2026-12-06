module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OwnProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Every successful native signing call emits a well-formed attestation;
no honesty or final-query restriction is needed. -/
theorem projectedTrace_sign_wellFormed
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (ha : (projectedTrace S P rho hn).SignAt y k a) : a.WellFormed := by
  obtain ⟨C, hc⟩ := ha
  have hl := (projectedTrace_cutStepWith S P rho hn hc).1
  rw [projectedTrace_state, project_eq] at hl
  exact native_attest_wellFormed (nativeTrace_store_reachable S P rho hn y k) hl

end Consensus.Goldilocks.Dynasty.Simulation
end
