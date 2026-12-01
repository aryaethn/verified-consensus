module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.WindowAnchorRoute
import ConsensusLean.Lemmas.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

public section

/-! # Goldilocks Obligations: slot arithmetic of the anchor gap

`c` slots after `s` the slot time is `4Δ·c` later (`ts_add_gap`). The anchor steps
at gap `c` are `anchorSteps_gap_at` (`Growing/Obligations/Healthy/AnchorStepsGap`). -/

namespace Consensus.Goldilocks.Obligations
open AsChainShape Simulation

open AC (ACParams Payload gbar)

variable {sp : ACParams}

/-! ## Arithmetic of the gap -/

/-- `c` slots after `s`, the slot time is `4Δ·c` later. -/
theorem ts_add_gap (s c : Nat) : sp.ts (s + c : Nat) = sp.ts s + 4 * sp.Δ * c := by
  simp only [ACParams.ts]; push_cast; ring

end Consensus.Goldilocks.Obligations

end
