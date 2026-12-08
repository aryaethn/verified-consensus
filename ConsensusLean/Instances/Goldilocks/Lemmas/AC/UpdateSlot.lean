module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The slot of an update

A slot's update time `t_s + 6Δ` lies in the next slot (`update_slot`). -/

namespace Consensus.Goldilocks.AC

/-- The update time `t_s + 6Δ` of slot `s` is in slot `s + 1`. -/
theorem update_slot (sp : ACParams) {s : Nat} : sp.slot (sp.ts s + 6 * sp.Δ) = s + 1 := by
  have hΔ := sp.toParams.hΔ
  have h6 : sp.ts s + 6 * sp.Δ = sp.ts ((s + 1 : Nat) : Int) + 2 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  rw [h6]
  exact slot_of_mem sp (s + 1) (by linarith) (by simp only [ACParams.ts]; push_cast; linarith)

end Consensus.Goldilocks.AC

end
