module
public import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Healing/Outcome/Foundation.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- The drain time `R = t_{b+2k+2} = t_{slot(a)+2k+5}` (C1.2's `R_z`). -/
def drainTime (sp : ACParams) (a : Time) : Time := sp.ts (sp.slot a + 2 * sp.k + 5 : Nat)

theorem drainTime_eq (a : Time) : drainTime sp a = sp.ts (sp.slot a + 2 * sp.k + 5 : Nat) := by
  rfl

/-- A time `a ≥ 0` is before its drain time. -/
theorem lt_drainTime {a : Time} (ha0 : 0 ≤ a) : a < drainTime sp a := by
  have ha : a < sp.ts ((sp.slot a : Int) + 1) := not_le.1 fun h => by
    have := (ProtocolBlocks.ts_le_iff_le_slot sp ha0 _).1 h
    omega
  have hle : sp.ts ((sp.slot a : Int) + 1) ≤ drainTime sp a :=
    (ProtocolBlocks.ts_le_iff sp).2 (by push_cast; omega)
  exact ha.trans_le hle

end Consensus.ProtocolBlocks

end
