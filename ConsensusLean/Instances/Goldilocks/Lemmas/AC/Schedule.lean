module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.AC.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

/-! # Goldilocks AC: schedule arithmetic (F.1)

`slot(t) = ⌊t / 4Δ⌋` from time `0` on, and the facts of claims F.1 (a)–(c) about the AC's slot
times `t_s = 4Δs`: slot arithmetic, lock expiry constant on a slot, and joining. -/

namespace Consensus.Goldilocks.AC

variable (sp : ACParams)

theorem four_delta_pos : 0 < 4 * sp.Δ := by
  exact Consensus.ProtocolBlocks.four_delta_pos sp

/-- From time `0` on, `slot(t) = ⌊t / 4Δ⌋`. -/
theorem slot_eq {t : Time} (ht : 0 ≤ t) : (sp.slot t : Int) = t / (4 * sp.Δ) := by
  exact Consensus.ProtocolBlocks.slot_eq sp ht

/-- The slot of a time in `[t_s, t_{s+1})` is `s`. -/
theorem slot_of_mem (s : Nat) {t : Time} (h₁ : sp.ts s ≤ t) (h₂ : t < sp.ts (s + 1 : Nat)) :
    sp.slot t = s := by
  exact Consensus.ProtocolBlocks.slot_of_mem sp s h₁ h₂

theorem ts_le_iff {a b : Int} : sp.ts a ≤ sp.ts b ↔ a ≤ b := by
  exact Consensus.ProtocolBlocks.ts_le_iff sp

theorem ts_lt_iff {a b : Int} : sp.ts a < sp.ts b ↔ a < b := by
  exact Consensus.ProtocolBlocks.ts_lt_iff sp

/-- From time `0` on, a slot starts at or before `t` exactly when it is at most `slot(t)`. -/
theorem ts_le_iff_le_slot {t : Time} (ht : 0 ≤ t) (a : Int) : sp.ts a ≤ t ↔ a ≤ sp.slot t := by
  exact Consensus.ProtocolBlocks.ts_le_iff_le_slot sp ht a

/-- `slot(t)` is monotone from time `0` on. -/
theorem slot_mono {t t' : Time} (ht : 0 ≤ t) (h : t ≤ t') : sp.slot t ≤ sp.slot t' := by
  exact Consensus.ProtocolBlocks.slot_mono sp ht h

/-- **F.1 (a).** -/
theorem slot_arithmetic : SlotArithmetic sp := by
  exact Consensus.ProtocolBlocks.slot_arithmetic sp

/-- **F.1 (b).** -/
theorem lock_expiry : LockExpiry sp := by
  exact Consensus.ProtocolBlocks.lock_expiry sp

/-- **F.1 (c), joining.** -/
theorem joined_from : JoinedFrom sp := by
  exact Consensus.ProtocolBlocks.joined_from sp

end Consensus.Goldilocks.AC

end
