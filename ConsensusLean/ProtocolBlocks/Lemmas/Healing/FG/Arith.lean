module
public import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Run
import ConsensusLean.Lemmas.Tactic.Linarith

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Healing/Arith.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Goldilocks.AC (ACParams gbar)
open Goldilocks.Healing (cutZ)

variable (sp : ACParams)

theorem cutZ_eq (g : Time) : cutZ sp.toParams g = sp.ts (sp.slot (gbar g) + 3 : Nat) :=
  sp.slotTime_eq _

/-- `c_z ≤ ḡ + 12Δ` (HR.1). -/
theorem cutZ_le (g : Time) : cutZ sp.toParams g ≤ gbar g + 12 * sp.Δ := by
  have hg : 0 ≤ gbar g := le_max_right g 0
  have h := (ts_le_iff_le_slot sp hg (sp.slot (gbar g))).mpr le_rfl
  rw [cutZ_eq]
  simp only [ACParams.ts] at h ⊢
  push_cast
  linarith

/-- From a readiness duration `c ≥ 9Δ`, the frame base `max ready 0 + 4Δ`, with
`ready = max g 0 + c + 1`, is past the snapshot call `c_z + Δ` (`snapshotCall_of_awake`). -/
theorem cutZ_add_lt_ready_add (g c : Time) (hc : 9 * sp.Δ ≤ c) :
    cutZ sp.toParams g + sp.Δ + 1 ≤ max (max g 0 + c + 1) 0 + 4 * sp.Δ := by
  have hz := cutZ_le sp g
  unfold gbar at hz
  linarith [le_max_left (max g 0 + c + 1) 0]

/-- `ḡ + 8Δ < c_z` (HR.3 (a)). -/
theorem lt_cutZ (g : Time) : gbar g + 8 * sp.Δ < cutZ sp.toParams g := by
  have h : ¬ sp.ts (sp.slot (gbar g) + 1 : Int) ≤ gbar g := fun h => by
    have hg : 0 ≤ gbar g := le_max_right g 0
    have := (ts_le_iff_le_slot sp hg _).mp h
    omega
  rw [cutZ_eq]
  simp only [ACParams.ts, not_le] at h ⊢
  push_cast at h ⊢
  linarith

/-- `ḡ` lies below every time at or after the high-origin cutoff `c_z`. -/
theorem gbar_le_of_cutZ_le {g t : Time} (h : cutZ sp.toParams g ≤ t) : gbar g ≤ t :=
  ((le_add_of_nonneg_right (mul_nonneg (Nat.ofNat_nonneg _) sp.toParams.hΔ.le)).trans
    (lt_cutZ sp g).le).trans h

end

end Consensus.ProtocolBlocks

end
