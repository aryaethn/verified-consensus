module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Arith
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Execution-independent hand-over geometry

The continuation reads these seed fields, rather than a stock reset-premises
record. Reset-source production is separate from the finite frontier induction.
-/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

/-- The reset and geometric fields used by the continued healed frontier.
No stock execution or source-cover conclusion is stored in this interface. -/
structure HandoverCore {sp : ACParams} (tr : GoldilocksTrace sp)
    (H : Time → Set (Fin sp.n)) (g T : Time) (r σ : Nat) : Prop where
  reset : ∃ a, Healing.cutZ sp.toParams g < a ∧ r = Healing.cleanLabel sp a + sp.k + 2
  awake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ T → tr.awake y t
  catchRun : Healing.Growing.CatchRun tr H g (2 * sp.Δ)
  timing : sp.ts σ + 8 * sp.Δ ≤ T ∧ r + sp.k ≤ σ + 1 ∧ AC.gbar g + 20 * sp.Δ ≤ sp.ts r
  frontier : HealedOriginsBelow tr H g r (r + sp.k - 1) (σ + 1) T ∧
    HealedVotesBelow tr H g r (r + sp.k - 1) (σ + 1) T
  rows : ∀ y k att, y ∈ H (max (Healing.cutZ sp.toParams g) (tr.time k)) → tr.SignAt y k att →
    tr.time k ≤ T → Healing.Growing.HZ tr H g + 1 ≤ att.h →
    ∃ C s, HealedOrigin tr H g r (r + sp.k - 1) C s T ∧ ∃ E ∈ (tr.state y k).fg.tree,
      E.root = att.T ∧ Anc (tr.HonestBlocksAt H) E C
  seedHeld : ∃ x i j B, Healing.Growing.HighOrigin tr H g x i j B ∧ tr.time i ≤ T ∧
    ∀ y c (ell : ACLabel (goldilocksNode sp)), y ∈ H (tr.time c) → tr.projAC.CallAt y c ell →
      sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c → tr.time c ≤ T →
      Anc (tr.HonestBlocksAt H) ell.frame.F B → B ∈ ell.frame.tree

variable {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {g T : Time} {r σ : Nat}

/-- The call and drain times follow only from the reset floor and split-slot timing. -/
theorem handover_reset_timing {a : Time} (hca : Healing.cutZ sp.toParams g < a)
    (hr : r = Healing.cleanLabel sp a + sp.k + 2)
    (hσT : sp.ts σ + 8 * sp.Δ ≤ T) (hrσ : r + sp.k ≤ σ + 1) :
      r - sp.k - 3 = sp.slot a + 2 ∧
      a + sp.Δ < sp.ts (r - sp.k - 3 : Nat) ∧ AC.gbar g < a ∧
      sp.ts (r - sp.k - 3 : Nat) < sp.ts (r + sp.k : Nat) ∧ sp.ts (r + sp.k : Nat) ≤ T ∧
      Healing.drainTime sp a = sp.ts (r + sp.k : Nat) := by
  have hΔ := sp.toParams.hΔ
  have hgz := Healing.lt_cutZ sp g
  have ha0 : 0 ≤ a := by linarith [AC.gbar_nonneg g]
  have hsa : a < sp.ts ((sp.slot a : Int) + 1) := not_le.1 fun h => by
    have := (AC.ts_le_iff_le_slot sp ha0 _).1 h
    omega
  have hq : r - sp.k - 3 = sp.slot a + 2 := by rw [hr, Healing.cleanLabel_eq]; omega
  have hk := sp.two_le_k
  refine ⟨hq, ?_, by linarith, ?_, ?_, ?_⟩
  · rw [hq]
    have : sp.ts ((sp.slot a + 2 : Nat) : Int) = sp.ts ((sp.slot a : Int) + 1) + 4 * sp.Δ := by
      simp only [ACParams.ts]; push_cast; ring
    rw [this]
    linarith
  · exact (AC.ts_lt_iff sp).mpr (by push_cast; omega)
  · have h1 : sp.ts (r + sp.k : Nat) ≤ sp.ts (σ + 1 : Nat) :=
      (AC.ts_le_iff sp).mpr (by exact_mod_cast hrσ)
    have h2 : sp.ts ((σ + 1 : Nat) : Int) = sp.ts σ + 4 * sp.Δ := by
      simp only [ACParams.ts]; push_cast; ring
    linarith
  · rw [Healing.drainTime_eq, hr, Healing.cleanLabel_eq]
    congr 2
    omega

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
