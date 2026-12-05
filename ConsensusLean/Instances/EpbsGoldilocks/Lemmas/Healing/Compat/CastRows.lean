module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SlotStartOwn
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- High attestation rows at a drained HEAD cast have counted sources on the carried line.
The slot-start ownership theorem supplies the local carrier at an early same-slot cast. -/
theorem castRowSources_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) :
    CastRowSources r g z (fun l n =>
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
        n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z) := by
  apply castRowSources_iff.mpr
  intro l n hl P _ _ a j _ hjz hlt _ hSources _ q hq hqa hqh st hst hf hlo hhi hP hFP _
  obtain ⟨Q, hA, hCH, hLines⟩ := hSources
  have hσ := jointLock_slot_ge (highLock_iff.mp hl.1).1
  have hΔ := r.1.ΔAC_pos
  have hg := g_le_floor g (4 * r.1.ΔAC) (by linarith)
  have hga : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := by
    refine hg.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact_mod_cast (show (g / (4 * r.1.ΔAC)).toNat + 3 ≤ a.slot - 1 by omega)
  exact ⟨Q, hCH.countedBefore,
    cast_rows_of_slot_start_proposal hv hnc hD (slotStart_block_own hv)
      (countedHonest_iff.mp hCH) hA hq hqa hqh hjz
      (by omega) hga hst hf hlo hhi hP hFP hLines, hLines⟩

end Consensus.EpbsGoldilocks

end
