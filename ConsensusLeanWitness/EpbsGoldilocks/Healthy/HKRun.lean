module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.HK

@[expose] public section

/-! # Healthy kit: HK is a valid run without excuse

`RHof hz` is the run to the horizon `hz` as a run of the ePBS system, and `RH` is HK. Given the
kernel check `HKOkOf hz`, it is a valid execution (`hk_valid`) without a hash collision
(`hk_noExcuse`), and its world before every event is the simulated one (`stateBefore_hk`). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- The run to the horizon `hz` as a run of the system. -/
noncomputable abbrev RHof (hz : Nat) : (epbsSystem epH VH).Run := ⟨envH, runH (esOf hz) hz⟩

/-- HK as a run of the system. -/
noncomputable abbrev RH : (epbsSystem epH VH).Run := RHof 18

theorem vh_cases (v : VH) : v = 0 ∨ v = 1 := by revert v; decide

theorem selH_valid : baseH.SelValid := by
  intro r
  change (selection epH 2 r).Admits (selH r)
  cases r <;> simp only [SelSpec.Admits, selection, epH, selH]
  all_goals first | rfl | (split <;> rfl)

theorem hk_valid {hz : Nat} (h : HKOkOf hz) : (epbsSystem epH VH).Valid (RHof hz) := by
  obtain ⟨hs, hc, -, ⟨hsort, hnd, hin, hnr, htk⟩, -⟩ := h
  change (runH (esOf hz) hz).ExecutionValid
  exact {
    horizon_nonneg := Int.natCast_nonneg hz
    sorted := hsort
    nodup := hnd
    in_horizon := hin
    honest_only := fun _ _ => Finset.notMem_empty _
    tick_total := fun v t h0 h18 _ _ => by
      have ht : ((t.toNat : Nat) : Int) = t := Int.toNat_of_nonneg h0
      have hn : t.toNat < hz + 1 := by
        have : t ≤ hz := h18
        have := Int.toNat_le_toNat this
        simp at this
        omega
      rw [← ht]
      exact htk v t.toNat (List.mem_range.2 hn)
    tick_awake := fun _ _ _ => rfl
    deliver_awake := fun _ _ _ _ => rfl
    restart_at_wake := fun v t he => by
      have := hnr _ he
      cases this
    wake_restart := fun _ _ _ _ _ hw => by cases hw.2
    unforgeable := hk_unforgeable hs hc
    selValid := selH_valid
    credentials := hk_credentials hs hc }

theorem hk_noExcuse {hz : Nat} (h : HKOkOf hz) : ¬ (epbsSystem epH VH).Excuse (RHof hz) :=
  hk_noCollision h.1 h.2.1 h.2.2.1

theorem stateBefore_hk {hz : Nat} (h : HKOkOf hz) (i : Nat) :
    (runH (esOf hz) hz).stateBefore i = ndW (simW w0 ((esOf hz).take i)) := stateBefore_sim h.1 i

end Consensus.EpbsGoldilocks.Healthy

end
