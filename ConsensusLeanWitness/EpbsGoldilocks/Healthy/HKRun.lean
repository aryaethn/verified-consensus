module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.HK

@[expose] public section

/-! # Healthy kit: HK is a valid run without excuse

`RH` is HK as a run of the ePBS system. Given the kernel check `HKOk`, it is a valid execution
(`hk_valid`) without a hash collision (`hk_noExcuse`), and its world before every event is the
simulated one (`stateBefore_hk`). -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- HK as a run of the system. -/
noncomputable abbrev RH : (epbsSystem epH VH).Run := ⟨envH, runH esH⟩

theorem vh_cases (v : VH) : v = 0 ∨ v = 1 := by revert v; decide

theorem selH_valid : baseH.SelValid := by
  intro r
  change (selection epH 2 r).Admits (selH r)
  cases r <;> simp only [SelSpec.Admits, selection, epH, selH]
  all_goals first | rfl | (split <;> rfl)

theorem hk_valid (h : HKOk) : (epbsSystem epH VH).Valid RH := by
  obtain ⟨hs, hc, -, ⟨hsort, hnd, hin, hnr, htk⟩, -⟩ := h
  change (runH esH).ExecutionValid
  exact {
    horizon_nonneg := by change (0 : Time) ≤ 18; decide
    sorted := hsort
    nodup := hnd
    in_horizon := hin
    honest_only := fun _ _ => Finset.notMem_empty _
    tick_total := fun v t h0 h18 _ _ => by
      have ht : ((t.toNat : Nat) : Int) = t := Int.toNat_of_nonneg h0
      have hn : t.toNat < 19 := by
        have : t ≤ 18 := h18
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

theorem hk_noExcuse (h : HKOk) : ¬ (epbsSystem epH VH).Excuse RH :=
  hk_noCollision h.1 h.2.1 h.2.2.1

theorem stateBefore_hk (h : HKOk) (i : Nat) :
    (runH esH).stateBefore i = ndW (simW w0 (esH.take i)) := stateBefore_sim h.1 i

end Consensus.EpbsGoldilocks.Healthy

end
