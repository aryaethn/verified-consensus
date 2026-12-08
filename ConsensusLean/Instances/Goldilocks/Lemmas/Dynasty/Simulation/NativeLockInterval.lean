module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A native lock survives an interval when each actual AC call keeps its
block viable, live and unmoved by unlock. Unlabelled cuts require no frame
witness. Honesty is needed only at the final reader's clock. -/
theorem projectedTrace_lock_keep_interval (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {i k : Nat}
    (hik : i ≤ k)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {l : AC.Lock}
    (hl : l ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).locks)
    (hkeep : ∀ j, i ≤ j → j < k →
      ∀ ell, (projectedTrace S epochOf rho hn).projAC.CallAt y j ell →
        l.LiveAt (S.params (pubOf E) hn) ((projectedTrace S epochOf rho hn).time j) ∧
        ∃ B ∈ ell.frame.tree, B.root = l.block ∧ ell.frame.viableAncestor B = B ∧
          (((S.params (pubOf E) hn).slot
              ((projectedTrace S epochOf rho hn).time j) : Int) - 1 ≤ l.slot ∨
            AC.unlockTarget (S.params (pubOf E) hn) ell.frame
              (AC.unlockView ((projectedTrace S epochOf rho hn).projAC.state y j) ell.frame
                ((projectedTrace S epochOf rho hn).time j) ell.call)
              (((S.params (pubOf E) hn).slot
                ((projectedTrace S epochOf rho hn).time j) : Int) - 1) B = B)) :
    l ∈ ((projectedTrace S epochOf rho hn).projAC.state y k).locks := by
  classical
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg k)
  suffices hh : ∀ j, i ≤ j → j ≤ k →
      l ∈ ((projectedTrace S epochOf rho hn).projAC.state y j).locks from hh k hik le_rfl
  intro j hij hjk
  induction j, hij using Nat.le_induction with
  | base => exact hl
  | succ j hij ih =>
    have hpre := ih (by omega)
    by_cases hc : ∃ ell, (projectedTrace S epochOf rho hn).projAC.CallAt y j ell
    · obtain ⟨ell, hc⟩ := hc
      have hjlt : j < k := by omega
      obtain ⟨hlive, B, hB, hBr, hva, hu⟩ := hkeep j hij hjlt ell hc
      have hc' := (Trace.upTo_callAt _).mpr ⟨hac.localRun.time_mono hjlt.le, hc⟩
      have hPhi := (AC.frameIn_of_callAt hr hy hc').1
      have hkept := AC.mem_step_locks_of_keep_view y ell.call hPhi
        (hac.localRun.time_nonneg j) hpre hlive hB hBr hva hu
      have he := hac.localRun.exec j ell hc.2
        (hc.1 ▸ (fun hf => hy (rho.faultyAt_mono (hac.localRun.time_mono hjlt.le) hf)))
      rw [hc.1] at he
      rw [he] at hkept
      have hnext : (projectedTrace S epochOf rho hn).projAC.state y (j + 1) =
          (projectedTrace S epochOf rho hn).projAC.post j := by
        simp only [Trace.state, hc.1, hc.2, ne_eq, reduceCtorEq, not_false_eq_true,
          and_self, ite_true]
      rw [hnext]
      exact hkept
    · have hno : ¬ ((projectedTrace S epochOf rho hn).projAC.node j = y ∧
          (projectedTrace S epochOf rho hn).projAC.label j ≠ none) := by
        rintro ⟨hn, hl⟩
        obtain ⟨ell, he⟩ := Option.ne_none_iff_exists'.mp hl
        exact hc ⟨ell, hn, he⟩
      simpa only [Trace.state, ite_eq_right hno] using hpre

end Consensus.Goldilocks.Dynasty.Simulation

end
