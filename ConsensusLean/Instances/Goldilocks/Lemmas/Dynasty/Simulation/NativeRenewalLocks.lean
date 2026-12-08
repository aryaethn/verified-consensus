module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportCandidate
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockKeepStep
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.FastUpdateSelection
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockFloorStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Native update selection uses its actual well-formed frame. Confirmation,
the fast test and absence of a veto remain separate history obligations. -/
theorem projectedTrace_fast_update_of_unvetoed (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {k s : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hu : AC.UpdateAt (projectedTrace S epochOf rho hn).projAC y k s ell)
    {C A : Blk (S.params (pubOf E) hn)}
    (hconf : AC.getConfirmation (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state y k) ell.frame s = some C)
    (hAt : A ∈ ell.frame.tree) (hAg : A.root ≠ (S.params (pubOf E) hn).genesisRoot)
    (hAC : ell.frame.Anc A C)
    (hnv : ¬ AC.conflictsWithLock (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state y k).locks ell.frame
      ((projectedTrace S epochOf rho hn).time k) A)
    (hfast : AC.FastTest (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state y k) ell.frame s A) :
    ∃ D CV, AC.FastUpdateAt (projectedTrace S epochOf rho hn).projAC y k s D CV ∧
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t})) A D := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg k)
  have hc := (Trace.upTo_callAt _).mpr ⟨le_rfl, hu.1⟩
  exact AC.fast_update_of_unvetoed (AC.frameIn_of_callAt hr hy hc)
    hu hconf hAt hAg hAC hnv hfast

/-- An actual native AC call preserves its fast floor in the supplied frame.
Transport into the next reader's frame is a separate viability obligation. -/
theorem projectedTrace_fast_floor_post (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {k j m : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y k ell)
    {A : Blk (S.params (pubOf E) hn)}
    (hAt : A ∈ ell.frame.tree) (hva : ell.frame.viableAncestor A = A)
    (hm : (S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time k) ≤ m)
    (hu : ((S.params (pubOf E) hn).slot
        ((projectedTrace S epochOf rho hn).time k) : Int) - 1 ≤ j ∨
      AC.unlockTarget (S.params (pubOf E) hn) ell.frame
        (AC.unlockView ((projectedTrace S epochOf rho hn).projAC.state y k) ell.frame
          ((projectedTrace S epochOf rho hn).time k) ell.call)
        (((S.params (pubOf E) hn).slot
          ((projectedTrace S epochOf rho hn).time k) : Int) - 1) A = A)
    (hfloor : ∃ l ∈ ((projectedTrace S epochOf rho hn).projAC.state y k).locks,
      l.slot = j ∧ l.fast = true ∧ m ≤ l.expiry ∧
      ∃ B ∈ ell.frame.tree, B.root = l.block ∧ ell.frame.Anc A B) :
    ∃ l ∈ ((projectedTrace S epochOf rho hn).projAC.post k).locks,
      l.slot = j ∧ l.fast = true ∧ m ≤ l.expiry ∧
      ∃ B ∈ ell.frame.tree, B.root = l.block ∧ ell.frame.Anc A B := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg k)
  have hc' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  have hPhi := (AC.frameIn_of_callAt hr hy hc').1
  have he := hac.localRun.exec k ell hc.2 (hc.1 ▸ hy)
  rw [hc.1] at he
  have hf := AC.exists_step_locks_fastFloor y ell.call hPhi
    (hac.localRun.time_nonneg k) hAt hva hm hu hfloor
  rw [he] at hf
  exact hf

end Consensus.Goldilocks.Dynasty.Simulation

end
