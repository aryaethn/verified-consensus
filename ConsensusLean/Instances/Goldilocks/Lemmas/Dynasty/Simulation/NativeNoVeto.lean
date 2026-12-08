module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockVeto
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance

public section

open Consensus Consensus.Goldilocks Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

namespace Consensus.Goldilocks.Dynasty.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

set_option backward.isDefEq.respectTransparency false in
/-- Native frame coherence turns historical lock compatibility into absence of a veto.
The compatibility history remains a separate obligation. -/
theorem projectedTrace_no_veto_of_lock_roots_compatible
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {k : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y k ell)
    {B : Blk (S.params (pubOf E) hn)} (hB : B ∈ ell.frame.tree)
    (hlocks : ∀ l ∈ ((projectedTrace S epochOf rho hn).projAC.state y k).locks,
      ∀ L ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t}), L.root = l.block →
        Compatible ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {z | rho.key z ∉ rho.faultyAt t})) L B) :
    ¬ AC.conflictsWithLock (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state y k).locks ell.frame
      ((projectedTrace S epochOf rho hn).time k) B := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg k)
  have hPhi := AC.frameIn_of_callAt hr hy ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩)
  exact AC.no_veto_of_lock_roots_compatible hPhi.1 hac.localRun.coherent hPhi.2 hB hlocks

end Consensus.Goldilocks.Dynasty.Simulation

end
