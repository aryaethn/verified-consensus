module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.ExpiryFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- At an honest native reader, a recent stored fast lock supplies a live
candidate without a separate expiry bound. Viability and the projected root
are checked in the actual reading frame. -/
theorem projectedTrace_candidate_of_recent_lock (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {Phi : AC.Frm (Fintype.card V) (List (FG.Att (Fintype.card V)))}
    {B X : Blk (S.params (pubOf E) hn)} {l : AC.Lock}
    (hb : B ∈ Phi.viableTree Phi.tree)
    (hl : l ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).locks)
    (hx : X ∈ Phi.tree) (hr : X.root = l.block)
    (hp : (Phi.viableAncestor X).root = B.root) (hf : l.fast = true)
    (hs : (S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).time i) ≤ l.slot + 2) :
    B ∈ AC.toFGCandidates (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state y i) Phi
      ((projectedTrace S epochOf rho hn).time i) := by
  let tr := (projectedTrace S epochOf rho hn).projAC
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hu := hac.localRun.upTo (hac.localRun.time_nonneg i)
  have hwf := AC.locksWF_state hu hac.vstart hy i
  rw [Trace.upTo_state tr y (fun k hk => hac.localRun.time_mono hk.le)] at hwf
  exact hwf.mem_toFGCandidates_iff.mpr ⟨hb, l, hl, X, hx, hr, hp, hf, hs⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
