module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeReportCandidate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.CandidateRenewal

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Native renewal histories feed the shared candidate kernel. The witness at
each completed update is a recent fast lock at the reader and its actual-frame
projection, not an assumed live candidate or a stock FG execution. -/
theorem projectedTrace_candidate_of_renewals (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {i u : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {A : Blk (S.params (pubOf E) hn)}
    (hlo : (S.params (pubOf E) hn).ts (u + 1 : Nat) +
      2 * (S.params (pubOf E) hn).Δ < (projectedTrace S epochOf rho hn).time i)
    (hrenew : ∀ r, u ≤ r → (S.params (pubOf E) hn).ts r +
        6 * (S.params (pubOf E) hn).Δ < (projectedTrace S epochOf rho hn).time i →
      ∃ j D CV, AC.FastUpdateAt (projectedTrace S epochOf rho hn).projAC y j r D CV ∧
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {z | rho.key z ∉ rho.faultyAt t})) A D ∧
        ∃ B X l, B ∈ ell.frame.viableTree ell.frame.tree ∧
          l ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).locks ∧
          X ∈ ell.frame.tree ∧ X.root = l.block ∧
          (ell.frame.viableAncestor X).root = B.root ∧ l.fast = true ∧ r ≤ l.slot ∧
          Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
            (fun t => {z | rho.key z ∉ rho.faultyAt t})) A B) :
    ∃ B ∈ AC.toFGCandidates (S.params (pubOf E) hn)
        ((projectedTrace S epochOf rho hn).projAC.state y i) ell.frame
        ((projectedTrace S epochOf rho hn).time i),
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t})) A B := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  let Viable := fun r (_ : Nat) (_ : Blk (S.params (pubOf E) hn)) =>
    ∃ B X l, B ∈ ell.frame.viableTree ell.frame.tree ∧
      l ∈ ((projectedTrace S epochOf rho hn).projAC.state y i).locks ∧
      X ∈ ell.frame.tree ∧ X.root = l.block ∧
      (ell.frame.viableAncestor X).root = B.root ∧ l.fast = true ∧ r ≤ l.slot ∧
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {z | rho.key z ∉ rho.faultyAt t})) A B
  apply Healing.Growing.candidate_of_renewal_suppliers hac.localRun.time_mono
    (hac.localRun.time_nonneg i) hlo Viable hrenew
  intro r j D CV _ _ _ _ hw hs
  obtain ⟨B, X, l, hb, hl, hx, hr, hp, hf, hrs, hab⟩ := hw
  exact ⟨B, projectedTrace_candidate_of_recent_lock S epochOf rho hn hv hcol hy
    hb hl hx hr hp hf (hs.trans (Nat.add_le_add_right hrs 2)), hab⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
