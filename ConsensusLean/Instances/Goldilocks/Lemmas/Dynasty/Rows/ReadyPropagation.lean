module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ReadyReadRecord
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Propagation

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Compose.Growing

/-- A native ready read retains either arm of an earlier adoption certificate.
Only the terminal reader's honesty is needed for propagation. -/
theorem native_ready_read_extends_of_adoption
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    (hnet : run.2.log.PSync run.2.point 0)
    (hinv : SleepyInvariantUpTo (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon)
    (hBK : CommitteeBoundsFrom (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      (voteK S (fun n => (P n).toFGPolicy) run.2) 0 run.2.horizon)
    {y : Fin (Fintype.card V)} {i j : Nat} {t c : Time}
    (hij : i ≤ j) (ht : 0 ≤ t) (htb : t ≤ run.2.horizon)
    (hc : 8 * (S.params (Model.pubOf run.1) hn).Δ ≤ c + 1)
    (hready : run.2.point.Ready c (run.2.key y) t)
    (hrp : Regimes.ReadPoint (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) j t)
    {B E : (goldilocksNode (S.params (Model.pubOf run.1) hn)).Blk}
    (hE : E ∈ (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun u => {x | run.2.key x ∉ run.2.faultyAt u}))
    (hEr : E.root =
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).ac.latestConfirmed)
    (hBE : Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun u => {x | run.2.key x ∉ run.2.faultyAt u})) B E ∨
      Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun u => {x | run.2.key x ∉ run.2.faultyAt u})) B
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.F) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    Anc (tr.HonestBlocksAt (fun u => {x | run.2.key x ∉ run.2.faultyAt u})) B
      (Regimes.readAfter tr y j t) := by
  dsimp only
  rw [native_ready_read_eq_record_at S P run hn hv hcol ahead hahead hb hnet hinv hBK
    ht htb hc hready hrp]
  have facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  exact SleepyKernel.record_or_F_extends_later facts.run facts.acRun facts.coherent
    facts.store hinv hij ht hrp.1 htb hready.1 hE hEr hBE

end Consensus.Goldilocks.Dynasty
end
