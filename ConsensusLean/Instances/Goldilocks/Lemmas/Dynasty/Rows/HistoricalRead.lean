module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Healed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Read
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Record

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Compose.Growing

section Native

variable {V : Type} [Fintype V] [DecidableEq V]
  (S : Setup) (P : ∀ n, PolicyConfig n)
  (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
  (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
  (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
  (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)

include hv hcol hahead hb

/-- A native confirmed read stays below the historical origin chain, including
when its effective record falls back to the finalized cache. -/
theorem native_confirmed_read_on_chain_at
    (hinv : SleepyInvariantUpTo (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon)
    {y : Fin (Fintype.card V)} {i : Nat} {t : Time}
    (ht : 0 ≤ t) (hi : ∀ k < i,
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ t)
    (htb : t ≤ run.2.horizon) (hy : run.2.key y ∉ run.2.faultyAt t) (u : Time) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    (goldilocksNode (S.params (Model.pubOf run.1) hn)).confirmed
        (tr.state y i).ac (Node.frame (tr.state y i)) u ∈ tr.HonestBlocksAt H ∧
      OnOriginChainWithin tr H
        ((goldilocksNode (S.params (Model.pubOf run.1) hn)).confirmed
          (tr.state y i).ac (Node.frame (tr.state y i)) u) run.2.horizon := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  exact SleepyKernel.confirmed_read_on_chain_at facts.coherent facts.store hinv ht hi htb hy u

/-- Native confirmed reads at separate honest observations are compatible in
the historical universe, without requiring honesty at a common later cut. -/
theorem native_confirmed_reads_compatible_at
    (hinv : SleepyInvariantUpTo (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon)
    {y y' : Fin (Fintype.card V)} {i i' : Nat} {t t' : Time}
    (ht : 0 ≤ t) (hi : ∀ k < i,
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ t)
    (htb : t ≤ run.2.horizon) (hy : run.2.key y ∉ run.2.faultyAt t)
    (ht' : 0 ≤ t') (hi' : ∀ k < i',
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ t')
    (htb' : t' ≤ run.2.horizon) (hy' : run.2.key y' ∉ run.2.faultyAt t') (u u' : Time) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    Compatible (tr.HonestBlocksAt H)
      ((goldilocksNode (S.params (Model.pubOf run.1) hn)).confirmed
        (tr.state y i).ac (Node.frame (tr.state y i)) u)
      ((goldilocksNode (S.params (Model.pubOf run.1) hn)).confirmed
        (tr.state y' i').ac (Node.frame (tr.state y' i')) u') := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  exact SleepyKernel.read_compatible_at facts.coherent facts.store hinv
    ht hi htb hy ht' hi' htb' hy' u u'

/-- The native effective record extends along every bounded honest observation;
the actual AC writes and held-store geometry discharge the shared cut induction. -/
theorem native_effective_record_mono_at
    (hinv : SleepyInvariantUpTo (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon)
    {y : Fin (Fintype.card V)} {i j : Nat} {t : Time} (hij : i ≤ j)
    (ht : 0 ≤ t) (hj : ∀ k < j,
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ t)
    (htb : t ≤ run.2.horizon) (hy : run.2.key y ∉ run.2.faultyAt t) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    Anc (tr.HonestBlocksAt H)
      ((AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed).getD
        (Node.frame (tr.state y i)).F)
      ((AC.lookup (Node.frame (tr.state y j)) (tr.state y j).ac.latestConfirmed).getD
        (Node.frame (tr.state y j)).F) := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  exact SleepyKernel.effective_record_mono_at facts.run facts.acRun facts.coherent
    facts.store hinv hij ht hj htb hy

end Native
end Consensus.Goldilocks.Dynasty
end
