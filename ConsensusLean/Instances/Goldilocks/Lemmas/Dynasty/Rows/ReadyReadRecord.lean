module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ReadRecord
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.CommitteeBounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativePrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.ReadRecord
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Compose.Growing

/-- Native synchrony at genesis and the historical invariant discharge the
whole-record read sources. The completed latest-view count is charged at the
original read time, without an observation-budget hypothesis. -/
theorem native_read_eq_record_at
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
    {y : Fin (Fintype.card V)} {i L : Nat} {t : Time}
    (ht : 0 ≤ t) (htb : t ≤ run.2.horizon) (hy : run.2.key y ∉ run.2.faultyAt t)
    (hrp : Regimes.ReadPoint (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) i t)
    (hw : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).awake y t)
    (hj : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).JoinedAt y t)
    (hL : (L : Int) =
      (AC.latestView (S.params (Model.pubOf run.1) hn)
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).ac
        (Node.frame ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i)) t).2) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    Regimes.readAfter tr y i t =
      (AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed).getD
        (tr.state y i).fg.F := by
  let policy := fun n => (P n).toFGPolicy
  let tr := projectedTrace S policy run.2 hn
  let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
  have facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  have sync := Simulation.projectedTrace_sync_window_before S policy run.2 hn hv hcol
    hnet ht htb
  have hsync : SyncACWindowBefore (H t) ((tr.upTo t).HonestBlocks (H t)) 0 t
      (tr.projAC.upTo t) := by simpa only [AC.gbar, max_self] using sync
  have hcatch : CatchACWindowBefore (tr.projAC.upTo t) (H t)
      ((tr.upTo t).HonestBlocks (H t)) 0 (2 * (S.params (Model.pubOf run.1) hn).Δ) t := by
    constructor
    intro x hx q B hq hneg
    obtain ⟨_, hq⟩ := ACTrace.upTo_acceptAt.mp hq
    exact (not_lt_of_ge (facts.run.time_nonneg q) hneg).elim
  apply SleepyKernel.read_eq_record_at facts.run facts.calendar facts.acRun facts.coherent
    facts.store (Simulation.projectedTrace_sourceCalls S policy run.2 hn H run.2.horizon)
    hinv ht htb hy hrp hw hj ?_ hsync hcatch hL ?_
    (native_committeeFacts S policy run.2 hn hv hcol) hBK
  · rintro j ⟨x, due, hg⟩
    exact Simulation.projectedTrace_tick_first_call S policy run.2 hn hv _ _ hg
      ((projectedTrace_joined_iff S policy run.2 hn hv y t).mp hj)
  · simp only [AC.ACParams.ts]
    exact mul_nonneg (by linarith [(S.params (Model.pubOf run.1) hn).toParams.hΔ])
      (Int.natCast_nonneg L)

/-- Every ready native read equals its effective record, including startup
before the first completed vote window. No latest-label or joining input remains. -/
theorem native_ready_read_eq_record_at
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
    {y : Fin (Fintype.card V)} {i : Nat} {t c : Time}
    (ht : 0 ≤ t) (htb : t ≤ run.2.horizon)
    (hc : 8 * (S.params (Model.pubOf run.1) hn).Δ ≤ c + 1)
    (hready : run.2.point.Ready c (run.2.key y) t)
    (hrp : Regimes.ReadPoint (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) i t) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    Regimes.readAfter tr y i t =
      (AC.lookup (Node.frame (tr.state y i)) (tr.state y i).ac.latestConfirmed).getD
        (tr.state y i).fg.F := by
  let policy := fun n => (P n).toFGPolicy
  let tr := projectedTrace S policy run.2 hn
  let L := (AC.latestView (S.params (Model.pubOf run.1) hn)
    (tr.state y i).ac (Node.frame (tr.state y i)) t).2
  by_cases hL : 0 ≤ L
  · obtain ⟨hw, hj⟩ := native_ready_joined S policy run.2 hn hv hcol ht htb hc hready
    exact native_read_eq_record_at S P run hn hv hcol ahead hahead hb hnet hinv hBK
      ht htb hready.1 hrp hw hj (Int.toNat_of_nonneg hL)
  · have facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
    exact SleepyKernel.read_eq_record_of_latest_neg_at facts.run facts.acRun facts.coherent
      facts.store hinv ht htb hrp.1 hready.1 (lt_of_not_ge hL)

end Consensus.Goldilocks.Dynasty
end
