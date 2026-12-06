module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftHonestRow
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Viability

public section

/-! # Native full-read viability

Ancestor replay discharges the crossing-row input of the shared kernel.
Only configurations actually used on the replay path consume the budget.
-/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

set_option backward.isDefEq.respectTransparency false in
/-- Native honest rows supply full-read viability without a new row-existence
premise. Honesty is charged at the held observation, bounded by the horizon. -/
theorem native_held_origin_viable_read {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (law) (labels) (proposer) (dg) (ini)
    (facts : Compose.Growing.SleepyKernel.Facts law labels run.2.horizon proposer dg
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) ini)
    {y : Fin (Fintype.card V)} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ run.2.horizon)
    (hi : ∀ k < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {B : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hBc : ∀ C s, Compose.Growing.OriginBefore
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun u => {v | run.2.key v ∉ run.2.faultyAt u}) C s i →
      Compatible ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun u => {v | run.2.key v ∉ run.2.faultyAt u})) B C)
    (hBt : B ∈ (Goldilocks.Node.frame
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i)).tree) :
    let frame := Goldilocks.Node.frame
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i)
    frame.Anc B frame.F ∨ B ∈ frame.viableTree frame.tree := by
  apply Compose.Growing.SleepyKernel.held_origin_viable_read facts ht htb hi hy ?_ hBc hBt
  intro E hE W hW hEW hlt
  obtain ⟨Z, hZ, a, ha, hav, _, haT⟩ :=
    native_left_honest_row S P run hn hv hb y i t ht
      (fun q hq => by simpa only [projectedTrace_time] using hi q hq) hy hW hEW hlt
  exact ⟨Z, hZ, a, ha, (fun hf => hav (run.2.faultyAt_mono htb hf)), haT⟩

end Consensus.Goldilocks.Dynasty
end
