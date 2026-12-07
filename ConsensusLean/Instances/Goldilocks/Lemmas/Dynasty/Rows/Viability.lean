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
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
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

/-- Native store and source suppliers fill the five non-frontier arms of
the unchanged sleepy invariant. Frontier compatibility and vote extension
remain the two induction outputs, not primitive execution assumptions. -/
theorem native_sleepy_invariant_of_frontier {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (law) (labels) (proposer) (dg) (ini)
    (facts : Compose.Growing.SleepyKernel.Facts law labels run.2.horizon proposer dg
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) ini)
    (hcomp : ∀ C s C' s', Compose.Growing.OriginWithin
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) C s run.2.horizon →
      Compose.Growing.OriginWithin
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) C' s' run.2.horizon →
      Compatible ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) C C')
    (hvote : ∀ C s, Compose.Growing.OriginWithin
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) C s run.2.horizon →
      ∀ y i e, Compose.Growing.HVoteAt
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) y i e →
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ run.2.horizon →
        s < e.msg.slot → AC.VoteExtends
          ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
            (fun t => {y | run.2.key y ∉ run.2.faultyAt t})) e.msg C) :
    Compose.Growing.SleepyInvariantUpTo
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon := by
  refine ⟨hcomp, hvote, ?_, ?_, ?_, ?_, ?_⟩
  · intro y i t ht hi htb hy
    exact Compose.Growing.SleepyKernel.held_record_origin facts ht htb hi hy
  · intro y i t ht hi htb hy
    exact Compose.Growing.SleepyKernel.held_caches_on_chain facts ht htb hi hy
  · intro y i t ht hi htb hy l hl
    exact Compose.Growing.SleepyKernel.held_locks_on_chain facts ht htb hi hy hl
  · intro y i hy hi ℓ C hC
    exact Compose.Growing.SleepyKernel.source_on_chain facts hv.horizon_nonneg hy hi hC
  · intro y i t ht hi htb hy C s hC hCt
    exact native_held_origin_viable_read S P run hn hv hb law labels proposer dg ini facts
      ht htb hi hy (fun C' s' hC' => hcomp C s C' s' hC
        (hC'.within fun k hk => (hi k hk).trans htb)) hCt

section Sources

variable {V : Type} [Fintype V] [DecidableEq V]
  (S : Setup) (P : ∀ n, PolicyConfig n)
  (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
  (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
  (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
  (law) (labels) (proposer) (dg) (ini)
  (facts : Compose.Growing.SleepyKernel.Facts law labels run.2.horizon proposer dg
    (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
    (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) ini)

include hv hb facts

/-- A native crossing row supplies its actual source, held by its signer
before the reader's cut, with the original historical origin provenance. -/
theorem native_crossing_source
    {y : Fin (Fintype.card V)} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ run.2.horizon)
    (hi : ∀ q < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {E W : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hW : W ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.tree)
    (hEW : ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.Anc E W)
    (hlt : (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.σ E.root).h <
      (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.σ W.root).h) :
    ∃ (a : FG.Att (Fintype.card V)), ∃ k D, run.2.key a.val ∉ run.2.faultyAt t ∧ k < i ∧
      D ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state a.val k).fg.tree ∧
      (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state a.val k).fg.σ D.root).Th =
        (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.σ E.root).Th ∧
      (D.root = (S.params (Model.pubOf run.1) hn).genesisRoot ∨
        ∃ C s, Compose.Growing.OriginBefore
          (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
          (fun u => {v | run.2.key v ∉ run.2.faultyAt u}) C s i ∧
          Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
            (fun u => {v | run.2.key v ∉ run.2.faultyAt u})) D C) := by
  obtain ⟨Z, hZ, a, ha, hav, _, haT⟩ :=
    native_left_honest_row S P run hn hv hb y i t ht
      (fun q hq => by simpa only [projectedTrace_time] using hi q hq) hy hW hEW hlt
  have havt : run.2.key a.val ∉ run.2.faultyAt t := fun hf => hav (run.2.faultyAt_mono htb hf)
  obtain ⟨k, hki, D, E', hD, _, _, _, _, _, hDT, ho⟩ :=
    Compose.Growing.SleepyKernel.held_row_source facts ht htb hi hy hZ ha havt
  exact ⟨a, k, D, havt, hki, hD, hDT.trans haT, ho⟩

omit hv hb in
/-- Justification is genesis or has a row source retained in a bounded
signer store, using the existing cache witness at the held observation. -/
theorem native_justified_source
    {y : Fin (Fintype.card V)} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ run.2.horizon)
    (hi : ∀ q < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t) :
    ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.J.root =
      (S.params (Model.pubOf run.1) hn).genesisRoot ∨
    ∃ (a : FG.Att (Fintype.card V)), ∃ k D, run.2.key a.val ∉ run.2.faultyAt t ∧ k < i ∧
      D ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state a.val k).fg.tree ∧
      (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state a.val k).fg.σ D.root).Th =
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.J.root ∧
      (D.root = (S.params (Model.pubOf run.1) hn).genesisRoot ∨
        ∃ C s, Compose.Growing.OriginBefore
          (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
          (fun u => {v | run.2.key v ∉ run.2.faultyAt u}) C s i ∧
          Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
            (fun u => {v | run.2.key v ∉ run.2.faultyAt u})) D C) := by
  rcases facts.cacheHonest y i t t ht hi hy le_rfl htb _ (Or.inl rfl) with
      hg | ⟨v, hv, Z, hZ, a, ha, hav, haT⟩
  · exact Or.inl hg
  · obtain ⟨k, hki, D, E, hD, _, _, _, _, _, hDT, ho⟩ :=
      Compose.Growing.SleepyKernel.held_row_source facts ht htb hi hy hZ ha (hav ▸ hv)
    exact Or.inr ⟨a, k, D, hav ▸ hv, hki, hD, hDT.trans haT, ho⟩

end Sources

end Consensus.Goldilocks.Dynasty
end
