module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftReplay
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingRounds

public section

/-! # Honest rows from native ancestor replay

An actual increase above a held ancestor's entry retains a payload row naming
that entry, with signer honesty charged at the run horizon.
-/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open ProtocolBlocks

set_option backward.isDefEq.respectTransparency false in
/-- Native replay and the horizon budget supply an actual honest held row,
without an assumed row-existence or terminal post-state budget. -/
theorem native_left_honest_row {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (y : Fin (Fintype.card V)) (k : Nat) (t : Time) (ht : 0 ≤ t)
    (hk : ∀ q < k, (Simulation.nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {E C : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hC : C ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree)
    (hEC : ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.Anc E C)
    (hlt : (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ E.root).h <
      (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ C.root).h) :
    ∃ W ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.tree,
      ∃ att ∈ W.fgView.atts, run.2.key att.val ∉ run.2.faultyAt run.2.horizon ∧
        att.h =
          (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ E.root).h ∧
        att.T =
          (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y k).fg.σ E.root).Th := by
  obtain ⟨chain, pre, sc, se, hc, hp, he, hvc, hve, held, budget⟩ :=
    native_left_replay S P run hn hv hb y k t ht hk hy hC hEC
  let exe := FGExecution.dynasty
    { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P (Fintype.card V)).toFGPolicy }
  obtain ⟨b, hb, att, ha, hav, hah, haT⟩ :=
    Generic.honest_row_of_left_replay_with exe
      {v | run.2.key v ∉ run.2.faultyAt run.2.horizon} hc hp he budget
      (by rw [hve, hvc]; exact hlt)
  obtain ⟨W, hW, rfl⟩ := held b hb
  exact ⟨W, hW, att, ha, hav, hve ▸ hah, hve ▸ haT⟩

end Consensus.Goldilocks.Dynasty

end
