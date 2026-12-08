module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SignedCache
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftReplay
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.Kernel.ReplayRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section

/-! # Historically authenticated rows from actual ancestor replay -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open ProtocolBlocks

set_option backward.isDefEq.respectTransparency false in
/-- A strict increase above a held ancestor retains an actual earlier honest
signature naming that ancestor's entry. No later signer honesty is required. -/
theorem native_left_signed_row {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    (y : Fin (Fintype.card V)) (i : Nat) (t : Time) (ht : 0 ≤ t)
    (hi : ∀ q < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {E C : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hC : C ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.tree)
    (hEC : ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.Anc E C)
    (hlt : (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.σ E.root).h <
      (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.σ C.root).h) :
    ∃ W ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.tree,
      ∃ a ∈ W.fgPayload,
        (∃ j < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).SignAt a.val j a ∧
          run.2.key a.val ∉ run.2.faultyAt
            ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j)) ∧
        a.h = (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.σ E.root).h ∧
        a.T =
          (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.σ E.root).Th := by
  let policy := fun n => (P n).toFGPolicy
  let gp : FGParams := { (S.params (Model.pubOf run.1) hn).toParams.fg with
    registry := policyRegistry (policy (Fintype.card V)) }
  let exe := FGExecution.dynasty gp
  have hr := Simulation.nativeTrace_store_reachable S policy run.2 hn y i
  have hC' := hC
  have hEC' := hEC
  rw [projectedTrace_state, Simulation.project_eq] at hC' hEC'
  obtain ⟨chain, pre, sc, se, hc, hp, he, hvc, hve, held, linked⟩ :=
    store_left_replay hr hC' hEC'
  have hvc' : exe.view sc =
      ((projectedTrace S policy run.2 hn).state y i).fg.σ C.root := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact hvc
  have hve' : exe.view se =
      ((projectedTrace S policy run.2 hn).state y i).fg.σ E.root := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact hve
  have held' : ∀ b ∈ chain, ∃ W ∈ ((projectedTrace S policy run.2 hn).state y i).fg.tree,
      Store.blockView AsChainShape.encodeAC W = b := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact held
  obtain ⟨b, hbmem, a, ha, hsigned, hah, haT⟩ :=
    Generic.ReplayRows.row_of_left_replay exe
      (fun a => ∃ j < i, (projectedTrace S policy run.2 hn).SignAt a.val j a ∧
        run.2.key a.val ∉ run.2.faultyAt ((projectedTrace S policy run.2 hn).time j))
      hc hp he (by
        intro p B st post hprefix hpre hstep hcross
        have hl : ParentLinked S.genesisRoot (p ++ [B]) := by
          obtain ⟨suf, hsuf⟩ := hprefix
          exact ((parentLinked_append _ _ _).mp (hsuf ▸ linked)).1
        exact Simulation.native_crossing_signed S P run hn hv hcol ahead hahead hb
          y i t ht hi hy ((FGExecution.dynasty_replay gp p).symm.trans hpre)
          hstep hcross hl (fun b hb => held' b (hprefix.subset hb)))
      (by rw [hve', hvc']; exact hlt)
  obtain ⟨W, hW, rfl⟩ := held' b hbmem
  exact ⟨W, hW, a, ha, hsigned, hve' ▸ hah, hve' ▸ haT⟩

end Consensus.Goldilocks.Dynasty
end
