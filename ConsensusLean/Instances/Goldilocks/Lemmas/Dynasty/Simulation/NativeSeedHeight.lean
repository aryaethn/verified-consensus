module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeedHeight
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

set_option backward.isDefEq.respectTransparency false in
/-- The native seed step retains its installed configuration and full replay
state. Report cover, growth after a higher report, and placed rows remain
separate suppliers; no stock transition or predecessor finality is assumed. -/
theorem native_seed_height_of_reports
    {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (b : Time) :
    let policy := fun n => (P n).toFGPolicy
    let tr := projectedTrace S policy run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    let gp := (S.params (Model.pubOf run.1) hn).toParams.fg
    let E := FGExecution.dynasty { gp with registry := policyRegistry (policy _) }
    ∀ (p : Fin (Fintype.card V)) (k : Nat) (t c d : Time)
      (Q Pr X : Blk (S.params (Model.pubOf run.1) hn))
      (h : Nat),
    0 ≤ t → t ≤ b → c ≤ b → (∀ q < k, tr.time q ≤ t) → p ∈ H t →
    Q ∈ (tr.state p k).fg.tree → Pr ∈ (tr.state p k).fg.tree →
    X ∈ (tr.state p k).fg.tree → X.parent = some Pr.root →
    (tr.state p k).fg.Anc Q Pr → h + 1 ≤ ((tr.state p k).fg.σ Q.root).h →
    selectedBudget run.2
      (E.index (((Simulation.nativeTrace S policy run.2 hn).state p k).fg.chainState Pr.root)) d →
    ((∀ z ∈ H d, ∃ r R, Generic.ReportAt tr z r R ∧ tr.time r ≤ c ∧
        z ∈ H (tr.time r) ∧ R ∈ (tr.state z r).fg.tree ∧ Anc (tr.HonestBlocksAt H) Q R) ∨
      ∃ z r R, Generic.ReportAt tr z r R ∧ tr.time r ≤ c ∧ z ∈ H (tr.time r) ∧
        R ∈ (tr.state z r).fg.tree ∧ Anc (tr.HonestBlocksAt H) Q R ∧
        ((tr.state z r).fg.σ Q.root).h < ((tr.state z r).fg.σ R.root).h) →
    (∀ z r R, Generic.ReportAt tr z r R → tr.time r ≤ c → z ∈ H (tr.time r) →
      R ∈ (tr.state z r).fg.tree → Anc (tr.HonestBlocksAt H) Q R →
      ((tr.state z r).fg.σ Q.root).h < ((tr.state z r).fg.σ R.root).h →
      ((tr.state p k).fg.σ Q.root).h < ((tr.state p k).fg.σ Pr.root).h) →
    (∀ T ∈ (tr.state p k).fg.tree,
      T.root = ((tr.state p k).fg.σ Q.root).Th → (tr.state p k).fg.Anc T Q →
      ((tr.state p k).fg.σ T.root).h = ((tr.state p k).fg.σ Q.root).h →
      ((tr.state p k).fg.σ T.root).Th = T.root →
      ((tr.state p k).fg.σ Pr.root).h = ((tr.state p k).fg.σ Q.root).h →
      ∀ z ∈ H d, ∀ r R, Generic.ReportAt tr z r R → tr.time r ≤ c → z ∈ H (tr.time r) →
      R ∈ (tr.state z r).fg.tree → Anc (tr.HonestBlocksAt H) T R →
      ((tr.state z r).fg.σ R.root).h = ((tr.state p k).fg.σ T.root).h →
      z ∈ ((tr.state p k).fg.σ Pr.root).prog ∨ ∃ a ∈ X.fgPayload,
        a.val = z ∧ a.h = ((tr.state p k).fg.σ Pr.root).h ∧
          a.T = ((tr.state p k).fg.σ Pr.root).Th) →
    (((tr.state p k).fg.σ Pr.root).h = ((tr.state p k).fg.σ Q.root).h →
      ((tr.state p k).fg.σ Pr.root).ThSlot + gp.δt ≤ X.slot) →
    h + 2 ≤ ((tr.state p k).fg.σ X.root).h := by
  intro policy tr H gp E p k t c d Q Pr X h ht htb hcb hk hp hQ hPr hX hpar hQPr
    hhigh hbudget hcover hcross hrows hage
  have hPr' : Pr ∈ ((Simulation.nativeTrace S policy run.2 hn).state p k).fg.tree := by
    change Pr ∈ (tr.state p k).fg.tree at hPr
    rw [projectedTrace_state, Simulation.project_eq] at hPr
    exact hPr
  have hX' : X ∈ ((Simulation.nativeTrace S policy run.2 hn).state p k).fg.tree := by
    rw [projectedTrace_state, Simulation.project_eq] at hX
    exact hX
  have step := native_store_step S policy run.2 hn p k hPr' hX' hpar
  have view (r : Nat) :
      E.view (((Simulation.nativeTrace S policy run.2 hn).state p k).fg.chainState r) =
        (tr.state p k).fg.σ r := by
    rw [projectedTrace_state, Simulation.project_eq]
    rfl
  have block : E.block (Store.blockView AsChainShape.encodeAC X) = X.fgView := rfl
  have result := Generic.selected_seed_height_of_reports
    (heldStoreGeometry S policy run.2 hn b hv hcol)
    (selectedQuorumFacts S P run hn hv hcol hobs) E step hcb
    ((selectedQuorumFacts_liveBudget_iff S P run hn hv hcol hobs _ _).mpr hbudget)
    ht htb hk hp hQ hQPr hhigh (congrArg FG.ChainState.h (view Pr.root)) hcover
    (Simulation.projectedTrace_time_nonneg S policy run.2 hn hv)
    (fun _ _ h => Simulation.projectedTrace_time_mono S policy run.2 hn hv h.le) hcross
    (by
      simp only [view, block]
      exact hrows)
    (by
      simp only [view, block]
      exact hage)
  simpa only [view] using result

end Consensus.Goldilocks.Dynasty
end
