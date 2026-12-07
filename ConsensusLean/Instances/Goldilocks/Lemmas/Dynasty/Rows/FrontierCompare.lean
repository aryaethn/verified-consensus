module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.FrontierCompare

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Compose.Growing

variable {V : Type} [Fintype V] [DecidableEq V]
  (S : Setup) (P : ∀ n, PolicyConfig n)
  (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
  (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
  (hcol : ¬ run.2.HashCollision)
  (hobs : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)

include hv hcol hobs

/-- Native same-label origins use the shared comparison in the original
historical block universe, with primitive execution facts supplied internally. -/
theorem same_label_compatible_of_native :
    let policy := fun n => (P n).toFGPolicy
    let tr := projectedTrace S policy run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    let sp := S.params (Model.pubOf run.1) hn
    ∀ {a κ ΔF : Time}, SleepyServiceFrom tr H ΔF a κ run.2.horizon →
    ∀ {σ₀ : Nat}, CommitteeBoundsFrom tr H (voteK S policy run.2) σ₀ run.2.horizon →
    ∀ {C C' : (goldilocksNode sp).Blk} {s : Nat}, σ₀ ≤ s → a ≤ sp.ts s →
      OriginWithin tr H C s run.2.horizon → OriginWithin tr H C' s run.2.horizon →
      Compatible (tr.HonestBlocksAt H) C C' := by
  intro policy tr H sp a κ ΔF hsync σ₀ hBK C C' s hs ha hC hC'
  have facts := native_sleepy_facts S P run hn hv hcol hobs
  exact SleepyKernel.same_label_compatible_at facts.run facts.acRun
    (native_committeeFacts S policy run.2 hn hv hcol) hsync hBK hs ha hC hC'

/-- Native origin-frontier extension is the shared successor step, not a second
frontier induction or an additional endpoint premise. -/
theorem origins_below_succ_of_native :
    let policy := fun n => (P n).toFGPolicy
    let tr := projectedTrace S policy run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    let sp := S.params (Model.pubOf run.1) hn
    ∀ {a κ ΔF : Time}, SleepyServiceFrom tr H ΔF a κ run.2.horizon →
    ∀ {σ₀ : Nat}, CommitteeBoundsFrom tr H (voteK S policy run.2) σ₀ run.2.horizon →
    ∀ {g : Time} {rL rO s : Nat}, σ₀ ≤ s → a ≤ sp.ts s →
      HealedOriginsBelow tr H g rL rO s run.2.horizon →
      HealedVotesBelow tr H g rL rO s run.2.horizon →
      HealedOriginsBelow tr H g rL rO (s + 1) run.2.horizon := by
  intro policy tr H sp a κ ΔF hsync σ₀ hBK g rL rO s hs ha hP hV
  have facts := native_sleepy_facts S P run hn hv hcol hobs
  exact SleepyKernel.origins_below_succ_at facts.run facts.calendar facts.acRun facts.coherent
    (native_committeeFacts S policy run.2 hn hv hcol) hsync hBK hs ha hP hV

end Consensus.Goldilocks.Dynasty
end
