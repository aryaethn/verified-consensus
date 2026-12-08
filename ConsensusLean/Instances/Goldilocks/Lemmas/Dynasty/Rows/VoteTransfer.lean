module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transfer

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

/-- Native committee faults are strictly fewer than historical honest voters,
by the shared count and native primitive execution facts. -/
theorem faults_lt_voters_of_native :
    let policy := fun n => (P n).toFGPolicy
    let tr := projectedTrace S policy run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    let sp := S.params (Model.pubOf run.1) hn
    ∀ {σ₀ : Nat}, CommitteeBoundsFrom tr H (voteK S policy run.2) σ₀ run.2.horizon →
    ∀ {s : Nat} {d : Time}, σ₀ ≤ s → sp.ts s + sp.Δ ≤ d → d ≤ run.2.horizon →
      d ≤ sp.ts s + 6 * sp.Δ →
      ((voteK S policy run.2).committee s ∩ (H d)ᶜ).ncard < (VotersAt tr H s d).ncard := by
  intro policy tr H sp σ₀ hBK s d hs h1 hdb h6
  have facts := native_sleepy_facts S P run hn hv hcol hobs
  exact SleepyKernel.faults_lt_voters facts.run facts.calendar facts.acRun
    (native_committeeFacts S policy run.2 hn hv hcol) hBK hs h1 hdb h6

/-- Native batch transfer retains the original historical block universe and
the existing viable-vote, carry, earlier-vote and live-lock premises. -/
theorem vote_extends_of_batch_of_native :
    let policy := fun n => (P n).toFGPolicy
    let tr := projectedTrace S policy run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    let sp := S.params (Model.pubOf run.1) hn
    ∀ {σ₀ : Nat}, CommitteeBoundsFrom tr H (voteK S policy run.2) σ₀ run.2.horizon →
    ∀ {s : Nat}, σ₀ ≤ s →
    ∀ {y i ℓ e}, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ℓ e →
      e.msg.slot = s + 1 → tr.time i ≤ run.2.horizon →
    ∀ {B : (goldilocksNode sp).Blk}, AC.ViableAtVote ℓ e (s + 1) B →
      (∀ x j e', j < i → HVoteAt tr H x j e' → e'.msg.slot = s →
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) →
      AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s
        {v | ∃ x j e', HVoteAt tr H x j e' ∧ e'.msg = v ∧ v.slot = s} →
      (∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i),
        Compatible (tr.HonestBlocksAt H) L B) →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  intro policy tr H sp σ₀ hBK s hs₀ y i ℓ e hy hc hs hib B hviab hall hcarry hlocks
  have facts := native_sleepy_facts S P run hn hv hcol hobs
  exact SleepyKernel.vote_extends_of_batch_at facts.run facts.calendar facts.acRun
    (native_committeeFacts S policy run.2 hn hv hcol) hBK hs₀ hy hc hs hib
    hviab hall hcarry hlocks

end Consensus.Goldilocks.Dynasty
end
