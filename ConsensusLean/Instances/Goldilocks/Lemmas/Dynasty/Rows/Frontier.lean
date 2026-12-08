module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.VoteFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Viability
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Healed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Frontier
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing

public section

/-! # The native healed frontier from genesis -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Compose.Growing

/-- Native row witnesses close the frozen-frame arm of the genesis frontier. -/
theorem native_frontier_at {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (law) (proposer) (dg) (ini)
    (facts : SleepyKernel.Facts law
      (Simulation.nativeEventLabels S (fun n => (P n).toFGPolicy) run.2 hn
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) proposer dg)
      run.2.horizon proposer dg
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) ini)
    {K : AC.CommitteeDict (Fintype.card V)}
    (hKB : CommitteeFacts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K)
    {ΔF : Time}
    (hsync : SleepyServiceBefore (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) ΔF run.2.horizon)
    (hBK : CommitteeBoundsFrom (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K 0 run.2.horizon) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {y | run.2.key y ∉ run.2.faultyAt t}
    ∀ g s, HealedOriginsBelow tr H g 0 0 s run.2.horizon ∧
      HealedVotesBelow tr H g 0 0 s run.2.horizon := by
  dsimp only
  intro g
  have svc : SleepyServiceFrom (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) ΔF 0 0 run.2.horizon :=
    ⟨hsync.deltaF, le_rfl,
    (fun x i v hx hv _ => hsync.message x i v hx hv (facts.run.time_nonneg i)),
    (fun x i B hx hB _ => hsync.acRelay x i B hx hB (facts.run.time_nonneg i)),
    (fun x i B hx hB _ => hsync.relay x i B hx hB (facts.run.time_nonneg i)),
    (fun _ i _ _ _ hi => absurd hi (not_lt.2 (facts.run.time_nonneg i))),
    (fun _ i _ _ _ hi => absurd hi (not_lt.2 (facts.run.time_nonneg i)))⟩
  refine SleepyKernel.frontier_at facts.run facts.calendar facts.acRun facts.coherent
    facts.store hKB svc hBK (s₀ := 0) (g := g) le_rfl le_rfl
    (by have := (S.params (Model.pubOf run.1) hn).toParams.hΔ
        simp only [add_zero, AC.ACParams.ts]; positivity)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _)
    (fun s _ hP y i ℓ e hy hc hs hib B j hBm hj hw => ?_)
    ⟨healedOriginsBelow_iff.2 fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      healedVotesBelow_iff.2 fun _ _ _ _ _ _ _ _ h₁ h₂ => by omega⟩
  exact native_vote_frame_at S P run hn hv hb law proposer dg ini facts hKB hsync hBK
    hy hc hs hib
    (fun C j' hC hj' => healedOriginsBelow_iff.1 hP B j C j' (by omega) (by omega)
      hBm (.of_origin (Nat.zero_le _) hC)) hw

/-- The native frontier and held-row suppliers establish all seven sleepy fields
on the original projected trace and historical honesty function. -/
theorem native_sleepy_invariant_at {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    (law) (proposer) (dg) (ini)
    (facts : SleepyKernel.Facts law
      (Simulation.nativeEventLabels S (fun n => (P n).toFGPolicy) run.2 hn
        (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) proposer dg)
      run.2.horizon proposer dg
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t})
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) ini)
    {K : AC.CommitteeDict (Fintype.card V)}
    (hKB : CommitteeFacts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K)
    {ΔF : Time}
    (hsync : SleepyServiceBefore (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) ΔF run.2.horizon)
    (hBK : CommitteeBoundsFrom (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) K 0 run.2.horizon) :
    SleepyInvariantUpTo (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) run.2.horizon := by
  have hF := native_frontier_at S P run hn hv hb law proposer dg ini facts hKB hsync hBK 0
  refine native_sleepy_invariant_of_frontier S P run hn hv hb law _ proposer dg ini facts ?_ ?_
  · intro C s C' s' hC hC'
    exact healedOriginsBelow_iff.1 (hF (max s s' + 1)).1 C s C' s' (by omega) (by omega)
      (.of_origin (Nat.zero_le _) hC) (.of_origin (Nat.zero_le _) hC')
  · intro C s hC y i e he hib hs
    exact healedVotesBelow_iff.1 (hF e.msg.slot).2 C s (.of_origin (Nat.zero_le _) hC)
      y i e he hib hs le_rfl

end Consensus.Goldilocks.Dynasty
end
