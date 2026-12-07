module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SourceLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftHonestRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.FrameWitness

public section

/-! # Native frozen vote-frame witnesses -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Compose.Growing

set_option backward.isDefEq.respectTransparency false in
/-- Native row certificates and their source labels instantiate frozen viability
on the original trace and historical honest-block universe. -/
theorem native_vote_frame_at {V : Type} [Fintype V] [DecidableEq V]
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
    ∀ {s y i ℓ e}, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ℓ e →
      e.msg.slot = s + 1 → tr.time i ≤ run.2.horizon →
    ∀ {B}, (∀ C j, OriginWithin tr H C j run.2.horizon → j ≤ s →
      Compatible (tr.HonestBlocksAt H) B C) →
    (∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) →
    B ∈ ℓ.frame.viableTree
      (AC.voterBlockTree (S.params (Model.pubOf run.1) hn) e.readPoint ℓ.frame (s + 1)) ∨
      Anc (tr.HonestBlocksAt H) B ℓ.frame.F := by
  dsimp only
  intro s y i ℓ e hy hc hs hib B hBc hw
  apply SleepyKernel.vote_frame_of_sources facts hKB hsync hBK hy hc hs hib ?_
    (native_vote_frame_sources S (fun n => (P n).toFGPolicy) run.2 hn hv
      proposer dg law run.2.horizon _ ini facts K hKB hBK.twoK hy hc hs hib) hBc hw
  intro E hE W hW hEW hlt
  obtain ⟨Z, hZ, a, ha, hav, _, haT⟩ :=
    native_left_honest_row S P run hn hv hb y i _ (facts.run.time_nonneg i)
      (fun q hq => by simpa only [projectedTrace_time] using facts.run.time_mono hq.le)
      hy hW hEW hlt
  exact ⟨Z, hZ, a, ha, (fun hf => hav (run.2.faultyAt_mono hib hf)), haT⟩

end Consensus.Goldilocks.Dynasty
end
