module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeDeadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.AgreeKernel
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.SuffixFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Ready
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native sleepy agreement from historical deadline certificates -/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Compose.Growing

set_option backward.isDefEq.respectTransparency false in
/-- Every historically honest same-slot vote names the actual native proposal,
under genesis synchrony and the sleepy invariant on the original universe. -/
theorem native_honest_votes_eq_proposal {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (Sys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
    (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P) ahead run)
    (hnet : run.2.log.PSync run.2.point 0)
    (hinv : SleepyInvariantUpTo (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) run.2.horizon)
    {K : AC.CommitteeDict (Fintype.card V)}
    (hKB : CommitteeFacts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) K)
    (hBK : CommitteeBoundsFrom (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) K 0 run.2.horizon)
    {B : Blk (S.params (Model.pubOf run.1) hn)} {s : Nat} (hs0 : 0 < s) (hBs : B.slot = s)
    {p : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf run.2.hash S.genesisRoot)
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) p q a B)
    (hta : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time a =
      (S.params (Model.pubOf run.1) hn).ts s)
    (hp : run.2.key p ∉ run.2.faultyAt
      ((S.params (Model.pubOf run.1) hn).ts s + (S.params (Model.pubOf run.1) hn).Δ))
    (hpp : p = NodeAsChainShape.CanonicalTrace.runProposer run.2 hn s)
    (hsb : (S.params (Model.pubOf run.1) hn).ts s ≤ run.2.horizon) :
    ∀ x j e, HVoteAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
        (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) x j e →
      e.msg.slot = s →
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time j ≤ run.2.horizon →
      e.msg.head = B.root := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun t => {x | run.2.key x ∉ run.2.faultyAt t}
  have sync := native_sleepyServiceBefore S (fun n => (P n).toFGPolicy) run.2 hn hv hcol hnet
  obtain ⟨i, ℓp, d, pay, hc, hcall, hd, hti, hPQ, _, hBp, hpay, k, _, hacc, htk⟩ :=
    ownProposalAt_honestProposal S (fun n => (P n).toFGPolicy) run.2 hn ho
      (by rw [hBs]; exact hta)
  rw [hBs] at hti htk
  change tr.time i = _ at hti
  change tr.time k = _ at htk
  have hib : tr.time i ≤ run.2.horizon := hti ▸ hsb
  have hpi : p ∈ H (tr.time i) := facts.run.antitone (by
    rw [hti]; linarith [(S.params (Model.pubOf run.1) hn).toParams.hΔ]) hp
  have hgen : (S.params (Model.pubOf run.1) hn).toParams.genesisBlock
      (goldilocksNode (S.params (Model.pubOf run.1) hn)).genesisPayload ∈ tr.HonestBlocksAt H := by
    refine ⟨p, i, tr.time i, facts.run.time_nonneg i,
      (fun _ h => facts.run.time_mono h.le), hpi, ?_⟩
    exact (facts.store.genesis p i (tr.time i) (facts.run.time_nonneg i) hib
      (fun _ h => facts.run.time_mono h.le) hpi).1
  obtain ⟨D, hsD, hDQ, hviab, hvot⟩ := native_proposal_pivot S P run hn hv hcol ahead hahead hb
    hnet hinv hKB hBK hs0 hBs ho hta hp hc hcall hd hti hPQ hib
  have deadline := fun y j ℓy e hy hcy hes htj hjb =>
    native_deadline_heads S P run hn hv hcol ahead hahead hb hnet hinv hKB hBK hs0 hp
      hacc htk hBs hc hcall hd hti hib hPQ (y := y) (j := j) (ℓy := ℓy) (e := e)
      hy hcy hes htj hjb
  refine SleepyKernel.honest_votes_eq_proposal_kernel facts.run facts.acRun hgen hp hBp hBs
    hc hd hti hPQ hsD hDQ ?_ (fun y j ℓy e hy hcy hjb hes _ =>
      hvot y j ℓy e hy hcy hjb hes) ?_ ?_ ?_
  · intro y j e hvote hes hjb hearly
    obtain ⟨hy, ℓy, hcy, hey⟩ := hVoteAt_iff.1 hvote
    have hcast : AC.CastAt tr.projAC y j ℓy e := ⟨hcy, hey⟩
    have hr := facts.acRun.upTo (facts.run.time_nonneg j)
    obtain ⟨C, hC, hCs, hhead⟩ := AC.cast_proposalU hr.localRun.toU hy
      (AC.upTo_castAt.mpr ⟨le_rfl, hcast⟩) (hes ▸ hearly)
    have hpk : p ∈ H (tr.time k) := facts.run.antitone (by
      rw [htk]; linarith [(S.params (Model.pubOf run.1) hn).toParams.hΔ]) hp
    obtain ⟨ℓB, hcB, hcallB⟩ := hacc
    have hcB' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hcB⟩
    have hBj := (AC.accept_new _ (facts.acRun.upTo (facts.run.time_nonneg k)).localRun hpk
      ⟨ℓB, hcB', hcallB⟩).1 ℓB hcB'
    obtain ⟨hΦy, hΦyU⟩ := SleepyKernel.frameIn_at facts.run facts.acRun hy hcy
    have hCg : C.root ≠ (S.params (Model.pubOf run.1) hn).genesisRoot := by
      intro hg
      have heq := facts.coherent.1 (hΦyU hC) hgen hg
      have hz := congrArg Block.slot heq
      simp only [Params.genesisBlock] at hz
      omega
    have hCp := facts.acRun.honest.proposer C ⟨y, j, ℓy, hy, hcy, hC⟩ hCg
    have heq : C = B := facts.acRun.honest.one_block y j ℓy C p k ℓB B hy hcy hC hpk hcB hBj
      (by
        rw [hCp, hCs, hes, ← hpp]
        apply facts.run.antitone _ hp
        exact max_le hearly.le (by
          change tr.time k ≤ _
          rw [htk]
          exact le_add_of_nonneg_right (S.params (Model.pubOf run.1) hn).toParams.hΔ.le))
      (by rw [hCp, hCs, hes, hBp, hpp]) ((hCs.trans hes).trans hBs.symm)
    exact heq ▸ hhead
  · intro y j ℓy e hy hcy hes hjb htj
    have heads := deadline y j ℓy e hy hcy hes htj hjb
    exact SleepyKernel.suffix_agree_at_with facts.run facts.acRun hgen sync facts.store
      hs0 hp hpp hc hcall hd hti hib hBp hBs hpay hPQ hsD hviab
      hy hcy hes htj hjb heads.1.1.1 heads.2.1
  · intro y j ℓy e hy hcy hes hjb htj
    exact (deadline y j ℓy e hy hcy hes htj hjb).1
  · intro y j ℓy e hy hcy hes hjb htj
    have heads := deadline y j ℓy e hy hcy hes htj hjb
    exact SleepyKernel.old_child_ineligible_at_with facts.run facts.acRun hgen sync facts.store
      hs0 hp hpp hc hcall hd hti hib hBp hBs hpay hPQ
      hy hcy hes htj hjb heads.1.1.1 (hviab d.head hDQ .refl) heads.2.2

end Consensus.Goldilocks.Dynasty

end
