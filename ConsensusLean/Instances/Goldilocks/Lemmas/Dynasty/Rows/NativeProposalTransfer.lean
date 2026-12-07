module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeProposalOrigins
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalFrontier
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.FamilyMembers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.TransferLater
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Next-slot votes extend an actual native sleepy proposal -/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Compose.Growing

set_option backward.isDefEq.respectTransparency false in
/-- Native historical frame witnesses and same-slot unanimity feed the shared
later-transfer step, keeping the original historical block universe. -/
theorem native_votes_succ_extend_proposal {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (P : ∀ n, PolicyConfig n)
    (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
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
    (hsb : (S.params (Model.pubOf run.1) hn).ts s +
      (S.params (Model.pubOf run.1) hn).Δ ≤ run.2.horizon) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {x | run.2.key x ∉ run.2.faultyAt t}
    ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s + 1 → tr.time j ≤ run.2.horizon →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun t => {x | run.2.key x ∉ run.2.faultyAt t}
  have hΔ := (S.params (Model.pubOf run.1) hn).toParams.hΔ
  have ht0 : (S.params (Model.pubOf run.1) hn).ts s ≤ run.2.horizon := by linarith
  have hBU := projectedTrace_ownProposal_mem S (fun n => (P n).toFGPolicy) run.2 hn hv hcol
    ho (by rw [hBs]; exact hta) (by
      rw [hBs]
      exact facts.run.antitone (by linarith) hp)
  have hall := native_honest_votes_eq_proposal S P run hn hv hcol ahead hahead hb hnet hinv
    hKB hBK hs0 hBs ho hta hp hpp ht0
  have hslt : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
    intro x j e he hes
    obtain ⟨hy, ℓ, hc⟩ := hVoteAt_iff.mp he
    have hjb : tr.time j ≤ run.2.horizon := by
      have h := (SleepyKernel.cast_head_fcRoot_at facts.run facts.acRun hy hc).2
      rw [hes] at h
      exact h.trans hsb
    exact ⟨B, hBU, (hall x j e he hes hjb).symm, .refl⟩
  have hBc : ∀ C r, OriginWithin tr H C r run.2.horizon → r ≤ s →
      Compatible (tr.HonestBlocksAt H) B C := by
    intro C r hC hrs
    exact Or.inr (native_origins_anc_proposal S P run hn hv hcol ahead hahead hb hnet hinv
      hKB hBK hs0 hBs ho hta hp hpp hsb hC hrs)
  have sync := native_sleepyServiceBefore S (fun n => (P n).toFGPolicy) run.2 hn hv hcol hnet
  dsimp only
  intro x j
  induction j using Nat.strong_induction_on generalizing x with
  | _ j ih =>
    intro e he hes hjb
    obtain ⟨hy, ℓ, hc, hem⟩ := hVoteAt_iff.mp he
    exact SleepyKernel.later_transfer_step_at facts.run facts.calendar facts.acRun
      facts.coherent facts.store hKB (sync.toFrom_with facts.run) hBK
      (g := 0) (rL := 0) (rO := 0) (Nat.zero_le _) (by
        rw [add_zero]
        exact ts_natCast_nonneg _) hy ⟨hc, hem⟩ hes hjb
      (fun _ _ _ => Nat.zero_le _)
      (SleepyKernel.healed_compatible_of_origins facts.run facts.acRun facts.coherent hBc)
      (native_historical_vote_frame_at S P run hn hv hcol ahead hahead hb hKB sync hBK
        hy ⟨hc, hem⟩ hes hjb hBc)
      hslt
      (fun z k hk hz e' hc' hs' => ih k hk z e' (hVoteAt_iff.mpr ⟨hz, hc'⟩) hs'
        ((facts.run.time_mono hk.le).trans hjb))

end Consensus.Goldilocks.Dynasty

end
