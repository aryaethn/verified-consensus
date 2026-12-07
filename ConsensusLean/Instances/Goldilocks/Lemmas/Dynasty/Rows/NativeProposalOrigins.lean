module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeAgreement
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transfer
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Origins below an actual native sleepy proposal -/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Compose.Growing

set_option backward.isDefEq.respectTransparency false in
/-- Same-slot unanimity puts every bounded origin of an earlier or equal label
below the actual proposal, retaining the original historical block universe. -/
theorem native_origins_anc_proposal {V : Type} [Fintype V] [DecidableEq V]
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
      (S.params (Model.pubOf run.1) hn).Δ ≤ run.2.horizon)
    {C : Blk (S.params (Model.pubOf run.1) hn)} {r : Nat}
    (hC : OriginWithin (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) C r run.2.horizon)
    (hrs : r ≤ s) :
    Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {x | run.2.key x ∉ run.2.faultyAt t})) C B := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  have hΔ := (S.params (Model.pubOf run.1) hn).toParams.hΔ
  have ht0 : (S.params (Model.pubOf run.1) hn).ts s ≤ run.2.horizon := by linarith
  have hBU := projectedTrace_ownProposal_mem S (fun n => (P n).toFGPolicy) run.2 hn hv hcol
    ho (by rw [hBs]; exact hta) (by
      rw [hBs]
      exact facts.run.antitone (by linarith) hp)
  have hall := native_honest_votes_eq_proposal S P run hn hv hcol ahead hahead hb hnet hinv
    hKB hBK hs0 hBs ho hta hp hpp ht0
  rcases hrs.lt_or_eq with hlt | rfl
  · have hcount := SleepyKernel.faults_lt_voters facts.run facts.calendar facts.acRun hKB hBK
      (s := s) (Nat.zero_le _) le_rfl hsb (by linarith)
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt hcount).ne'
    obtain ⟨_, j, e, he, hes⟩ := votersAt_iff.mp hx
    obtain ⟨hy, ℓ, hc⟩ := hVoteAt_iff.mp he
    have hjb : tr.time j ≤ run.2.horizon := by
      have h := (SleepyKernel.cast_head_fcRoot_at facts.run facts.acRun hy hc).2
      rw [hes] at h
      exact h.trans hsb
    obtain ⟨D, hD, hDr, hCD⟩ := hinv.vote_extends C r hC x j e he hjb (by omega)
    exact facts.coherent.1 hD hBU (hDr.trans (hall x j e he hes hjb)) ▸ hCD
  · have sync := (native_sleepyServiceBefore S (fun n => (P n).toFGPolicy)
      run.2 hn hv hcol hnet).toFrom_with facts.run
    obtain ⟨x, j, e, he, hjb, hes, D, hD, hDr, hCD⟩ :=
      SleepyKernel.honest_supporter_at facts.run facts.calendar facts.acRun hKB sync hBK
        (Nat.zero_le _) (ts_natCast_nonneg _) hC
    exact facts.coherent.1 hD hBU (hDr.trans (hall x j e he hes hjb)) ▸ hCD

end Consensus.Goldilocks.Dynasty

end
