module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeUpdater
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OriginAdopt
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native sleepy updates adopt an actual proposal -/

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape Compose.Growing

set_option backward.isDefEq.respectTransparency false in
/-- The slot's own update confirms a block extending the actual native proposal:
its `Σ.F` is below the proposal and every historically honest same-slot vote names it. -/
private theorem native_update_confirms_proposal {V : Type} [Fintype V] [DecidableEq V]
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
    {y : Fin (Fintype.card V)} {i : Nat}
    {ℓ : ACLabel (goldilocksNode (S.params (Model.pubOf run.1) hn))}
    (hy : run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i))
    (hu : AC.UpdateAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y i s ℓ)
    (hib : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ run.2.horizon) :
    ∃ D, AC.getConfirmation (S.params (Model.pubOf run.1) hn)
        ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).ac ℓ.frame s =
          some D ∧
      Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun t => {x | run.2.key x ∉ run.2.faultyAt t})) B D := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let H := fun t => {x | run.2.key x ∉ run.2.faultyAt t}
  let sp := S.params (Model.pubOf run.1) hn
  have hΔ := sp.toParams.hΔ
  have hti : tr.time i = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have hsb : sp.ts s + sp.Δ ≤ run.2.horizon := by
    change tr.time i ≤ _ at hib
    linarith
  have hFP := native_updater_F_anc_of_compatible S (fun n => (P n).toFGPolicy) run hn hv hcol
    hBs hy hu (native_updater_F_compatible_proposal S P run hn hv hcol ahead hahead hb hnet
      hinv hKB hBK hs0 hBs ho hta hp hpp hy hti hib)
  have hBU := projectedTrace_ownProposal_mem S (fun n => (P n).toFGPolicy) run.2 hn hv hcol
    ho (by rw [hBs]; exact hta) (by
      rw [hBs]
      exact facts.run.antitone (by linarith) hp)
  have hall := native_honest_votes_eq_proposal S P run hn hv hcol ahead hahead hb hnet hinv
    hKB hBK hs0 hBs ho hta hp hpp (by linarith)
  have hext : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
    intro x j e he hes
    obtain ⟨hx, ℓx, hc⟩ := hVoteAt_iff.mp he
    have hjb : tr.time j ≤ run.2.horizon := by
      have h := (SleepyKernel.cast_head_fcRoot_at facts.run facts.acRun hx hc).2
      rw [hes] at h
      exact h.trans hsb
    exact ⟨B, hBU, (hall x j e he hes hjb).symm, .refl⟩
  have sync := native_sleepyServiceBefore S (fun n => (P n).toFGPolicy) run.2 hn hv hcol hnet
  exact SleepyKernel.update_confirms_extended_from facts.run facts.calendar facts.acRun
    facts.coherent facts.store (sync.toFrom_with facts.run) hKB hBK hy hu hib (Nat.zero_le _)
    (ts_natCast_nonneg _) (by rw [zero_add]; exact add_nonneg (ts_natCast_nonneg _) (by linarith))
    hFP hext

set_option backward.isDefEq.respectTransparency false in
/-- **Native adoption certificate.** Every update of a slot `s' ≥ s` by a node
honest at its cut leaves its record or `Σ.F` above the actual native proposal of
slot `s`. A later slot uses the confirmation of any honest slot-`s` update as an
origin, on the original historical block universe. -/
theorem native_update_adopts_proposal {V : Type} [Fintype V] [DecidableEq V]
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
    (hwit : ∃ x k ℓx, run.2.key x ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time k) ∧
      AC.UpdateAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC x k s ℓx)
    {y : Fin (Fintype.card V)} {i s' : Nat}
    {ℓ : ACLabel (goldilocksNode (S.params (Model.pubOf run.1) hn))} (hss : s ≤ s')
    (hy : run.2.key y ∉ run.2.faultyAt
      ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i))
    (hu : AC.UpdateAt (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).projAC y i s' ℓ)
    (hib : (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time i ≤ run.2.horizon) :
    let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
    let H := fun t => {x | run.2.key x ∉ run.2.faultyAt t}
    ∃ E ∈ tr.HonestBlocksAt H, E.root = (tr.state y (i + 1)).ac.latestConfirmed ∧
      (Anc (tr.HonestBlocksAt H) B E ∨ Anc (tr.HonestBlocksAt H) B (tr.state y (i + 1)).fg.F) := by
  let facts := native_sleepy_historicalFacts S P run hn hv hcol ahead hahead hb
  let tr := projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn
  let sp := S.params (Model.pubOf run.1) hn
  have hΔ := sp.toParams.hΔ
  dsimp only
  rcases hss.lt_or_eq with hlt | rfl
  · obtain ⟨x, k, ℓx, hx, hux⟩ := hwit
    have hkb : tr.time k ≤ run.2.horizon := by
      have hk : tr.time k = sp.ts s + 6 * sp.Δ := hux.2.2.1
      have hi : tr.time i = sp.ts s' + 6 * sp.Δ := hu.2.2.1
      have := (AC.ts_le_iff sp).2 (show (s : Int) ≤ s' by exact_mod_cast hlt.le)
      change tr.time i ≤ _ at hib
      linarith
    obtain ⟨D, hC, hBD⟩ := native_update_confirms_proposal S P run hn hv hcol ahead hahead hb
      hnet hinv hKB hBK hs0 hBs ho hta hp hpp hx hux hkb
    have hDo : OriginWithin tr (fun t => {x | run.2.key x ∉ run.2.faultyAt t}) D s
        run.2.horizon := originWithin_iff.mpr ⟨x, k, _, hx, hkb, Or.inl ⟨ℓx, hux, by
          rw [SleepyKernel.projAC_state_at facts.run hx]; exact hC, rfl⟩⟩
    have hDU := (SleepyKernel.frameIn_at facts.run facts.acRun hx hux.1).2
      (AC.deepest_mem hC).1.1
    have sync := native_sleepyServiceBefore S (fun n => (P n).toFGPolicy) run.2 hn hv hcol hnet
    obtain ⟨E, hE, hEr, hDE⟩ := SleepyKernel.update_adopts_origin_at facts.run facts.calendar
      facts.acRun facts.coherent facts.store hinv (sync.toFrom_with facts.run) hKB hBK hDo hDU
      hy hu hib hlt (Nat.zero_le _) (ts_natCast_nonneg _)
      (by rw [zero_add]; exact add_nonneg (ts_natCast_nonneg _) (by linarith))
    exact ⟨E, hE, hEr, hDE.imp hBD.trans hBD.trans⟩
  · obtain ⟨D, hC, hBD⟩ := native_update_confirms_proposal S P run hn hv hcol ahead hahead hb
      hnet hinv hKB hBK hs0 hBs ho hta hp hpp hy hu hib
    obtain ⟨E, hE, hEr, hBE⟩ := SleepyKernel.update_adopts_confirmation_at facts.run hy hu hC
      (SleepyKernel.result_not_vetoed_at facts.run facts.coherent facts.store hinv hy hu hib hC)
      hBD
    exact ⟨E, (SleepyKernel.frameIn_at facts.run facts.acRun hy hu.1).2 hE, hEr, Or.inl hBE⟩

end Consensus.Goldilocks.Dynasty

end
