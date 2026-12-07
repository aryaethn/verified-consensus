module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.StopCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.VoterWalk
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Same-slot agreement from deadline walk certificates

The first-vote induction uses selected execution and AC laws. Early agreement and
the deadline pivot, suffix, membership and old-child certificates are supplied separately.
-/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}
  {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- The accepted honest proposal is the only eligible child of its parent at a vote. -/
theorem stop_at_parent_with
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hgen : sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈ tr.HonestBlocksAt H)
    {p : Fin sp.n} {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hp : p ∈ H (sp.ts s + sp.Δ)) (hPp : P.proposer = p) (hPs : P.slot = s)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} (hPQ : P.parent = some d.head.root)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {ℓy : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j ℓy e) (hes : e.msg.slot = s)
    (hvt : P ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s))
    (hold : ∀ B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s),
      B.parent = some d.head.root → B.slot < s →
      ¬ AC.headEligible sp ℓy.frame (tr.time j)
        (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B) :
    (P ∈ {B | B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s) ∧
        B.parent = some d.head.root ∧ AC.headEligible sp ℓy.frame (tr.time j)
          (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B} ∧
      ∀ B ∈ {B | B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s) ∧
          B.parent = some d.head.root ∧ AC.headEligible sp ℓy.frame (tr.time j)
            (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B}, B = P) ∧
    ¬ ∃ C, AC.IsBest sp
      (AC.headScore sp ℓy.frame (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1))
      {B | B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s) ∧
        B.parent = some P.root ∧ AC.headEligible sp ℓy.frame (tr.time j)
          (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B} C := by
  have hU := acRun.localRun.coherent
  have hΦU := (frameIn_at run acRun hy hcy.1).2
  have hng : ∀ B ∈ ℓy.frame.tree, B.parent ≠ none → B.root ≠ sp.genesisRoot := by
    intro B hBt hpar hg
    have heq := hU.1 (hΦU hBt) hgen hg
    exact hpar (heq ▸ (by simp [Params.genesisBlock]))
  have htj : tr.time j ≤ sp.ts s + sp.Δ := hes ▸ (cast_head_fcRoot_at run acRun hy hcy).2
  have hpj : P.proposer ∈ H (tr.time j) := hPp ▸ run.antitone htj hp
  exact AC.stop_core (acRun.upTo (run.time_nonneg j)) hy
    (AC.upTo_castAt.2 ⟨le_rfl, hcy⟩) hes hPs hPQ hpj hng hvt hold

/-- All honest votes name the proposal, from early agreement and deadline walk certificates. -/
theorem honest_votes_eq_proposal_kernel
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hgen : sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈ tr.HonestBlocksAt H)
    {b : Time} {p : Fin sp.n} {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hp : p ∈ H (sp.ts s + sp.Δ)) (hPp : P.proposer = p) (hPs : P.slot = s) {i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hPQ : P.parent = some d.head.root)
    {D : AC.Blk sp.n (List (FG.Att sp.n))} (hsD : ℓp.frame.Anc d.start D)
    (hDQ : ℓp.frame.Anc D d.head)
    (hearly : ∀ y j e, HVoteAt tr H y j e → e.msg.slot = s → tr.time j ≤ b →
      tr.time j < sp.ts s + sp.Δ → e.msg.head = P.root)
    (hvot : ∀ y j ℓy e, y ∈ H (tr.time j) → AC.CastAt tr.projAC y j ℓy e → tr.time j ≤ b →
      e.msg.slot = s → tr.time j = sp.ts s + sp.Δ →
      (∀ x j' e', j' < j → HVoteAt tr H x j' e' → e'.msg.slot = s → e'.msg.head = P.root) →
      ∃ X, (X = P ∨ (ℓp.frame.Anc D X ∧ ℓp.frame.Anc X d.head)) ∧
        ℓy.frame.Anc (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) X ∧
        ℓy.frame.Anc X (AC.getHead sp e.readPoint ℓy.frame (tr.time j)
          (ℓy.frame.viableTree (AC.voteDomain sp e.readPoint ℓy.frame s))
          (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1)))
    (hsuf : ∀ y j ℓy e, y ∈ H (tr.time j) → AC.CastAt tr.projAC y j ℓy e → e.msg.slot = s →
      tr.time j ≤ b → tr.time j = sp.ts s + sp.Δ →
      ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head →
        Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) X →
        X ≠ d.head →
        ∀ C, AC.IsBest sp (AC.headScore sp ℓp.frame (AC.View.ofLists pay) ((s : Int) - 1))
            {B | B ∈ ℓp.frame.viableTree ℓp.frame.tree ∧ B.parent = some X.root ∧
              AC.headEligible sp ℓp.frame (tr.time i) (AC.View.ofLists pay) ((s : Int) - 1) B} C →
          AC.IsBest sp
            (AC.headScore sp ℓy.frame (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1))
            {B | B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s) ∧
              B.parent = some X.root ∧ AC.headEligible sp ℓy.frame (tr.time j)
                (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B} C)
    (hvt : ∀ y j ℓy e, y ∈ H (tr.time j) → AC.CastAt tr.projAC y j ℓy e → e.msg.slot = s →
      tr.time j ≤ b → tr.time j = sp.ts s + sp.Δ →
      P ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s))
    (hold : ∀ y j ℓy e, y ∈ H (tr.time j) → AC.CastAt tr.projAC y j ℓy e → e.msg.slot = s →
      tr.time j ≤ b → tr.time j = sp.ts s + sp.Δ →
      ∀ B ∈ ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s),
        B.parent = some d.head.root → B.slot < s →
        ¬ AC.headEligible sp ℓy.frame (tr.time j)
          (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1) B) :
    ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s → tr.time j ≤ b → e.msg.head = P.root := by
  have hpi : p ∈ H (tr.time i) := run.antitone (by rw [hti]; linarith [sp.toParams.hΔ]) hp
  suffices main : ∀ j, (∀ x j' e', j' < j → HVoteAt tr H x j' e' → e'.msg.slot = s →
      e'.msg.head = P.root) →
      ∀ y e, HVoteAt tr H y j e → e.msg.slot = s → tr.time j ≤ b → e.msg.head = P.root by
    intro x j
    induction j using Nat.strong_induction_on generalizing x with
    | _ j ih =>
      intro e hv hs hjb
      exact main j (fun x' j' e' hj' hv' hs' =>
        ih j' hj' x' e' hv' hs' ((run.time_mono hj'.le).trans hjb)) x e hv hs hjb
  intro j hIH y e hv hes hjb
  obtain ⟨hy, ℓy, hcy, hey⟩ := hVoteAt_iff.1 hv
  have hcast : AC.CastAt tr.projAC y j ℓy e := ⟨hcy, hey⟩
  by_cases he : tr.time j < sp.ts s + sp.Δ
  · exact hearly y j e hv hes hjb he
  have hdeadline : tr.time j = sp.ts s + sp.Δ := by
    have ht := (cast_head_fcRoot_at run acRun hy hcast).2
    rw [hes] at ht
    exact le_antisymm ht (not_lt.mp he)
  have hsl_i : sp.slot (tr.time i) = s := by
    rw [hti]
    have := (AC.slot_arithmetic sp s).1 0 (by omega)
    simpa using this
  obtain ⟨hstep₀, hP₀⟩ := stop_at_parent_with run acRun hgen hp hPp hPs hPQ hy hcast hes
    (hvt y j ℓy e hy hcast hes hjb hdeadline) (hold y j ℓy e hy hcast hes hjb hdeadline)
  obtain ⟨hΦp, hΦpU⟩ := frameIn_at run acRun hpi hc
  obtain ⟨hΦy, hΦyU⟩ := frameIn_at run acRun hy hcy
  obtain ⟨X, hXc, haX, hXend⟩ := hvot y j ℓy e hy hcast hjb hes hdeadline hIH
  have hne : (ℓy.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓy.frame s)).Nonempty :=
    ⟨P, hstep₀.1.1⟩
  rw [AC.viableTree_voteDomain_eq_of_viable hne] at hXend
  have hspec := AC.castAt_head_of_viableU (acRun.upTo (run.time_nonneg j)).localRun.toU hy
    (AC.upTo_castAt.2 ⟨le_rfl, hcast⟩) (hes ▸ hne)
  rw [hes] at hspec
  rw [hspec]
  congr 1
  exact voter_walk_eq_proposal hd hsl_i hΦp hΦpU hΦy hΦyU hsD hDQ (fun B hB => hB.1.1) hXc haX
    hXend hstep₀ hP₀ (hsuf y j ℓy e hy hcast hes hjb hdeadline)

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
