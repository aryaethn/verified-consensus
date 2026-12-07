module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Walk
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The pivot of a proposal over selected execution

The deepest of the proposal walk's start and a passed family is a pivot. Only AC
frame, cast and coherence laws are used; the family and its certificates are inputs. -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}
  {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **The pivot from a family of blocks** below the proposal's head, from the selected
execution and AC laws only. For a family `Old` of blocks
that the proposal walk passes (`hpass`), whose members and the walk's start are extended by every
slot-`s` vote by a node honest at it (`hext`), such that the walk from any block of the proposer's
tree above the start and every member of `Old` is through viable heads (`hsuf`), and a voter's
anchor is below such a block or on `P`'s chain above it (`hanc`): the deepest of the start and the
members of `Old` on the walk is a pivot. The proposer of slot `s` is honest at `t_s + Δ` (the
hold). For a voter honest at its vote, the earlier slot-`s` votes by nodes honest at them are
assumed to be `P` (the caller's strong induction on the cut). -/
theorem pivot_of_with
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {b : Time} {p : Fin sp.n} {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hp : p ∈ H (sp.ts s + sp.Δ)) {i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hPQ : P.parent = some d.head.root)
    {Old : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (hpass : ∀ O, Old O → Anc (tr.HonestBlocksAt H) O d.head)
    (hext : ∀ X, (X = d.start ∨ Old X) → ∀ y j e, HVoteAt tr H y j e → tr.time j ≤ b →
      e.msg.slot = s → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X)
    (hsuf : ∀ D ∈ ℓp.frame.tree, ℓp.frame.Anc d.start D →
      (∀ O, Old O → Anc (tr.HonestBlocksAt H) O D) →
      ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads)
    (hanc : ∀ D ∈ ℓp.frame.tree, ℓp.frame.Anc D d.head →
      (∀ O, Old O → Anc (tr.HonestBlocksAt H) O D) →
      ∀ y j ℓy e, y ∈ H (tr.time j) → AC.CastAt tr.projAC y j ℓy e → tr.time j ≤ b →
        e.msg.slot = s →
        (∀ x j' e', j' < j → HVoteAt tr H x j' e' → e'.msg.slot = s → e'.msg.head = P.root) →
        Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) D ∨
          (Anc (tr.HonestBlocksAt H) D (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) ∧
            Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) P ∧
            P ∈ tr.HonestBlocksAt H)) :
    ∃ D, ℓp.frame.Anc d.start D ∧ ℓp.frame.Anc D d.head ∧
      (∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads) ∧
      ∀ y j ℓy e, y ∈ H (tr.time j) → AC.CastAt tr.projAC y j ℓy e → tr.time j ≤ b →
        e.msg.slot = s →
        (∀ x j' e', j' < j → HVoteAt tr H x j' e' → e'.msg.slot = s → e'.msg.head = P.root) →
        ∃ X, (X = P ∨ (ℓp.frame.Anc D X ∧ ℓp.frame.Anc X d.head)) ∧
          ℓy.frame.Anc (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) X ∧
          ℓy.frame.Anc X (AC.getHead sp e.readPoint ℓy.frame (tr.time j)
            (ℓy.frame.viableTree (AC.voteDomain sp e.readPoint ℓy.frame s))
            (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1)) := by
  have hU := acRun.localRun.coherent
  have hΔ := sp.toParams.hΔ
  have hpi : p ∈ H (tr.time i) := run.antitone (by rw [hti]; linarith) hp
  obtain ⟨hΦp, hΦpU⟩ := frameIn_at run acRun hpi hc
  -- the proposal walk, from its start to `Q`
  obtain ⟨hstart, hsQ⟩ := acProposal_start_anc_head hΦp hd
  have hQt : d.head ∈ ℓp.frame.tree := mem_of_anc_left hsQ hstart
  -- `D`: the deepest of the start and the members of the family on the proposal walk
  obtain ⟨D, hD⟩ := AC.exists_deepest hΦp (S := {X | X ∈ ℓp.frame.tree ∧
      ℓp.frame.Anc d.start X ∧ ℓp.frame.Anc X d.head ∧ (X = d.start ∨ Old X)})
    (fun X hX => hX.1) ⟨d.start, hstart, .refl, hsQ, Or.inl rfl⟩
  obtain ⟨hDt, hsD, hDQ, hDk⟩ := (AC.deepest_mem hD).1
  have hmax := AC.anc_deepest hΦp (fun X hX => hX.1)
    (fun X hX Y hY => Anc.total hΦp.coherent hX.2.2.1 hY.2.2.1) hD
  have hDold : ∀ O, Old O → Anc (tr.HonestBlocksAt H) O D := by
    intro O hO
    have hOQ := hpass O hO
    rcases Anc.total hU hOQ (Anc.mono hΦpU hsQ) with h | h
    · exact h.trans (Anc.mono hΦpU hsD)
    have hOt := mem_between hU hΦp hΦpU hstart hQt h hOQ
    exact Anc.mono hΦpU (hmax O ⟨hOt,
      ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦp hΦpU hstart h hOt,
      ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦp hΦpU hOt hOQ hQt, Or.inr hO⟩)
  refine ⟨D, hsD, hDQ, hsuf D hDt hsD hDold, fun y j ℓy e hy hcy hjb hes hE => ?_⟩
  obtain ⟨hΦ, hΦU⟩ := frameIn_at run acRun hy hcy.1
  have hhead := (castAt_spec_at run acRun hy hcy).2.2.2
  rw [hes] at hhead
  have hat := anchor_tree hΦ e.readPoint (tr.time j)
  have hah : ℓy.frame.Anc (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j))
      (AC.getHead sp e.readPoint ℓy.frame (tr.time j)
        (ℓy.frame.viableTree (AC.voteDomain sp e.readPoint ℓy.frame s))
        (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1)) :=
    AC.anc_ghost (fun B hB => (AC.voteDomain_subset_tree hB.1)) _ hat
  have hht := mem_of_anc_left hah hat
  -- the vote's head extends `D`
  have hDh : Anc (tr.HonestBlocksAt H) D (AC.getHead sp e.readPoint ℓy.frame (tr.time j)
      (ℓy.frame.viableTree (AC.voteDomain sp e.readPoint ℓy.frame s))
      (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1)) := by
    obtain ⟨Hd, hHd, hHdr, hDHd⟩ :=
      hext D hDk y j e (hVoteAt_iff.2 ⟨hy, ℓy, hcy.1, hcy.2⟩) hjb hes
    rwa [hU.1 hHd (hΦU hht) (hHdr.trans hhead)] at hDHd
  rcases hanc D hDt hDQ hDold y j ℓy e hy hcy hjb hes hE with haD | ⟨hDa, haP, hPU⟩
  · have hDt' := mem_between hU hΦ hΦU hat hht haD hDh
    exact ⟨D, Or.inr ⟨.refl, hDQ⟩, ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hat haD hDt',
      ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hDt' hDh hht⟩
  by_cases haPe : AC.getAnchor sp e.readPoint ℓy.frame (tr.time j) = P
  · exact ⟨P, Or.inl rfl, haPe ▸ .refl, haPe ▸ hah⟩
  have haQ := anc_parent hU haP haPe hPQ (hΦpU hQt)
  have hat' := mem_between hU hΦp hΦpU hDt hQt hDa haQ
  exact ⟨_, Or.inr ⟨ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦp hΦpU hDt hDa hat',
    ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦp hΦpU hat' haQ hQt⟩, .refl, hah⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
