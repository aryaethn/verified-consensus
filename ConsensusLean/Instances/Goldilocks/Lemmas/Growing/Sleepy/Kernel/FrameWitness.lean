module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Facts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VoteFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFrameWitness

public section

/-! # Frozen witnesses from later-honest stock rows -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

theorem held_frozen_witnesses
    {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {b : Time}
    {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini}
    (facts : Facts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {G : (goldilocksNode sp).Blk → Prop}
    (rows : ∀ E ∈ (tr.state y i).fg.tree, ∀ W ∈ (tr.state y i).fg.tree,
      (tr.state y i).fg.Anc E W →
      ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ W.root).h →
      ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload,
        a.val ∈ H t ∧ a.T = ((tr.state y i).fg.σ E.root).Th)
    (sources : ∀ Z ∈ (tr.state y i).fg.tree, ∀ a ∈ Z.fgPayload, a.val ∈ H t →
      ∀ E ∈ (tr.state y i).fg.tree, E.root = a.T →
      ∃ D, G D ∧ Anc (tr.HonestBlocksAt H) E D)
    {B : (goldilocksNode sp).Blk}
    (gen : Anc (tr.HonestBlocksAt H)
      (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) B)
    (hGB : ∀ D, G D → Compatible (tr.HonestBlocksAt H) D B)
    {T : Set (goldilocksNode sp).Blk} (hT : T ⊆ (Node.frame (tr.state y i)).tree)
    (hTa : ∀ W ∈ T, ∀ X, (Node.frame (tr.state y i)).Anc X W → X ∈ T)
    (hGW : ∀ D, G D → Anc (tr.HonestBlocksAt H) (Node.frame (tr.state y i)).F D →
      ∃ W ∈ T, Anc (tr.HonestBlocksAt H) D W)
    (hw : Anc (tr.HonestBlocksAt H) (Node.frame (tr.state y i)).F B →
      ∃ W ∈ T, Anc (tr.HonestBlocksAt H) B W) :
    B ∈ (Node.frame (tr.state y i)).viableTree T ∨
      Anc (tr.HonestBlocksAt H) B (Node.frame (tr.state y i)).F := by
  apply Historical.held_frozen_witnesses_of_rows facts.historical ht htb hi hy
    (fun a => a.val ∈ H t) ?_ rows sources gen hGB hT hTa hGW hw
  intro X hX
  rcases facts.cacheHonest y i t t ht hi hy le_rfl htb X hX with
    hg | ⟨v, hv, Z, hZ, a, ha, hav, haT⟩
  · exact Or.inl hg
  · exact Or.inr ⟨Z, hZ, a, ha, hav ▸ hv, haT⟩

theorem vote_frame_of_sources
    {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {b ΔF : Time}
    {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini}
    (facts : Facts law labels b proposer dg H tr ini)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hsync : SleepyServiceBefore tr H ΔF b) (hBK : CommitteeBoundsFrom tr H K 0 b)
    {s : Nat} {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) (hib : tr.time i ≤ b)
    (rows : ∀ E ∈ (tr.state y i).fg.tree, ∀ W ∈ (tr.state y i).fg.tree,
      (tr.state y i).fg.Anc E W →
      ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ W.root).h →
      ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload,
        a.val ∈ H (tr.time i) ∧ a.T = ((tr.state y i).fg.σ E.root).Th)
    (sources : ∀ Z ∈ (tr.state y i).fg.tree, ∀ a ∈ Z.fgPayload,
      a.val ∈ H (tr.time i) → ∀ E ∈ (tr.state y i).fg.tree, E.root = a.T →
      ∃ D ∈ tr.HonestBlocksAt H, Anc (tr.HonestBlocksAt H) E D ∧
        (D.root = sp.genesisRoot ∨
          ∃ C j, OriginBefore tr H C j i ∧ j ≤ s ∧ Anc (tr.HonestBlocksAt H) D C))
    {B : (goldilocksNode sp).Blk}
    (hBc : ∀ C j, OriginWithin tr H C j b → j ≤ s → Compatible (tr.HonestBlocksAt H) B C)
    (hw : ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) :
    B ∈ ℓ.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1)) ∨
      Anc (tr.HonestBlocksAt H) B ℓ.frame.F := by
  apply Historical.vote_frame_of_rows facts.historical hKB hsync hBK hy hc hs hib
    (fun a => a.val ∈ H (tr.time i)) ?_ rows sources hBc hw
  intro X hX
  rcases facts.cacheHonest y i (tr.time i) (tr.time i) (facts.run.time_nonneg i)
      (fun q hq => facts.run.time_mono hq.le) hy le_rfl hib X hX with
    hg | ⟨v, hv, Z, hZ, a, ha, hav, haT⟩
  · exact Or.inl hg
  · exact Or.inr ⟨Z, hZ, a, ha, hav ▸ hv, haT⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
