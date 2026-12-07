module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Frontier.SelectedAccountable

public section

namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {horizon : Time} {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- A low finalized tip lies below every bounded high origin, using the actual
cached finalization witness and shared-snapshot chain accountability. -/
theorem selected_low_finalized_below_origin_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {ι : Type} {weights : ι → Weight (Fin sp.n)}
    {shared : Fin sp.n → Nat → Fin sp.n → Nat →
      (goldilocksNode sp).Blk → (goldilocksNode sp).Blk → ι → Prop}
    (facts : Healing.Growing.ChainAccountabilityFacts tr H horizon weights shared)
    {y x : Fin sp.n} {m i j : Nat} {t g : Time}
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hle : ∀ q < m, tr.time q ≤ t) (hy : y ∈ H t)
    (hlow : (tr.state y m).fg.hj ≤ Healing.Growing.HZ tr H g)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x i j B) (hib : tr.time i ≤ horizon) :
    Anc (tr.HonestBlocksAt H) (tr.state y m).fg.F B := by
  have cache := G.cache y m t ht htb hle hy
  obtain ⟨Bf, hBf, hBfF, hBfh⟩ := cache.2.2.2.2.2.2
  have hx := hrun.antitone (le_max_right _ _) ho.1
  have hB := selected_high_origin_mem_of_geometry G S hrun ho hib
  exact Healing.Growing.selected_finalized_anc_of_lt_conv_upTo facts ht hle hy htb
    (hrun.time_nonneg i) (fun q hq => hrun.time_mono hq.le) hx hib
    hBf cache.1 hBfF.symm hB (by have := ho.2.2.2; omega)

end Consensus.Goldilocks.Generic

end
