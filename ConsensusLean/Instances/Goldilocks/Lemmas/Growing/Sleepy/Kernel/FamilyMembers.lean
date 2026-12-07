module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Family
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.LiftFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry

public section

/-! # Healed-family membership and compatibility for selected runs -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}
  {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

theorem originWithin_mem
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {C : (goldilocksNode sp).Blk} {s : Nat} {b : Time} (h : OriginWithin tr H C s b) :
    C ∈ tr.HonestBlocksAt H := by
  obtain ⟨x, k, CV, hx, -, hO⟩ := originWithin_iff.1 h
  exact upTo_subset run (run.time_nonneg k) (origin_mem_upTo run hx le_rfl hO)

theorem healed_below_origin_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {g b : Time} {rL rO s : Nat} {C : (goldilocksNode sp).Blk}
    (hC : HealedOrigin tr H g rL rO C s b) :
    ∃ O, OriginWithin tr H O s b ∧ Anc (tr.HonestBlocksAt H) C O := by
  apply healed_below_origin run.antitone
    (fun _ _ _ hx _ hc => (frameIn_at run acRun hx hc).2) ?_ hC
  intro x i s C ho _
  obtain ⟨CV, ell, D, hcall, hfl, rfl⟩ := ho.2.2.1
  have hx := run.antitone (le_max_right _ _) ho.1
  exact ⟨D, CV, hfl,
    (AC.anc_viableAncestor ell.frame D).mono (frameIn_at run acRun hx hcall).2⟩

theorem healed_mem
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {g b : Time} {rL rO s : Nat} {C : (goldilocksNode sp).Blk}
    (hC : HealedOrigin tr H g rL rO C s b) : C ∈ tr.HonestBlocksAt H := by
  obtain ⟨O, hO, hCO⟩ := healed_below_origin_at run acRun hC
  by_cases h : C = O
  · exact h ▸ originWithin_mem run hO
  · exact (Anc.mem hCO h).1

theorem healed_compatible_of_origins
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (coherent : Coherent (tr.HonestBlocksAt H))
    {g b : Time} {rL rO s : Nat} {B : (goldilocksNode sp).Blk}
    (h : ∀ C j, OriginWithin tr H C j b → j ≤ s → Compatible (tr.HonestBlocksAt H) B C) :
    ∀ C j, HealedOrigin tr H g rL rO C j b → j ≤ s → Compatible (tr.HonestBlocksAt H) B C := by
  intro C j hC hj
  obtain ⟨O, hO, hCO⟩ := healed_below_origin_at run acRun hC
  rcases h O j hO hj with hBO | hOB
  · exact AC.anc_total coherent hBO hCO
  · exact Or.inr (hCO.trans hOB)

theorem onHealedChain_compatible
    (coherent : Coherent (tr.HonestBlocksAt H)) {g b : Time} {rL rO : Nat}
    (hP : ∀ C s C' s', HealedOrigin tr H g rL rO C s b → HealedOrigin tr H g rL rO C' s' b →
      Compatible (tr.HonestBlocksAt H) C C')
    {X D : (goldilocksNode sp).Blk} {s : Nat} (hX : OnHealedChain tr H g rL rO X b)
    (hD : HealedOrigin tr H g rL rO D s b) : Compatible (tr.HonestBlocksAt H) X D := by
  obtain ⟨C₀, s₀, hC₀, hXC₀⟩ := onHealedChain_iff.1 hX
  rcases hP C₀ s₀ D s hC₀ hD with h | h
  · exact Or.inl (hXC₀.trans h)
  · exact AC.anc_total coherent hXC₀ h

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
