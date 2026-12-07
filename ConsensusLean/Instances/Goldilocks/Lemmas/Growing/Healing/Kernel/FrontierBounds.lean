module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.FrontierSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native label bounds for transporting a frontier seed -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload Vote)

variable {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}

theorem optimistic_time_lt
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {x : Fin sp.n} {i s : Nat} {C : (goldilocksNode sp).Blk} {CV : Set (Vote sp.n)}
    (h : AC.OptimisticLockAt tr.projAC x i s C CV) : tr.time i < sp.ts s + 4 * sp.Δ := by
  obtain ⟨_, _, _, hsl, _⟩ := h
  have hts : sp.ts ((s + 1 : Nat) : Int) = sp.ts s + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  rw [← hts]
  refine lt_of_not_ge fun hge => ?_
  have := (AC.ts_le_iff_le_slot sp (run.time_nonneg i) _).1 hge
  change sp.slot (tr.time i) = s at hsl
  omega

theorem fastLockAt_time_le
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {x : Fin sp.n} {i s : Nat} {C : (goldilocksNode sp).Blk} {CV : Set (Vote sp.n)}
    (h : AC.FastLockAt tr.projAC x i s C CV) : tr.time i ≤ sp.ts s + 6 * sp.Δ := by
  rcases h with ⟨ell, C', hu, _⟩ | h
  · exact hu.2.2.1.le
  · linarith [optimistic_time_lt run h, sp.toParams.hΔ]

theorem healed_within_label
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {g b T : Time} {rL rO s : Nat} {C : (goldilocksNode sp).Blk}
    (hC : HealedOrigin tr H g rL rO C s b) (hT : sp.ts s + 6 * sp.Δ ≤ T) :
    HealedOrigin tr H g rL rO C s T := by
  rcases healedOrigin_iff.1 hC with ⟨hs, h⟩ | ⟨hs, h⟩ | ⟨x, i, _, ho⟩
  · obtain ⟨x, i, CV, hx, _, hO⟩ := originWithin_iff.1 h
    have hi : tr.time i ≤ sp.ts s + 6 * sp.Δ := by
      rcases hO with ⟨ell, hu, _⟩ | hO
      · exact hu.2.2.1.le
      · linarith [optimistic_time_lt run hO, sp.toParams.hΔ]
    exact .of_origin hs (originWithin_iff.2 ⟨x, i, CV, hx, hi.trans hT, hO⟩)
  · obtain ⟨x, i, hx, _, hw⟩ := lockWithin_iff.1 h
    have hi : tr.time i ≤ sp.ts s + 6 * sp.Δ := by
      rcases hw with ⟨CV, hw⟩ | ⟨ell, C', hu, _⟩
      · exact fastLockAt_time_le run hw
      · exact hu.2.2.1.le
    exact .of_lock hs (lockWithin_iff.2 ⟨x, i, hx, hi.trans hT, hw⟩)
  · obtain ⟨CV, _, D, _, hfl, _⟩ := ho.2.2.1
    exact .of_high ((fastLockAt_time_le run hfl).trans hT) ho

theorem vote_time_lt
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {i : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H y i e) : tr.time i < sp.ts ((e.msg.slot + 1 : Nat) : Int) := by
  obtain ⟨hy, ell, hc⟩ := hVoteAt_iff.1 hv
  have h := (castAt_spec_at run hac hy hc).2.1
  refine lt_of_not_ge fun hge => ?_
  have := (AC.ts_le_iff_le_slot sp (run.time_nonneg i) _).1 hge
  push_cast at this
  omega

theorem frontier_seed_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {g T b : Time} {rL rO σ : Nat}
    (hT : sp.ts σ + 8 * sp.Δ ≤ T)
    (seed : HealedOriginsBelow tr H g rL rO (σ + 1) T ∧
      HealedVotesBelow tr H g rL rO (σ + 1) T) :
    HealedOriginsBelow tr H g rL rO (σ + 1) b ∧
      HealedVotesBelow tr H g rL rO (σ + 1) b := by
  have hΔ := sp.toParams.hΔ
  apply frontier_seed_upTo ?_ ?_ seed
  · intro C j hC hj
    apply healed_within_label run hC
    linarith [ts_le_ts (sp := sp) (show j ≤ σ by omega)]
  · intro y i e hv _ hm
    have h := vote_time_lt run hac hv
    have hts2 : sp.ts ((σ + 2 : Nat) : Int) = sp.ts σ + 8 * sp.Δ := by
      simp only [ACParams.ts]; push_cast; ring
    have := ts_le_ts (sp := sp) (show e.msg.slot + 1 ≤ σ + 2 by omega)
    linarith

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
