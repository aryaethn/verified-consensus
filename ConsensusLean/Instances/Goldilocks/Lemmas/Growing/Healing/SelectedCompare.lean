module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedOriginSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OriginSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.CommitteeFaults
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Selected ordinary sources of one label

Result-side comparisons use the same AC kernels as stock sleepy comparisons.
Only the optimistic/optimistic branch needs the explicit committee fault count.
-/

public section
namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}

private theorem service_window_of_sync {g b : Time}
    (hs : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g b tr.projAC) :
    AC.Growing.ServiceWindowBefore H (tr.HonestBlocksAt H) g b tr.projAC := by
  have bound (y : Fin sp.n) (j : Nat) (t : Time) : t ≤ tr.projAC.deadline y j t := by
    unfold ACTrace.deadline
    rcases tr.projAC.lastWake y j with _ | w
    · change t ≤ t + sp.Δ
      linarith [sp.toParams.hΔ]
    · change t ≤ max t w + sp.Δ
      linarith [le_max_left t w, sp.toParams.hΔ]
  constructor
  · intro x i v hx hv hg y j ell hy hc hb hd
    obtain ⟨k, hkj, hik, hp, ht⟩ := hs.1 x i v hx hv hg ((bound y j _).trans hb) y j ell hy hc hd
    exact (AC.messageServedBefore_iff _ _ _ _).mpr (Or.inl ⟨k, hkj, hik, hp, ht⟩)
  · intro x i B hx ha hg y j ell hy hc hb hd hF
    exact hs.2 x i B hx ha hg ((bound y j _).trans hb) y j ell hy hc hd hF

theorem selected_sources_same_label_compatible
    {acIni : Fin sp.n → AC.ACState sp.n} {proposer : Nat → Fin sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    {g b : Time}
    (hs : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g b tr.projAC)
    {x y : Fin sp.n} {r q s : Nat} (hx : x ∈ H (tr.time r)) (hy : y ∈ H (tr.time q))
    (hrb : tr.time r ≤ b) (hqb : tr.time q ≤ b) (hgs : g ≤ sp.ts s)
    (hf : 2 * (K.committee s ∩ (H (max (tr.time r) (tr.time q)))ᶜ).ncard < sp.committeeSize)
    {C D : AC.Blk sp.n (List (FG.Att sp.n))} {CV DV : Set (AC.Vote sp.n)}
    (hC : AC.ResultAt tr.projAC x r s C CV ∨ AC.OptimisticLockAt tr.projAC x r s C CV)
    (hD : AC.ResultAt tr.projAC y q s D DV ∨ AC.OptimisticLockAt tr.projAC y q s D DV) :
    Compatible (tr.HonestBlocksAt H) C D := by
  have svc := service_window_of_sync hs
  rcases hC with hC | hC
  · rcases hD with hD | hD
    · exact Compose.Growing.SleepyKernel.result_result_compatible_at hac svc hgs hx hy
        hC hD hrb hqb
    · exact Compose.Growing.SleepyKernel.result_optimistic_compatible_at hac hK.hP hK.hsize
        svc hgs hx hy hC hD hrb
  · rcases hD with hD | hD
    · exact (Compose.Growing.SleepyKernel.result_optimistic_compatible_at hac hK.hP hK.hsize
        svc hgs hy hx hD hC hqb).symm
    · exact Compose.Growing.SleepyKernel.optimistic_sources_compatible_at hac hK.hP hK.hsize
        hx hy hf hC hD

/-- Bounded committee faults discharge the only count used by ordinary same-label
comparison. No selected tick or awake premise is needed for result restart bounds. -/
theorem selected_sources_same_label_of_healthy
    {acIni : Fin sp.n → AC.ACState sp.n} {proposer : Nat → Fin sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {g horizon : Time}
    (hK : Compose.Growing.CommitteeFacts tr H (dictOfTime sp cm))
    (hcf : CommitteeFaultsUpTo (P := sp.toParams) βK cm H g horizon)
    (hβ : βK ≤ 1 / 2) (hpos : 0 < sp.committeeSize)
    (hs : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g horizon tr.projAC)
    {x y : Fin sp.n} {r q s : Nat} (hx : x ∈ H (tr.time r)) (hy : y ∈ H (tr.time q))
    (hrb : tr.time r ≤ horizon) (hqb : tr.time q ≤ horizon)
    (hcut : Healing.cutZ sp.toParams g ≤ sp.ts s)
    {C D : AC.Blk sp.n (List (FG.Att sp.n))} {CV DV : Set (AC.Vote sp.n)}
    (hC : AC.ResultAt tr.projAC x r s C CV ∨ AC.OptimisticLockAt tr.projAC x r s C CV)
    (hD : AC.ResultAt tr.projAC y q s D DV ∨ AC.OptimisticLockAt tr.projAC y q s D DV) :
    Compatible (tr.HonestBlocksAt H) C D := by
  have hgs : AC.gbar g ≤ sp.ts s := Healing.gbar_le_of_cutZ_le sp hcut
  have hstart : sp.ts s ≤ tr.time r := by
    rcases hC with ⟨ell, hu, _⟩ | ⟨ell, A, _, hslot, _⟩
    · have ht : tr.time r = sp.ts s + 6 * sp.Δ := hu.2.2.1
      linarith [sp.toParams.hΔ]
    · exact (AC.ts_le_iff_le_slot sp (hac.localRun.time_nonneg r) (s : Int)).mpr
        (by rw [hslot])
  exact selected_sources_same_label_compatible hac hK hs hx hy hrb hqb
    ((AC.le_gbar g).trans hgs)
    (hcf.committee_cs2_at hβ hpos (hK.hsize s) hgs (hstart.trans hrb)
      ((hac.localRun.time_nonneg r).trans (le_max_left _ _)) (max_le hrb hqb)) hC hD

end Consensus.Goldilocks.Generic
end
