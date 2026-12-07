module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedCompare
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.CommitteeFaults
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.TargetCompare
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Ordinary sources compared with historical high origins

Actual selected participation supplies an ordinary origin's honest supporter.
The source-domain comparison uses high-origin vote extension at smaller labels,
shared same-label comparison, and the native fast-lock kernel at larger labels.
Earlier target support is the vote-induction input, not a row endpoint premise.
-/

public section
namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}

/-- Healthy committee participation produces an honest vote supporting an
ordinary origin at its own label. -/
theorem selected_origin_supporter_of_healthy
    {horizon : Time}
    {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (calendar : Compose.TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (S : SelectedSourceCalls tr H horizon)
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {g : Time}
    (hK : Compose.Growing.CommitteeFacts tr H (dictOfTime sp cm))
    (hcf : CommitteeFaultsUpTo (P := sp.toParams) βK cm H g horizon)
    (hβ : βK ≤ 1 / 2) (hpos : 0 < sp.committeeSize)
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ horizon → tr.awake y t)
    (hs : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g horizon tr.projAC)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hcut : Healing.cutZ sp.toParams g ≤ sp.ts s)
    (hC : Compose.Growing.OriginWithin tr H C s horizon) :
    ∃ z q e, z ∈ H (tr.time q) ∧ tr.time q ≤ horizon ∧ AC.VoteAt tr.projAC z q e ∧
      e.msg.slot = s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg C := by
  obtain ⟨x, r, CV, hx, hrb, hres⟩ := Compose.Growing.originWithin_iff.mp hC
  have hstart : sp.ts s ≤ tr.time r := by
    rcases hres with ⟨ell, hu, _⟩ | ⟨ell, A, _, hslot, _⟩
    · have ht : tr.time r = sp.ts s + 6 * sp.Δ := hu.2.2.1
      linarith [sp.toParams.hΔ]
    · exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg r) (s : Int)).mpr
        (by rw [show sp.slot (tr.time r) = s from hslot])
  have hf := hcf.committee_cs2_at hβ hpos (hK.hsize s)
    (Healing.gbar_le_of_cutZ_le sp hcut) (hstart.trans hrb) (hrun.time_nonneg r) hrb
  rcases hres with hres | hop
  · exact selected_result_supporter hrun calendar hac hawake hs hK hcut hx hrb hf hres .refl
  · exact selected_optimistic_supporter_geometry S hrun hac hK hpos hx hrb hf hop

/-- An ancestor of an ordinary source compares with every earlier high origin,
given the already-produced high-origin votes and earlier target votes. -/
theorem selected_source_compatible_high_before
    {horizon : Time} (G : HeldStoreGeometry horizon tr H)
    (S : SelectedSourceCalls tr H horizon)
    {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (calendar : Compose.TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {g : Time}
    (hK : Compose.Growing.CommitteeFacts tr H (dictOfTime sp cm))
    (hcf : CommitteeFaultsUpTo (P := sp.toParams) βK cm H g horizon)
    (hβ : βK ≤ 1 / 2) (hpos : 0 < sp.committeeSize)
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ horizon → tr.awake y t)
    (hs : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g horizon tr.projAC)
    (hhigh : ∀ x r m O, Healing.Growing.HighOrigin tr H g x r m O →
      tr.time r ≤ horizon → ∀ z q e, z ∈ H (tr.time q) → tr.time q ≤ horizon →
      AC.VoteAt tr.projAC z q e → m < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg O)
    {B C : AC.Blk sp.n (List (FG.Att sp.n))} {s i : Nat}
    (hC : Compose.Growing.OriginWithin tr H C s horizon)
    (hBC : Anc (tr.HonestBlocksAt H) B C)
    (hcut : Healing.cutZ sp.toParams g ≤ sp.ts s)
    (hprior : ∀ z q e, q < i → z ∈ H (tr.time q) → AC.VoteAt tr.projAC z q e →
      s < e.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e.msg B)
    {x : Fin sp.n} {r m : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x r m O) (hrb : tr.time r ≤ horizon)
    (hri : r < i) : Compatible (tr.HonestBlocksAt H) B O := by
  rcases lt_trichotomy m s with hlt | rfl | hgt
  · obtain ⟨z, q, e, hz, hqb, hv, hes, hCe⟩ :=
      selected_origin_supporter_of_healthy hrun calendar hac S hK hcf hβ hpos hawake hs hcut hC
    obtain ⟨D, hD, hDr, hCD⟩ := hCe
    obtain ⟨D', hD', hD'r, hOD⟩ := hhigh x r m O ho hrb z q e hz hqb hv (by omega)
    obtain rfl : D' = D := hac.localRun.coherent.1 hD' hD (hD'r.trans hDr.symm)
    exact AC.anc_total hac.localRun.coherent (hBC.trans hCD) hOD
  · obtain ⟨O', hO', hOO'⟩ := selected_healed_member_below_origin_geometry G S hrun
      (Compose.Growing.HealedOrigin.of_high (rL := 0) (rO := 0) hrb ho)
    obtain ⟨y, q, CV, hy, hqb, hC'⟩ := Compose.Growing.originWithin_iff.mp hC
    obtain ⟨z, d, DV, hz, hdb, hO''⟩ := Compose.Growing.originWithin_iff.mp hO'
    exact Compose.Growing.compatible_of_anc_both hac.localRun.coherent hBC hOO'
      (selected_sources_same_label_of_healthy hac hK hcf hβ hpos hs hy hz hqb hdb hcut hC' hO'')
  · obtain ⟨_, D, CV, _, hfl, hOD⟩ := selected_highOrigin_raw_head_at G S hrun ho hrb
    have hstart : sp.ts m ≤ tr.time r := by
      rcases hfl with ⟨ell, C, hu, _⟩ | ⟨ell, A, _, hslot, _⟩
      · have ht : tr.time r = sp.ts m + 6 * sp.Δ := hu.2.2.1
        linarith [sp.toParams.hΔ]
      · exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg r) (m : Int)).mpr
          (by rw [show sp.slot (tr.time r) = m from hslot])
    have hcutm := hcut.trans ((AC.ts_le_iff sp).mpr (by omega : (s : Int) ≤ m))
    have hf := hcf.committee_cs2_at hβ hpos (hK.hsize m)
      (Healing.gbar_le_of_cutZ_le sp hcutm) (hstart.trans hrb) (hrun.time_nonneg r) hrb
    exact AC.Growing.target_compatible_fast_lock hac hK.hP
      (hrun.antitone (le_max_right _ _) ho.1) hfl hOD hri hgt hf hprior

end Consensus.Goldilocks.Generic
end
