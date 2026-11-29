module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.RowSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Prefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SourceCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Attest
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLock
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local

public section

/-! # A left replay entry has an origin honest at its own write

Count signers at the later of the reader's observation and `c_z`. Those signers were honest at
delivery, at signing and at `c_z`, even if other historical holders have since been compromised.
-/

namespace Consensus.Goldilocks.Healing.Growing.Outcome

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g : Time}

/-- A high entry left by a held chain was named by an earlier signer honest at it and at `c_z`;
the quorum budget is read at the later of the observation and `c_z`. The source origin's
honesty is at its write and at `c_z`, not the reader's later observation. -/
theorem left_entry_origin_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {y : Fin sp.n} {k : Nat} {t : Time}
    (ht : 0 ≤ t) (hle : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t)
    (hq : (H (max (cutZ sp.toParams g) t))ᶜ.ncard < sp.toParams.fg.q)
    {E C : AC.Blk sp.n (List (FG.Att sp.n))} (hE : E ∈ (tr.state y k).fg.tree)
    (hET : ((tr.state y k).fg.σ E.root).Th = E.root)
    (hEh : HZ tr H g + 1 ≤ ((tr.state y k).fg.σ E.root).h)
    (hEC : (tr.state y k).fg.Anc E C)
    (hlt : ((tr.state y k).fg.σ E.root).h < ((tr.state y k).fg.σ C.root).h)
    (hsnap : ∃ k, FirstCutAfter tr k (cutZ sp.toParams g))
    (hqt : ∀ D, sp.deepDepth = some D → t ≤ cutZ sp.toParams g + 4 * D * sp.Δ) :
    ∃ W ∈ (tr.state y k).fg.tree, ∃ att ∈ W.fgPayload, ∃ v ∈ H t,
      ∃ d < k, tr.SignAt v d att ∧ att.T = E.root ∧
        ∃ r < d, ∃ l O, HighOrigin tr H g v r l O ∧
          Anc (tr.HonestBlocksAt H) E O := by
  have hU := hrun.toLocalRun.coherent hnc
  obtain ⟨W, hW, att, ha, haT, haHz⟩ := Healing.honest_att_of_left
    (Compose.Growing.reachable_at hrun ht hy hle) hq hET hEC hlt
  have haH := hrun.antitone (le_max_right _ _) haHz
  obtain ⟨_, hi, -, d, hd, hs⟩ := hrun.toLocalRun.held_att_signed ht hle hy hW ha haH
  have hdk := hd.trans hi
  have hv := hrun.antitone (hle d hdk) haH
  obtain ⟨E', hE', hE'r, hE'h⟩ := hrun.toLocalRun.signAt_entry hv hs
  have hsub : (tr.state y k).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, k, t, ht, hle, hy, h⟩
  have hsub' : (tr.state att.val d).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨att.val, d, tr.time d, hrun.time_nonneg d,
      fun q hq => hrun.time_mono hq.le, hv, h⟩
  have hEq : E' = E := hU.1 (hsub' hE') (hsub hE) (hE'r.trans haT)
  subst E'
  have hσ := σ_eq_honest_at hrun hnc (hrun.time_nonneg d)
    (fun q hq => hrun.time_mono hq.le) hv ht hle hy hE' hE
  obtain ⟨r, hrd, l, O, ho, E₀, hE₀, hE₀O, hE₀r, -⟩ :=
    high_row_source_at hrun hnc (hrun.antitone (max_le_max le_rfl (hle d hdk)) haHz) hs
      (by rw [← hE'h, hσ]; exact hEh) hsnap fun D hD => (hle d hdk).trans (hqt D hD)
  have hsub₀ : (tr.state att.val r).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨att.val, r, tr.time r, hrun.time_nonneg r,
      fun q hq => hrun.time_mono hq.le, hrun.antitone (le_max_right _ _) ho.1, h⟩
  have hEq₀ : E₀ = E := hU.1 (hsub₀ hE₀) (hsub hE) (hE₀r.trans haT)
  subst E₀
  exact ⟨W, hW, att, ha, att.val, haH, d, hdk, hs, haT, r, hrd, l, O, ho,
    hE₀O.mono hsub₀⟩

/-- **The deep quarantine or the high-source cover**, at a time `t ≤ b` of the reset premises:
either `t` is inside the deep quarantine `c_z + 4DΔ` (or deep sources are off), or the bundle
carries the high-source cover. -/
theorem _root_.Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo.quarantine_or_cover_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {ΔF a b hold : Time}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {t : Time} (htb : t ≤ b) :
    (∀ D, sp.deepDepth = some D → t ≤ cutZ sp.toParams g + 4 * D * sp.Δ) ∨
      HighSourceCover tr H g a b := by
  cases hdd : sp.deepDepth with
  | none => exact Or.inl fun D hD => by cases hD
  | some D =>
    rcases hp.deepCover D hdd with hb | hc
    · refine Or.inl fun D' hD' => ?_
      cases hD'
      exact htb.trans hb
    · exact Or.inr hc

/-- After the drain, the source of a signature is below the signer's own earlier lock write. -/
theorem signed_source_lock_after_drain_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {a : Time} {v : Fin sp.n} {k : Nat}
    {src : AC.Blk sp.n (List (FG.Att sp.n))} {att : FG.Att sp.n}
    (hv : v ∈ H (tr.time k)) (hs : tr.CallAt v k (.fg (.attest src (some att))))
    (hk : drainTime sp a ≤ tr.time k) :
    src ∈ (tr.state v k).fg.tree ∧ ∃ c < k, ∃ l D, healedLockFloor sp a ≤ l ∧
      ((∃ CV, AC.FastLockAt tr.projAC v c l D CV) ∨ AC.SlowLockAt tr.projAC v c l D) ∧
      Anc (tr.HonestBlocksAt H) src D := by
  obtain ⟨j, rfl, ℓ, hc, -, ht, hto, hfg⟩ := Compose.Growing.attest_source hrun hv hs
  have hvj : v ∈ H (tr.time j) := ht ▸ hv
  have hj := hrun.time_nonneg j
  have hr := (Compose.Growing.acRun_upTo hrun hnc hj).localRun
  have hpc := Compose.projAC_callAt.mpr hc
  obtain ⟨hΦ, hΦU⟩ := Compose.Growing.frameIn_at hrun hnc hvj hpc
  have hto' : (AC.acToFG sp (tr.state v j).ac ℓ.frame (tr.time j)).2 = some src := hto
  obtain ⟨hsrc, A, ⟨hAt, l, hl, hlA⟩, hsA⟩ := AC.toFG_source_below_lock hto'
  have hst : (tr.projAC.upTo (tr.time j)).state v j = (tr.state v j).ac := by
    rw [← RunTrace.upTo_projAC, Compose.projAC_state (hrun.upTo hj).toLocalRun hvj j,
      RunTrace.upTo_state_of_le hrun.time_mono le_rfl]
  have hwf := AC.locksWF_stateU (hr := hr.toU) hrun.vstart hvj j
  rw [hst] at hwf
  have hfloor := Healing.drain_live_locks hwf (ht ▸ hk) l hl
  obtain ⟨l, hl, B, hB, hBr, -, rfl⟩ := hl
  obtain ⟨hV, hVB⟩ := AC.viableAncestor_anc hΦ hB
  obtain rfl : A = ℓ.frame.viableAncestor B := hΦ.coherent.1 hAt hV hlA.symm
  have hl' : l ∈ ((tr.projAC.upTo (tr.time j)).state v j).locks := by rwa [hst]
  have htree := (frame_tree_subset_at hrun hnc hvj hpc).2
  have hB' : B ∈ (tr.upTo (tr.time j)).HonestBlocks (H (tr.time j)) :=
    ⟨v, hvj, j, by rw [RunTrace.upTo_state_of_le hrun.time_mono le_rfl]; exact htree hB⟩
  have hsub := RunTrace.honestBlocks_upTo_subset hrun.time_mono (H := H) hj
  have hsrcB := Anc.mono hΦU (hsA.trans hVB)
  refine ⟨by rw [hfg]; exact htree hsrc.1, ?_⟩
  cases hf : l.fast
  · obtain ⟨c, hcj, D, ⟨ℓ', C, hu, hC, hD⟩, L, hL, hLr, hLD⟩ :=
      AC.slow_lock_provenance hr hrun.vstart hvj j l hl' hf
    obtain rfl : L = B := hr.coherent.1 hL hB' (hLr.trans hBr.symm)
    obtain ⟨hct, hu⟩ := (AC.upTo_updateAt hrun.time_mono).mp hu
    have hst' := Compose.Growing.projAC_upTo_state hrun (y := v) hct
    exact ⟨c, by omega, l.slot, D, hfloor,
      Or.inr ⟨ℓ', C, hu, by rwa [hst'] at hC, by simpa only [hst', Trace.upTo_time] using hD⟩,
      hsrcB.trans (hLD.mono hsub)⟩
  · obtain ⟨c, hcj, D, CV, hfl, L, hL, hLr, hLD⟩ :=
      AC.fast_lock_provenance hr hrun.vstart hvj j l hl' hf
    obtain rfl : L = B := hr.coherent.1 hL hB' (hLr.trans hBr.symm)
    exact ⟨c, by omega, l.slot, D, hfloor,
      Or.inl ⟨CV, ((AC.upTo_fastLockAt hrun.time_mono).mp hfl).2⟩,
      hsrcB.trans (hLD.mono hsub)⟩

/-- **A high signed row below the signer's own lock write**, under the high-source cover: the
row's entry is below a member `C` of the healed family that is below a lock write, fast or slow,
of label `s` by the signer itself at a cut `r` before the signing: its high origin inside the
quarantine, or, after the drain, its own stored lock above its source report. The writer and the
cut sharpen the member's label against later slots. -/
theorem signed_row_lock_member_before_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {a b : Time} {v : Fin sp.n} {d : Nat} {att : FG.Att sp.n}
    (hvz : v ∈ H (max (cutZ sp.toParams g) (tr.time d))) (hs : tr.SignAt v d att)
    (hh : HZ tr H g + 1 ≤ att.h) (hsnap : ∃ k, FirstCutAfter tr k (cutZ sp.toParams g))
    (hc : HighSourceCover tr H g a b) (hdb : tr.time d ≤ b) :
    ∃ E ∈ tr.HonestBlocksAt H, E.root = att.T ∧ ∃ r < d, ∃ s C D,
      HealedMemberBefore tr H g a b C s d ∧
      Anc (tr.HonestBlocksAt H) E C ∧ Anc (tr.HonestBlocksAt H) C D ∧ v ∈ H (tr.time r) ∧
      ((∃ CV, AC.FastLockAt tr.projAC v r s D CV) ∨ AC.SlowLockAt tr.projAC v r s D) := by
  have hv := hrun.antitone (le_max_right _ _) hvz
  by_cases hq : ∀ D, sp.deepDepth = some D → tr.time d ≤ cutZ sp.toParams g + 4 * D * sp.Δ
  · obtain ⟨r, hrd, l, O, ho, E, hE, hEO, hEr, -⟩ :=
      high_row_source_at hrun hnc hvz hs hh hsnap hq
    have hO := hrun.antitone (le_max_right _ _) ho.1
    have hr0 := hrun.time_nonneg r
    have hler : ∀ q < r, tr.time q ≤ tr.time r := fun q hq => hrun.time_mono hq.le
    obtain ⟨CV, ell, D', hcl, hfl, hOD⟩ := ho.2.2.1
    have hOD' : Anc (tr.HonestBlocksAt H) O D' := by
      rw [hOD]
      exact Anc.mono (Compose.Growing.frameIn_at hrun hnc hO hcl).2
        (AC.anc_viableAncestor _ D')
    exact ⟨E, ⟨v, r, tr.time r, hr0, hler, hO, hE⟩, hEr, r, hrd, l, O, D',
      healedMemberBefore_iff.2
        (Or.inr (Or.inr ⟨v, r, hrd, (hrun.time_mono hrd.le).trans hdb, ho⟩)),
      honest_anc_of_store_anc_at hr0 hler hO hEO, hOD', hO, Or.inl ⟨CV, hfl⟩⟩
  push Not at hq
  obtain ⟨Dd, hD, hlt⟩ := hq
  obtain ⟨src, hcall⟩ := hs
  have hdt : drainTime sp a ≤ tr.time d := by
    linarith [(hc.drain_le Dd hD), sp.toParams.hΔ]
  obtain ⟨hsrc, r, hrd, s, D, hf, hlock, hsrcD⟩ :=
    signed_source_lock_after_drain_at hrun hnc hv hcall hdt
  have hvr := hrun.antitone (hrun.time_mono hrd.le) hv
  have hd := hrun.time_nonneg d
  have hle : ∀ q < d, tr.time q ≤ tr.time d := fun _ hq => hrun.time_mono hq.le
  obtain ⟨E, hE, hEr, hEC, -⟩ := Healing.Store.entry_of_createAtt
    (hrun.toLocalRun.reachable_at hd hle hv) hsrc (hrun.cutLaw v d _ hcall hv).1
  exact ⟨E, ⟨v, d, _, hd, hle, hv, hE⟩, hEr, r, hrd, s, D, D,
    healedMemberBefore_iff.2
      (Or.inr (Or.inl ⟨hf, v, r, hrd, hvr, (hrun.time_mono hrd.le).trans hdb, hlock⟩)),
    (honest_anc_of_store_anc_at hd hle hv hEC).trans hsrcD, .refl, hvr, hlock⟩

/-- **A high signed row is covered before its signing under the high-source cover**: the row's
entry is below a member of the healed family written before the signing
(`signed_row_lock_member_before_at`), of label at most the signing's slot. -/
theorem signed_row_covered_before_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {a b : Time} {v : Fin sp.n} {d : Nat} {att : FG.Att sp.n}
    (hvz : v ∈ H (max (cutZ sp.toParams g) (tr.time d))) (hs : tr.SignAt v d att)
    (hh : HZ tr H g + 1 ≤ att.h) (hsnap : ∃ k, FirstCutAfter tr k (cutZ sp.toParams g))
    (hc : HighSourceCover tr H g a b) (hdb : tr.time d ≤ b) :
    ∃ E ∈ tr.HonestBlocksAt H, E.root = att.T ∧
      CoveredBefore tr H g a b (sp.slot (tr.time d)) d E := by
  obtain ⟨E, hE, hEr, r, hrd, s, C, D, hC, hEC, -, hvr, hlock⟩ :=
    signed_row_lock_member_before_at hrun hnc hvz hs hh hsnap hc hdb
  have hlabel : s ≤ sp.slot (tr.time r) := by
    have hupd : ∀ ell, AC.UpdateAt tr.projAC v r s ell → s ≤ sp.slot (tr.time r) := by
      intro ell hu
      have htime : tr.time r = sp.ts s + 6 * sp.Δ := hu.2.2.1
      have hts : sp.ts s ≤ tr.time r := by linarith [sp.toParams.hΔ]
      have := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg r) (s : Int)).1 hts
      omega
    rcases hlock with ⟨-, ⟨ell, -, hu, -⟩ | ⟨-, -, -, hsl, -⟩⟩ | ⟨ell, -, hu, -⟩
    · exact hupd ell hu
    · have hs : sp.slot (tr.time r) = s := hsl
      omega
    · exact hupd ell hu
  exact ⟨E, hE, hEr, coveredBefore_iff.2 ⟨hc, C, s, hC,
    hlabel.trans
      (AC.slot_mono sp (hrun.time_nonneg r) (hrun.time_mono hrd.le)), hEC⟩⟩

/-- `left_entry_origin_at` under the high-source cover: the left entry is the target of a held
attestation whose signer is honest at the observation and at `c_z`, and it is covered up to the
slot of the observation time. -/
theorem left_entry_covered_before_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {a b : Time} {y : Fin sp.n} {k : Nat} {t : Time}
    (ht : 0 ≤ t) (hle : ∀ q < k, tr.time q ≤ t) (hy : y ∈ H t)
    (hq : (H (max (cutZ sp.toParams g) t))ᶜ.ncard < sp.toParams.fg.q)
    {E C : AC.Blk sp.n (List (FG.Att sp.n))} (hE : E ∈ (tr.state y k).fg.tree)
    (hET : ((tr.state y k).fg.σ E.root).Th = E.root)
    (hEh : HZ tr H g + 1 ≤ ((tr.state y k).fg.σ E.root).h)
    (hEC : (tr.state y k).fg.Anc E C)
    (hlt : ((tr.state y k).fg.σ E.root).h < ((tr.state y k).fg.σ C.root).h)
    (hsnap : ∃ k, FirstCutAfter tr k (cutZ sp.toParams g))
    (hc : HighSourceCover tr H g a b) (htb : t ≤ b) :
    ∃ W ∈ (tr.state y k).fg.tree, ∃ att ∈ W.fgPayload, ∃ v ∈ H (max (cutZ sp.toParams g) t),
      ∃ d < k, tr.SignAt v d att ∧ att.T = E.root ∧ CoveredBefore tr H g a b (sp.slot t) k E := by
  have hU := hrun.toLocalRun.coherent hnc
  obtain ⟨W, hW, att, ha, haT, haHz⟩ := Healing.honest_att_of_left
    (Compose.Growing.reachable_at hrun ht hy hle) hq hET hEC hlt
  have haH := hrun.antitone (le_max_right _ _) haHz
  obtain ⟨_, hi, -, d, hd, hs⟩ := hrun.toLocalRun.held_att_signed ht hle hy hW ha haH
  have hdk := hd.trans hi
  have hv := hrun.antitone (hle d hdk) haH
  obtain ⟨E', hE', hE'r, hE'h⟩ := hrun.toLocalRun.signAt_entry hv hs
  have hsub : (tr.state y k).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, k, t, ht, hle, hy, h⟩
  have hsub' : (tr.state att.val d).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨att.val, d, tr.time d, hrun.time_nonneg d,
      fun q hq => hrun.time_mono hq.le, hv, h⟩
  have heq : E' = E := hU.1 (hsub' hE') (hsub hE) (hE'r.trans haT)
  subst E'
  have hσ := σ_eq_honest_at hrun hnc (hrun.time_nonneg d)
    (fun q hq => hrun.time_mono hq.le) hv ht hle hy hE' hE
  obtain ⟨E₀, hE₀, hE₀r, hch⟩ := signed_row_covered_before_at hrun hnc
    (hrun.antitone (max_le_max le_rfl (hle d hdk)) haHz) hs
    (by rw [← hE'h, hσ]; exact hEh) hsnap hc ((hle d hdk).trans htb)
  have heq₀ : E₀ = E := hU.1 hE₀ (hsub hE) (hE₀r.trans haT)
  subst E₀
  exact ⟨W, hW, att, ha, att.val, haHz, d, hdk, hs, haT,
    hch.mono (AC.slot_mono sp (hrun.time_nonneg d) (hle d hdk)) hdk.le⟩

end Consensus.Goldilocks.Healing.Growing.Outcome

end
