module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedVotes
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected reset seeds

The actual reset signature traces through its report to a high-origin write.
Only held geometry, source calls and native AC execution are used; no stock FG
execution or seed-existence premise is required.
-/

namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {horizon : Time} {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- The reset signature occurs strictly after the actual snapshot cut. -/
theorem selected_cutZ_lt_reset_of_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {g a : Time} {c : Nat}
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (reset : Healing.Growing.IsReset tr H g a) (hab : a ≤ horizon) :
    Healing.cutZ sp.toParams g < a := by
  obtain ⟨y, k, att, hy, ⟨C, hc⟩, hh, hka⟩ := reset.1
  obtain ⟨q, _, _, hqk, E, hE, _, _, hEh, _⟩ := selected_sign_from_report_of_geometry G S
    hrun (hrun.antitone (le_max_right _ _) hy) (hka ▸ hab) hc
  have hhigh : Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y q).fg.σ E.root).h := by
    rw [hEh, hh]
  have hlt := selected_snapshot_lt_of_high_geometry G hrun.time_mono hz0 hzb hsnap
    (hrun.antitone (le_max_left _ _) hy) hE hhigh
  exact hlt.trans_le (hqk.trans hka).le

/-- The reset signature supplies a high origin written by the reset time. -/
theorem selected_reset_seed_of_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (pairing : Compose.EventPairing labels)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : Growing.ACLocalRun (goldilocksNode sp) H (tr.HonestBlocksAt H) tr.projAC acIni)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (acIni y))
    {g a : Time} {c : Nat}
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (reset : Healing.Growing.IsReset tr H g a) (hab : a ≤ horizon)
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g a) :
    ∃ x r m O, Healing.Growing.HighOrigin tr H g x r m O ∧
      tr.time r ≤ a ∧ m ≤ sp.slot a := by
  obtain ⟨⟨x, d, att, hx, hs, hh, ht⟩, _⟩ := reset
  obtain ⟨r, hrd, m, O, ho, _⟩ :=
    selected_high_signed_entry_origin_of_geometry G S pairing hrun hac hini hz0 hzb hsnap
      hx hs (ht.trans_le hab) (by omega) (by simpa only [ht] using hq)
  have hr : tr.time r ≤ a := (hrun.time_mono hrd.le).trans ht.le
  obtain ⟨_, D, CV, _, hfl, _⟩ := selected_highOrigin_raw_head_at G S hrun ho (hr.trans hab)
  have hts : sp.ts m ≤ tr.time r := by
    rcases hfl with ⟨ell, C, hu, _⟩ | ⟨ell, A, _, hslot, _⟩
    · have htime : tr.time r = sp.ts m + 6 * sp.Δ := hu.2.2.1
      linarith [sp.toParams.hΔ]
    · exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg r) (m : Int)).mpr
        (by rw [show sp.slot (tr.time r) = m from hslot])
  refine ⟨x, r, m, O, ho, hr, ?_⟩
  exact_mod_cast (AC.ts_le_iff_le_slot sp ((hrun.time_nonneg r).trans hr) (m : Int)).mp
    (hts.trans hr)

/-- A result label beyond the reset supplies both strict seed-margin bounds. -/
theorem selected_reset_seed_margin_of_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (pairing : Compose.EventPairing labels)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : Growing.ACLocalRun (goldilocksNode sp) H (tr.HonestBlocksAt H) tr.projAC acIni)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (acIni y))
    {g a : Time} {c s : Nat}
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (reset : Healing.Growing.IsReset tr H g a) (hab : a ≤ horizon)
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g a)
    (hmargin : sp.slot a + sp.k ≤ s) :
    ∃ x r m O, Healing.Growing.HighOrigin tr H g x r m O ∧
      tr.time r ≤ horizon ∧ tr.time r < sp.ts (s + 2 - sp.k : Nat) ∧
      m < s + 1 - sp.k := by
  obtain ⟨x, r, m, O, ho, hr, hm⟩ :=
    selected_reset_seed_of_geometry G S pairing hrun hac hini hz0 hzb hsnap reset hab hq
  have ha0 := (hrun.time_nonneg r).trans hr
  have hat : a < sp.ts ((sp.slot a : Int) + 1) := by
    by_contra hn
    have := (AC.ts_le_iff_le_slot sp ha0 _).mp (not_lt.mp hn)
    omega
  have hslot : (sp.slot a : Int) + 1 ≤ (s + 2 - sp.k : Nat) := by omega
  exact ⟨x, r, m, O, ho, hr.trans hab,
    hr.trans_lt (hat.trans_le ((AC.ts_le_iff sp).mpr hslot)), by omega⟩

end Consensus.Goldilocks.Generic

end
