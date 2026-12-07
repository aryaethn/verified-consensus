module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.SeedRelay

public section

/-! # One selected reset seed transported to every later guarded call -/

namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {horizon : Time} {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- The reset signature supplies a single actual high origin, held at every
later independently honest AC call whose finalized guard it extends. -/
theorem selected_reset_seed_held_at_call
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (pairing : Compose.EventPairing labels)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {g a : Time} {c : Nat}
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (reset : Healing.Growing.IsReset tr H g a) (hab : a ≤ horizon)
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g a)
    (sync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) g horizon tr.projAC)
    (restart : ∀ y k, y ∈ H (tr.time k) → tr.time k ≤ horizon →
      tr.projAC.RestartAt y k → tr.time k ≤ sp.ts (sp.slot (AC.gbar g) + 1 : Nat))
    (catchUp : ∀ x q D, x ∈ H (tr.time q) → tr.projAC.AcceptAt x q D →
      tr.time q < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F D →
      ∃ k ≤ i, tr.projAC.AcceptAt y k D ∧ tr.time k < AC.gbar g + 2 * sp.Δ) :
    ∃ x r m O, Healing.Growing.HighOrigin tr H g x r m O ∧ tr.time r ≤ a ∧
      m ≤ sp.slot a ∧ ∀ y j (ell : ACLabel (goldilocksNode sp)),
        y ∈ H (tr.time j) → tr.projAC.CallAt y j ell →
        a + sp.Δ ≤ tr.time j → tr.time j ≤ horizon →
        Anc (tr.HonestBlocksAt H) ell.frame.F O → O ∈ ell.frame.tree := by
  obtain ⟨x, r, m, O, ho, hr, hm⟩ := selected_reset_seed_of_geometry G S pairing hrun
    hac.localRun hac.vstart hz0 hzb hsnap reset hab hq
  have hcut : Healing.cutZ sp.toParams g < a := by
    obtain ⟨y, k, att, hy, ⟨C, hc⟩, hh, hka⟩ := reset.1
    obtain ⟨q, _, _, hqk, E, hE, _, _, hEh, _⟩ := selected_sign_from_report_of_geometry G S
      hrun (hrun.antitone (le_max_right _ _) hy) (hka ▸ hab) hc
    have hhigh : Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y q).fg.σ E.root).h := by
      rw [hEh, hh]
    have hlt := selected_snapshot_lt_of_high_geometry G hrun.time_mono hz0 hzb hsnap
      (hrun.antitone (le_max_left _ _) hy) hE hhigh
    exact hlt.trans_le (hqk.trans hka).le
  refine ⟨x, r, m, O, ho, hr, hm, ?_⟩
  intro y j ell hy hc haj hjb hF
  exact Compose.Growing.SleepyKernel.high_origin_held_at_call hac hrun.time_nonneg
    hrun.time_mono hrun.antitone sync restart catchUp hcut ho hr hy hc haj hjb hF

end Consensus.Goldilocks.Generic
end
