module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedOrdinaryVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.MemberCompatible

public section

/-! # Selected healed-source cover

Reset geometry supplies the seed for votes extending every healed source.
Compatibility uses the shared member-comparison kernel; high-origin votes,
left-entry replay and high-origin comparison remain explicit premises.
-/

namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}

/-- Every healed source is extended by a later honest vote, using an actual reset seed. -/
theorem selected_healed_votes_of_reset
    {horizon : Time} (G : HeldStoreGeometry horizon tr H)
    (S : SelectedSourceCalls tr H horizon)
    {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (pairing : Compose.EventPairing labels) (calendar : Compose.TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {g a : Time}
    (hK : Compose.Growing.CommitteeFacts tr H (dictOfTime sp cm))
    (hcf : CommitteeFaultsUpTo (P := sp.toParams) βK cm H g horizon)
    (hβ : βK ≤ 1 / 2) (hpos : 0 < sp.committeeSize)
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ horizon → tr.awake y t)
    (hs : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) g horizon tr.projAC)
    (hcatch : ∀ x q D, x ∈ H (tr.time q) → tr.projAC.AcceptAt x q D →
      tr.time q < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F D →
      ∃ k ≤ i, tr.projAC.AcceptAt y k D ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    {ι : Type} {weights : ι → Weight (Fin sp.n)}
    {shared : Fin sp.n → Nat → Fin sp.n → Nat →
      (goldilocksNode sp).Blk → (goldilocksNode sp).Blk → ι → Prop}
    (facts : Healing.Growing.ChainAccountabilityFacts tr H horizon weights shared)
    {c : Nat} (hz0 : 0 ≤ Healing.cutZ sp.toParams g)
    (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (hhigh : ∀ x r m O, Healing.Growing.HighOrigin tr H g x r m O →
      tr.time r ≤ horizon → ∀ z q e, z ∈ H (tr.time q) → tr.time q ≤ horizon →
      AC.VoteAt tr.projAC z q e → m < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg O)
    (hleft : ∀ y i ell e, y ∈ H (tr.time i) → tr.time i ≤ horizon →
      AC.CastAt tr.projAC y i ell e → ∀ E D, E ∈ (tr.state y i).fg.tree →
      ((tr.state y i).fg.σ E.root).Th = E.root →
      Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y i).fg.σ E.root).h →
      (tr.state y i).fg.Anc E D →
      ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ D.root).h →
      ∃ v q n W, Healing.Growing.HighOrigin tr H g v q n W ∧ q < i ∧
        n < e.msg.slot ∧ Anc (tr.HonestBlocksAt H) E W)
    (reset : Healing.Growing.IsReset tr H g a) (hab : a ≤ horizon)
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine sp g a)
    (hfloor : sp.slot (AC.gbar g) + 3 ≤ sp.slot a)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hB : Compose.Growing.HealedOrigin tr H g (Healing.Growing.healedLockFloor sp a)
      (Healing.Growing.healedOriginFloor sp a) B s horizon) :
    ∀ y i e, Compose.Growing.HVoteAt tr H y i e → tr.time i ≤ horizon → s < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  intro y i e hv hib hsi
  obtain ⟨hy, ell, hc⟩ := Compose.Growing.hVoteAt_iff.mp hv
  have hk := sp.two_le_k
  have floors : Healing.Growing.healedLockFloor sp a = sp.slot a + sp.k + 5 ∧
      Healing.Growing.healedOriginFloor sp a = sp.slot a + 2 * sp.k + 4 := by
    simp only [Healing.Growing.healedLockFloor, Healing.Growing.healedOriginFloor,
      Healing.cleanLabel_eq]
    omega
  obtain ⟨x, r, m, O, ho, hr, hm⟩ :=
    selected_reset_seed_of_geometry G S pairing hrun hac.localRun hac.vstart hz0 hzb hsnap
      reset hab hq
  have ha0 := (hrun.time_nonneg r).trans hr
  have hat : a < sp.ts ((sp.slot a : Int) + 1) := by
    by_contra hn
    have := (AC.ts_le_iff_le_slot sp ha0 _).mp (not_lt.mp hn)
    omega
  have timeMargin (hs : sp.slot a ≤ s) : tr.time r < sp.ts (s + 1 : Nat) := by
    apply hr.trans_lt (hat.trans_le ((AC.ts_le_iff sp).mpr ?_))
    omega
  rcases Compose.Growing.healedOrigin_iff.mp hB with ⟨hsB, hB⟩ | ⟨hsB, hB⟩ | ⟨z, q, hqb, hB⟩
  · obtain ⟨z, q, CV, hz, hqb, hres | hop⟩ := Compose.Growing.originWithin_iff.mp hB
    · obtain ⟨x', r', m', O', ho', hrb', hrt', hm'⟩ :=
        selected_reset_seed_margin_of_geometry G S pairing hrun hac.localRun hac.vstart
          (s := s) hz0 hzb hsnap reset hab hq (by omega)
      exact selected_result_prefix_votes_of_seed_margin G S hrun calendar hac hK hcf hβ hpos
        hawake hs hcatch facts hz0 hzb hsnap hhigh hleft hz hqb hres .refl (by omega)
        ho' hrb' hrt' hm' i hib y ell e hy hc hsi
    · exact selected_lock_source_votes_of_healthy G S hrun calendar hac hK hcf hβ hpos
        hawake hs hcatch facts hz0 hzb hsnap hhigh hleft hz hqb (Or.inl ⟨CV, Or.inr hop⟩)
        (by omega) ho (hr.trans hab) (timeMargin (by omega)) (by omega) i hib y ell e hy hc hsi
  · obtain ⟨z, q, hz, hqb, hlock⟩ := Compose.Growing.lockWithin_iff.mp hB
    exact selected_lock_source_votes_of_healthy G S hrun calendar hac hK hcf hβ hpos
      hawake hs hcatch facts hz0 hzb hsnap hhigh hleft hz hqb hlock (by omega) ho
      (hr.trans hab) (timeMargin (by omega)) (by omega) i hib y ell e hy hc hsi
  · exact hhigh z q s B hB hqb y i e hy hib ⟨ell, hc⟩ hsi

/-- Selected healed sources are compatible when their votes and high origins agree. -/
theorem selected_healed_compatible_of_votes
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
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {g a : Time}
    (hK : Compose.Growing.CommitteeFacts tr H (dictOfTime sp cm))
    (hcf : CommitteeFaultsUpTo (P := sp.toParams) βK cm H g horizon)
    (hβ : βK ≤ 1 / 2) (hpos : 0 < sp.committeeSize)
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ horizon → tr.awake y t)
    (hs : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) g horizon tr.projAC)
    (hfloor : sp.slot (AC.gbar g) + 3 ≤ sp.slot a)
    (votes : ∀ C s, Compose.Growing.HealedOrigin tr H g (Healing.Growing.healedLockFloor sp a)
      (Healing.Growing.healedOriginFloor sp a) C s horizon →
      ∀ y i e, Compose.Growing.HVoteAt tr H y i e → tr.time i ≤ horizon → s < e.msg.slot →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg C)
    (high : ∀ x i s C x' i' s' C',
      Healing.Growing.HighOrigin tr H g x i s C → tr.time i ≤ horizon →
      Healing.Growing.HighOrigin tr H g x' i' s' C' → tr.time i' ≤ horizon →
      Compatible (tr.HonestBlocksAt H) C C')
    {C C' : AC.Blk sp.n (List (FG.Att sp.n))} {s s' : Nat}
    (hC : Compose.Growing.HealedOrigin tr H g (Healing.Growing.healedLockFloor sp a)
      (Healing.Growing.healedOriginFloor sp a) C s horizon)
    (hC' : Compose.Growing.HealedOrigin tr H g (Healing.Growing.healedLockFloor sp a)
      (Healing.Growing.healedOriginFloor sp a) C' s' horizon) :
    Compatible (tr.HonestBlocksAt H) C C' := by
  have hk := sp.two_le_k
  have hts (u : Nat) (hu : Healing.Growing.healedLockFloor sp a ≤ u) :
      Healing.cutZ sp.toParams g ≤ sp.ts u := by
    rw [Healing.cutZ_eq]
    simp only [Healing.Growing.healedLockFloor, Healing.cleanLabel_eq] at hu
    exact (AC.ts_le_iff sp).mpr (by omega)
  apply Compose.Growing.SleepyKernel.member_compatible hac.localRun.coherent
    (by simp only [Healing.Growing.healedOriginFloor]; omega) ?_ ?_ votes ?_ high hC hC'
  · intro C s hC
    exact selected_healed_member_below_origin_geometry G S hrun hC
  · intro C s hs' hC
    exact selected_origin_supporter_of_healthy hrun calendar hac S hK hcf hβ hpos
      hawake hs (hts s hs') hC
  · intro C C' s hs' hC hC'
    obtain ⟨x, i, CV, hx, hib, hC⟩ := Compose.Growing.originWithin_iff.mp hC
    obtain ⟨x', i', CV', hx', hib', hC'⟩ := Compose.Growing.originWithin_iff.mp hC'
    exact selected_sources_same_label_of_healthy hac hK hcf hβ hpos hs hx hx' hib hib'
      (hts s hs') hC hC'

end Consensus.Goldilocks.Generic
