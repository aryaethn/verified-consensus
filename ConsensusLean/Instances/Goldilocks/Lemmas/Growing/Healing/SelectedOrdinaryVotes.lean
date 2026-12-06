module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSourceCompare
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedCounts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.RawWriterTree
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedParticipation
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.RegularTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.UnanimousStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Next
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Selected ordinary fast-source vote induction

Native raw-writer receipt and the finite height split supply the vote domain.
First and later transfers reuse the native service kernels. Strong cut induction
discharges earlier target votes, and healthy participation derives all transfer
budgets. The reset seed and native left-entry origins remain independent inputs.
-/

public section
namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}

private theorem ordinary_fast_transfer
    {acIni : Fin sp.n → AC.ACState sp.n} {proposer : Nat → Fin sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hPK : AC.CommitteePAt K tr.projAC H)
    (hTK : AC.CommitteeTAt K tr.projAC H)
    (hsize : ∀ s, (K.committee s).ncard = sp.committeeSize)
    {g horizon : Time}
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    {x y : Fin sp.n} {r s i : Nat} {B C : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (AC.Vote sp.n)} (hx : x ∈ H (tr.time r))
    (hfast : AC.FastLockAt tr.projAC x r s C CV)
    (hBC : Anc (tr.HonestBlocksAt H) B C) (hgs : AC.gbar g ≤ sp.ts s)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hib : tr.time i ≤ horizon)
    (hc : AC.CastAt tr.projAC y i ell e) (hsi : s < e.msg.slot)
    (hvi : Anc (tr.HonestBlocksAt H) B ell.frame.F ∨
      B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot))
    (hsync : ∀ m, s ≤ m → m < e.msg.slot →
      SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
        g (sp.ts m + 2 * sp.Δ) tr.projAC)
    (hfirst : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      (sp.ts s) (tr.time i) tr.projAC)
    (hfault : ∀ m, s ≤ m → m < e.msg.slot →
      AC.FaultBoundK K m tr.projAC (H (tr.time i)) (tr.time i))
    (hcount : 2 * (K.committee e.msg.slot ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hhalf : ∀ m, s < m → e.msg.slot = m + 1 →
      sp.committeeSize ≤ 2 * {z | z ∈ H (tr.time i) ∧ ∃ q e', z ∈ H (tr.time q) ∧
        AC.VoteAt tr.projAC z q e' ∧ e'.msg.slot = m}.ncard)
    (hprior : ∀ z q e', q < i → z ∈ H (tr.time q) → AC.VoteAt tr.projAC z q e' →
      s < e'.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt hr hy hc'.1
  obtain ⟨⟨D, hD, hDr, hFD⟩, _⟩ := Compose.cast_head_fcRoot hr hac.vstart hy hc'
  rcases hvi with hBF | hvi
  · exact ⟨D, hPhiU hD, hDr, hBF.trans (hFD.mono hPhiU)⟩
  have hFB := (hPhi.rooted.2 B hvi.1.1).mono hPhiU
  have earlier : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i e.msg.slot B :=
    fun z q hq hz e' hv hs => hprior z q e' hq hz hv (by omega)
  by_cases hs : e.msg.slot = s + 1
  · exact Healing.Growing.KernelProof.first_transfer_service_atWith hac hPK hTK hsize
      (hsync s le_rfl hsi) hcatch hgs hx hy hfast hBC hc hs hfirst hFB
      (hfault s le_rfl hsi) (by simpa only [hs] using hcount)
      (Or.inl (by simpa only [← hs] using hvi)) (by simpa only [hs] using earlier)
  · obtain ⟨m, hm⟩ : ∃ m, e.msg.slot = m + 1 := ⟨e.msg.slot - 1, by omega⟩
    have hsm : s < m := by omega
    have hall : ∀ z q e', z ∈ H (tr.time q) → AC.VoteAt tr.projAC z q e' →
        e'.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B := by
      rintro z q e' hz ⟨ell', hcq⟩ hslot
      have hzs := (AC.castAt_specU (hac.localRun.upTo (hac.localRun.time_nonneg q)).toU hz
        (AC.upTo_castAt.mpr ⟨le_rfl, hcq⟩)).2.1
      have hys := (AC.castAt_specU hr.toU hy hc').2.1
      change e'.msg.slot = sp.slot (tr.time q) at hzs
      change e.msg.slot = sp.slot (tr.time i) at hys
      change e'.msg.slot = m at hslot
      have hqi : q < i := by
        by_contra hn
        have hmono := AC.slot_mono sp (hac.localRun.time_nonneg i)
          (hac.localRun.time_mono (not_lt.mp hn))
        change sp.slot (tr.time i) ≤ sp.slot (tr.time q) at hmono
        omega
      exact hprior z q e' hqi hz ⟨ell', hcq⟩ (by omega)
    apply AC.Growing.next_transfer_from hac K hPK hTK hsize hy hc hm hall
      (hhalf m hsm hm) ?_ (hfault m hsm.le (by omega))
      (by change 2 * (K.committee (m + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize
          simpa only [hm] using hcount) (Or.inl (by simpa only [← hm] using hvi))
      (by simpa only [hm] using earlier)
    exact Healing.Growing.UnanimousStep.carry_votes_of_extending_atWith hac
      (hsync m hsm.le (by omega)) hcatch (fun z q e' hz hv _ hs => hall z q e' hz hv hs)
      (hgs.trans ((AC.ts_le_iff sp).mpr (by omega))) hy hc hm hib hFB

private theorem ordinary_domain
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
    (hcatch : ∀ x q D, x ∈ H (tr.time q) → tr.projAC.AcceptAt x q D →
      tr.time q < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i → tr.time i ≤ horizon →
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
    {B C : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hC : Compose.Growing.OriginWithin tr H C s horizon)
    (hBC : Anc (tr.HonestBlocksAt H) B C)
    (hcut : Healing.cutZ sp.toParams g ≤ sp.ts s)
    {y x : Fin sp.n} {i r m : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x r m O) (hrb : tr.time r ≤ horizon)
    (hri : r < i) (hm : m < s)
    (hy : y ∈ H (tr.time i)) (hib : tr.time i ≤ horizon)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hsi : s < e.msg.slot)
    (hleft : ∀ E D, E ∈ (tr.state y i).fg.tree →
      ((tr.state y i).fg.σ E.root).Th = E.root →
      Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y i).fg.σ E.root).h →
      (tr.state y i).fg.Anc E D →
      ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ D.root).h →
      ∃ v q n W, Healing.Growing.HighOrigin tr H g v q n W ∧ q < i ∧
        n < e.msg.slot ∧ Anc (tr.HonestBlocksAt H) E W)
    (hprior : ∀ z q e, q < i → z ∈ H (tr.time q) → AC.VoteAt tr.projAC z q e →
      s < e.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e.msg B) :
    Anc (tr.HonestBlocksAt H) B ell.frame.F ∨
      B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot) := by
  have compare : ∀ {v q n W}, Healing.Growing.HighOrigin tr H g v q n W →
      tr.time q ≤ horizon → q < i → Compatible (tr.HonestBlocksAt H) B W :=
    fun hW hqb hqi => selected_source_compatible_high_before G S hrun calendar hac hK hcf hβ
      hpos hawake hs hhigh hC hBC hcut hprior hW hqb hqi
  apply selected_held_target_vote_domain_of_geometry G S hrun hac.localRun hac.vstart hy hib hc
    (fun hFB => ?_) hleft
    (fun v q n W hW hqi => compare hW ((hrun.time_mono hqi.le).trans hib) hqi)
    (fun v q n W hW hqb hn hFW => selected_high_origin_frozen_head_geometry G S hrun
      hac hK hpos hW hqb hz0 hzb hsnap
      (selected_high_origin_committee_count_geometry G S hrun hac hcf hβ hpos hK.hsize
        hW hqb hz0 hzb hsnap (hrun.time_nonneg q) hqb) hs hy hc hn hFW)
    ho hrb (by omega) (compare ho hrb hri)
    (fun hlow => selected_low_finalized_below_origin_geometry G S hrun facts
      (hrun.time_nonneg i) hib (fun q hq => hrun.time_mono hq.le) hy hlow ho hrb)
  obtain ⟨z, q, CV, hz, hqb, hw⟩ := Compose.Growing.originWithin_iff.mp hC
  have hsvc : AC.Growing.ServiceWindowBefore H (tr.HonestBlocksAt H)
      (AC.gbar g) horizon tr.projAC := by
    have bound (y : Fin sp.n) (j : Nat) (t : Time) : t ≤ tr.projAC.deadline y j t := by
      unfold ACTrace.deadline
      rcases tr.projAC.lastWake y j with _ | w
      · change t ≤ t + sp.Δ; linarith [sp.toParams.hΔ]
      · change t ≤ max t w + sp.Δ
        linarith [le_max_left t w, sp.toParams.hΔ]
    constructor
    · intro x i v hx hv hg y j ell hy hc hb hd
      exact (AC.messageServedBefore_iff _ _ _ _).mpr
        (Or.inl (hs.1 x i v hx hv ((AC.le_gbar g).trans hg)
          ((bound y j _).trans hb) y j ell hy hc hd))
    · intro x i D hx ha hg y j ell hy hc hb hd hF
      exact hs.2 x i D hx ha ((AC.le_gbar g).trans hg)
        ((bound y j _).trans hb) y j ell hy hc hd hF
  apply AC.Growing.raw_writer_voterBlockTree_window_before_at (CV := CV) (s := s)
    hpos hac.localRun hac.vstart
    hsvc hcatch hz hy ?_ hBC hc (by omega) hib ?_ hFB
  · rcases hw with hw | hw
    · exact Or.inl hw
    · exact Or.inr (Or.inr hw)
  · have hs' := (AC.ts_le_iff sp).mpr (show (s : Int) ≤ (e.msg.slot : Int) - 1 by omega)
    have hbase := Healing.gbar_le_of_cutZ_le sp hcut
    linarith only [hs', hbase, sp.toParams.hΔ]

/-- Every later honest vote extends an ordinary-source ancestor supported by
a fast write at the same label. The actual earlier reset seed closes the
low-height branch; high-origin votes and native replay supply the other inputs. -/
theorem selected_ordinary_fast_votes_of_healthy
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
    {B C D : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hC : Compose.Growing.OriginWithin tr H C s horizon)
    (hBC : Anc (tr.HonestBlocksAt H) B C)
    (hcut : Healing.cutZ sp.toParams g ≤ sp.ts s)
    {w : Fin sp.n} {q : Nat} {CV : Set (AC.Vote sp.n)}
    (hw : w ∈ H (tr.time q)) (hfast : AC.FastLockAt tr.projAC w q s D CV)
    (hBD : Anc (tr.HonestBlocksAt H) B D)
    {x : Fin sp.n} {r m : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x r m O) (hrb : tr.time r ≤ horizon)
    (hrt : tr.time r < sp.ts (s + 1 : Nat)) (hm : m < s) :
    ∀ i, tr.time i ≤ horizon → ∀ y ell e, y ∈ H (tr.time i) →
      AC.CastAt tr.projAC y i ell e → s < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hib y ell e hy hc hsi
    have prior : ∀ z q e', q < i → z ∈ H (tr.time q) → AC.VoteAt tr.projAC z q e' →
        s < e'.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B := by
      rintro z q e' hqi hz ⟨ell', hc'⟩ hse
      exact ih q hqi ((hrun.time_mono hqi.le).trans hib) z ell' e' hz hc' hse
    have hslot := (AC.castAt_specU (hac.localRun.upTo (hrun.time_nonneg i)).toU hy
      (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1
    change e.msg.slot = sp.slot (tr.time i) at hslot
    have hts : sp.ts (s + 1 : Nat) ≤ tr.time i :=
      (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).mpr (by omega)
    have hri : r < i := by
      by_contra hn
      exact (not_lt_of_ge (hts.trans (hrun.time_mono (not_lt.mp hn)))) hrt
    have domain := ordinary_domain G S hrun calendar hac hK hcf hβ hpos hawake hs
      (fun x q D hx ha hg y i ell hy hc ht _ hF => hcatch x q D hx ha hg y i ell hy hc ht hF)
      facts hz0 hzb hsnap hhigh hC hBC hcut ho hrb hri hm hy hib hc hsi
      (hleft y i ell e hy hib hc) prior
    obtain ⟨hsync, hfirst, hfault, hcount, hhalf⟩ :=
      selected_transfer_service_of_awake hrun calendar hac hawake hcf hβ hpos hK hs
        hcut hy hc hib hsi
    exact ordinary_fast_transfer hac hK.hP (selected_committeeTAt hrun hac hK) hK.hsize
      hcatch hw hfast hBD (Healing.gbar_le_of_cutZ_le sp hcut) hy hib hc hsi domain
      hsync hfirst hfault hcount hhalf prior

end Consensus.Goldilocks.Generic
end
