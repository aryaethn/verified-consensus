module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedFrozen
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedLowFinal

/-! # Selected high-origin domain composition

Frozen receipt and low finalized-tip ancestry are derived here, not requested
as source-cover premises. Left-entry origins and the earlier-origin comparison
remain inputs for native replay and strong vote induction to discharge.
The intermediate synchrony input is exactly
`SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
  (tr.HonestBlocksAt H) g horizon tr.projAC`;
native composition discharges it with `nativeACTrace_syncACAt`, not a new
dynasty row endpoint premise.
-/

public section

namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {horizon : Time} {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- Frozen-tree ancestor closure turns the relayed descendant into actual
receipt of the high-origin target itself. -/
theorem selected_high_origin_frozen_mem_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    (hpos : 0 < sp.committeeSize)
    {g : Time} {x y : Fin sp.n} {r l k c : Nat}
    {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x r l O) (hrb : tr.time r ≤ horizon)
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (hcount : 2 * (K.committee l ∩ (H (tr.time r))ᶜ).ncard < sp.committeeSize)
    (hsync : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g horizon tr.projAC)
    (hy : y ∈ H (tr.time k)) (hkb : tr.time k ≤ horizon)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e) (hl : l < e.msg.slot)
    (hFO : Anc (tr.HonestBlocksAt H) ell.frame.F O) :
    O ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot := by
  obtain ⟨W, hW, hOW⟩ := selected_high_origin_frozen_head_geometry G S hrun hac hK hpos
    ho hrb hz0 hzb hsnap hcount hsync hy hc hl hFO
  have hr := hac.localRun.upTo (hrun.time_nonneg k)
  have hfr := S.frame y k ell hy hkb (Compose.projAC_callAt.mp hc.1)
  have hPhi : FrameOK ell.frame := hfr ▸ G.frameOK y k (tr.time k)
    (hrun.time_nonneg k) hkb (fun _ hq => hrun.time_mono hq.le) hy
  have hPhiU : ell.frame.tree ⊆ tr.HonestBlocksAt H := by
    intro D hD
    rw [hfr] at hD
    exact ⟨y, k, tr.time k, hrun.time_nonneg k,
      fun _ hq => hrun.time_mono hq.le, hy, hD.1⟩
  have hO := AC.frame_mem_of_between sp hr.coherent hPhi hPhiU hW.1 hOW hFO
  exact AC.voterBlockTree_ancU hr.toU hac.vstart hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) W hW O
    (ProtocolBlocks.Frame.anc_tree_of_anc_U hr.coherent hPhi hPhiU hO hOW hW.1)

/-- A selected high origin is finalized or viable in the actual vote domain.
Receipt, frozen descendants and low-final ancestry follow from native AC and
shared-snapshot accountability; only causal origin production remains explicit. -/
theorem selected_high_origin_vote_domain_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    (hpos : 0 < sp.committeeSize)
    {ι : Type} {weights : ι → Weight (Fin sp.n)}
    {shared : Fin sp.n → Nat → Fin sp.n → Nat →
      (goldilocksNode sp).Blk → (goldilocksNode sp).Blk → ι → Prop}
    (facts : Healing.Growing.ChainAccountabilityFacts tr H horizon weights shared)
    {g : Time} {c : Nat}
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (hcount : ∀ x r l O, Healing.Growing.HighOrigin tr H g x r l O →
      tr.time r ≤ horizon →
      2 * (K.committee l ∩ (H (tr.time r))ᶜ).ncard < sp.committeeSize)
    (hsync : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g horizon tr.projAC)
    {y x : Fin sp.n} {k r l : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x r l B) (hrb : tr.time r ≤ horizon)
    (hy : y ∈ H (tr.time k)) (hkb : tr.time k ≤ horizon)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e) (hl : l < e.msg.slot)
    (hleft : ∀ E C, E ∈ (tr.state y k).fg.tree →
      ((tr.state y k).fg.σ E.root).Th = E.root →
      Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y k).fg.σ E.root).h →
      (tr.state y k).fg.Anc E C →
      ((tr.state y k).fg.σ E.root).h < ((tr.state y k).fg.σ C.root).h →
      ∃ v q m O, Healing.Growing.HighOrigin tr H g v q m O ∧ q < k ∧
        m < e.msg.slot ∧ Anc (tr.HonestBlocksAt H) E O)
    (hcompare : ∀ v q m O, Healing.Growing.HighOrigin tr H g v q m O → q < k →
      Compatible (tr.HonestBlocksAt H) B O) :
    Anc (tr.HonestBlocksAt H) B ell.frame.F ∨
      B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot) := by
  apply selected_held_target_vote_domain_of_geometry G S hrun hac.localRun hac.vstart
    hy hkb hc
    (fun hFB => selected_high_origin_frozen_mem_geometry G S hrun hac hK hpos ho hrb
      hz0 hzb hsnap (hcount x r l B ho hrb) hsync hy hkb hc hl hFB)
    hleft hcompare
    (fun v q m O hO hqb hm hFO => selected_high_origin_frozen_head_geometry G S hrun
      hac hK hpos hO hqb hz0 hzb hsnap (hcount v q m O hO hqb) hsync hy hc hm hFO)
    ho hrb hl (Or.inl .refl)
  intro hlow
  exact selected_low_finalized_below_origin_geometry G S hrun facts
    (hrun.time_nonneg k) hkb (fun q hq => hrun.time_mono hq.le) hy hlow ho hrb

/-- Strong vote induction discharges the earlier-origin comparisons needed by
the finite-domain split. Native left-entry production and numerical service
and synchrony facts remain explicit; domain membership is not a premise. -/
theorem selected_high_origin_votes_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    (hpos : 0 < sp.committeeSize)
    {ι : Type} {weights : ι → Weight (Fin sp.n)}
    {shared : Fin sp.n → Nat → Fin sp.n → Nat →
      (goldilocksNode sp).Blk → (goldilocksNode sp).Blk → ι → Prop}
    (facts : Healing.Growing.ChainAccountabilityFacts tr H horizon weights shared)
    {g : Time} {c : Nat}
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (hcount : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
      tr.time i ≤ horizon →
      2 * (K.committee j ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hcountEnd : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
      tr.time i ≤ horizon →
      2 * (K.committee j ∩ (H horizon)ᶜ).ncard < sp.committeeSize)
    (horiginSync : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
      tr.time i ≤ horizon → SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
        (tr.HonestBlocksAt H) (sp.ts j) (sp.ts (j + 1 : Nat) + sp.Δ) tr.projAC)
    (htransfer : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
      tr.time i ≤ horizon → ∀ y k ell e, y ∈ H (tr.time k) →
      AC.CastAt tr.projAC y k ell e → tr.time k ≤ horizon → j < e.msg.slot →
      (∀ m, j ≤ m → m < e.msg.slot →
        SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H (tr.HonestBlocksAt H)
          g (sp.ts m + 2 * sp.Δ) tr.projAC) ∧
      SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H (tr.HonestBlocksAt H)
        (sp.ts j) (tr.time k) tr.projAC ∧
      (∀ m, j ≤ m → m < e.msg.slot →
        AC.FaultBoundK K m tr.projAC (H (tr.time k)) (tr.time k)) ∧
      2 * (K.committee e.msg.slot ∩ (H (tr.time k))ᶜ).ncard < sp.committeeSize ∧
      ∀ m, j < m → e.msg.slot = m + 1 →
        sp.committeeSize ≤ 2 * {z | z ∈ H (tr.time k) ∧ ∃ q e', z ∈ H (tr.time q) ∧
          AC.VoteAt tr.projAC z q e' ∧ e'.msg.slot = m}.ncard)
    (hsync : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g horizon tr.projAC)
    (hleft : ∀ y k ell e, y ∈ H (tr.time k) → tr.time k ≤ horizon →
      AC.CastAt tr.projAC y k ell e → ∀ E C, E ∈ (tr.state y k).fg.tree →
      ((tr.state y k).fg.σ E.root).Th = E.root →
      Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y k).fg.σ E.root).h →
      (tr.state y k).fg.Anc E C →
      ((tr.state y k).fg.σ E.root).h < ((tr.state y k).fg.σ C.root).h →
      ∃ v q m O, Healing.Growing.HighOrigin tr H g v q m O ∧ q < k ∧
        m < e.msg.slot ∧ Anc (tr.HonestBlocksAt H) E O) :
    ∀ k, tr.time k ≤ horizon → ∀ x i j B,
      Healing.Growing.HighOrigin tr H g x i j B → tr.time i ≤ horizon →
      ∀ y ell e, y ∈ H (tr.time k) → AC.CastAt tr.projAC y k ell e → j < e.msg.slot →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  apply selected_high_origin_votes_of_domain G S hrun hac hK hpos hz0 hzb hsnap
    hcount hcountEnd horiginSync htransfer
  intro x i j B ho hib y k ell e hy hc hkb hj hcompare _
  exact selected_high_origin_vote_domain_geometry G S hrun hac hK hpos facts hz0 hzb
    hsnap hcount hsync ho hib hy hkb hc hj (hleft y k ell e hy hkb hc)
    (fun z d n O hO hdk => hcompare z d n O hdk hO)

end Consensus.Goldilocks.Generic

end
