module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedReaderGate
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedS5Record
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedGate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.HealthyEffective
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Served
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Batch
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing
open AC (ACParams Payload Vote)
open Obligations

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

omit D in
private theorem compatible_tree {Φ : AC.Frm sp.n (List (FG.Att sp.n))}
    (hΦ : FrameOK Φ) (hU : Coherent (tr.HonestBlocksAt H))
    (hΦU : Φ.tree ⊆ tr.HonestBlocksAt H) {X Y}
    (hX : X ∈ Φ.tree) (hY : Y ∈ Φ.tree)
    (h : Compatible (tr.HonestBlocksAt H) X Y) : Compatible Φ.tree X Y :=
  h.imp (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hX h hY)
    (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hY h hX)

/-- The selected reader bridge consumes the invariant and restored-vote result
as intermediate conclusions, without adding primitive outage premises. -/
theorem outage_reader_bridge_at_with
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    (hinv : ∀ i, OutageLockInvWith D i)
    (hall : ∀ y k e, HVoteAt tr H y k e → D.r < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : Anc (tr.HonestBlocksAt H) B D.P)
    {y : Fin sp.n} {j : Nat} {t : Time} (hy : y ∈ H t) (ht0 : 0 ≤ t) (hth : t ≤ horizon)
    (G : OutageReaderGate tr H D.b₁ y j t)
    (hBK : ∀ d ≤ t, CommitteeBoundsFrom tr H D.K 0 d) :
    Anc (tr.HonestBlocksAt H) B (Regimes.readAfter tr y j t) := by
  classical
  have hU := D.coherent
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hts1 : ∀ s : Nat, sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := by
    intro s; simp only [ACParams.ts]; push_cast; ring
  set st := tr.state y j
  have hjt : ∀ k < j, tr.time k ≤ t := G.read.1.1
  have hΦ := D.geometry.frameOK y j t ht0 hth hjt hy
  have hΦU : (Node.frame st).tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨y, j, t, ht0, hjt, hy, hX.1⟩
  have hbefore : ∀ c, tr.time c ≤ t → c < j := by
    intro c hc
    by_contra h
    exact absurd (G.read.2.trans_le ((D.hrun.time_mono (not_lt.mp h)).trans hc)) (lt_irrefl t)
  have hGt : tr.time G.cut = sp.ts G.slot + 6 * sp.Δ := G.update.2.2.1
  have hGtt : tr.time G.cut ≤ t := hGt ▸ G.gate_le
  have hyG := D.hrun.antitone hGtt hy
  obtain ⟨hfc, hviab⟩ := reader_frame_by_with D hinv ht0 hth hjt hy t hB
  have hlocks := (hinv j).liveLockBlocks_compatible_with le_rfl ht0 hth hjt hy t hB
  suffices hrh : Anc (tr.HonestBlocksAt H) B
      ((AC.lookup (Node.frame st) st.ac.latestConfirmed).getD (Node.frame st).F) ∧
      Anc (tr.HonestBlocksAt H) B (AC.acHead sp st.ac (Node.frame st) t) from
    (exposed_prefix_preserved_of_record_head hU hΦ hΦU).2 hrh
  by_cases hA : Anc (tr.HonestBlocksAt H) B st.fg.F
  · refine ⟨?_, anc_acHead_of_current_certificate hΦ hΦU (Or.inl hA)⟩
    have hR : (AC.lookup (Node.frame st) st.ac.latestConfirmed).getD (Node.frame st).F ∈
        (Node.frame st).tree := by
      cases he : AC.lookup (Node.frame st) st.ac.latestConfirmed with
      | none => exact hΦ.rooted.1
      | some E => exact (AC.lookup_eq_some he).1
    exact hA.trans ((hΦ.rooted.2 _ hR).mono hΦU)
  have hFt := hfc.resolve_right hA
  have hFc : ∀ c, c ≤ j → Anc (tr.HonestBlocksAt H) (tr.state y c).fg.F st.fg.F :=
    fun c hc => D.geometry.F_mono y j t ht0 hth hjt hy c hc
  refine ⟨?_, ?_⟩
  · by_cases hE : ∃ c ell, AC.UpdateAt tr.projAC y c D.r ell
    · obtain ⟨c, ell, hu⟩ := hE
      have hrs := D.hr.2 G.slot G.restored
      have hct : tr.time c ≤ t := by
        have h1 : tr.time c = sp.ts D.r + 6 * sp.Δ := hu.2.2.1
        have h2 := ts_le_ts (sp := sp) hrs
        linarith [G.gate_le]
      exact hB.trans (record_above_of_update_r_by_with D hS hinv
        (D.hrun.antitone hct hy) hu (hbefore c hct) ht0 hth hjt hy)
    have hrs : D.r < G.slot :=
      lt_of_le_of_ne (D.hr.2 G.slot G.restored) fun h => hE ⟨G.cut, G.label, h ▸ G.update⟩
    have hcj := hbefore G.cut hGtt
    have hmaj := extending_majority_after_r_at_with D hall hrs
      (d := tr.time G.cut) (by rw [hGt]; linarith) hGt.le (hBK _ hGtt)
    have hFG := (D.hrun.cutLaw y G.cut _ (projAC_callAt.mp G.update.1) hyG).1
    have hFB : Anc (tr.HonestBlocksAt H) G.label.frame.F D.P := by
      rw [hFG]
      exact ((hFc G.cut hcj.le).trans hFt).trans hB
    obtain ⟨⟨C, CV, hR⟩, hresult⟩ := gate_result_extends_at_with D hyG (hS y)
      G.update G.restored hmaj hFB
    exact hB.trans (record_above_from_at_with D hinv G.update hR hrs.le
      (hresult C CV hR) hcj ht0 hth hjt hy)
  · have hrq : D.r < G.slot + 1 := Nat.lt_succ_of_le (D.hr.2 G.slot G.restored)
    have hmaj := extending_majority_after_r_at_with D hall hrq (d := t)
      (by rw [hts1]; linarith [G.gate_le]) (by rw [hts1]; linarith [G.lt_next]) (hBK _ le_rfl)
    have hmaj' := hmaj.anti hB
    have hGj := G.cut_lt.le
    have hFG := (D.hrun.cutLaw y G.cut _ (projAC_callAt.mp G.update.1) hyG).1
    have hct : sp.ts (G.slot + 1 : Nat) + 2 * sp.Δ ≤ tr.time G.cut := by
      rw [hGt, hts1]; linarith
    have hgq : D.b₁ ≤ sp.ts (G.slot + 1 : Nat) + sp.Δ := by rw [hts1]; linarith [G.restored]
    have hres : ∀ k ≤ G.cut, tr.projAC.RestartAt y k →
        tr.time k ≤ sp.ts (G.slot + 1 : Nat) := by
      intro k hk hrk
      have := G.restarts k hrk ((D.hrun.time_mono hk).trans hGtt)
      rw [hts1]; linarith
    have hnr : ∀ k, G.cut ≤ k → k < j → ¬ tr.projAC.RestartAt y k := by
      intro k hk hkj hrk
      have h1 := G.restarts k hrk (hjt k hkj)
      have h2 := D.hrun.time_mono hk
      linarith
    have hr := (D.acRun.upTo ht0).localRun
    have hstp : ∀ m ≤ j, (tr.projAC.upTo t).state y m = tr.projAC.state y m :=
      fun m hm => Trace.upTo_state _ y fun k hk => hjt k (by omega)
    have hstj : tr.projAC.state y j = st.ac :=
      Generic.selected_ac_state_at D.hrun.toLocalRun ht0 hjt hy
    have hnr' : ∀ k, G.cut ≤ k → k < j → ¬ ACTrace.RestartAt (tr.projAC.upTo t) y k :=
      fun k h1 h2 hrk => hnr k h1 h2 (ACTrace.upTo_restartAt.mp hrk).2
    have hdeliv : ∀ x k e, HVoteAt tr H x k e → x ∈ H t → e.msg.slot = G.slot + 1 →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg B →
        e.msg ∈ st.ac.pool (G.slot + 1) ∧ ∃ Hd ∈ (Node.frame st).tree,
          Hd.root = e.msg.head ∧ st.ac.blockStamp Hd.root < ⊤ := by
      rintro x k e hv hxt hes ⟨Hd, hHdU, hHdr, hBHd⟩
      have hF : Anc (tr.HonestBlocksAt H) G.label.frame.F Hd := by
        rw [hFG]; exact ((hFc G.cut hGj).trans hFt).trans hBHd
      obtain ⟨hpool, hHdt, hrt⟩ := vote_held_before_early_at_with D hyG (hS y)
        G.update.1 hct hgq hres hv (D.hrun.antitone hGtt hxt) hes hHdU hHdr hF
      have hbst : (tr.projAC.state y G.cut).blockStamp Hd.root < ⊤ := by
        rw [hHdr]
        exact (AC.resolutionTime_elim hrt).2.2.2.trans
          (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))
      have hpool' : e.msg ∈ st.ac.pool (G.slot + 1) := by
        rw [← hstj, ← hstp j le_rfl]
        exact AC.pool_mono hr hy hGj hnr' _ (by rw [hstp G.cut hGj]; exact hpool)
      have hfg : Hd ∈ (tr.state y G.cut).fg.tree := by rw [hFG] at hHdt; exact hHdt.1
      have hheld := D.geometry.tree_mono y j t ht0 hth hjt hy G.cut hGj hfg
      refine ⟨hpool', Hd, ?_, hHdr, ?_⟩
      · exact ⟨hheld, D.geometry.lift_anc y j t ht0 hth hjt hy _ Hd (hFt.trans hBHd) hheld⟩
      · rw [← hstj, ← hstp j le_rfl]
        exact Compose.blockStamp_finite hr hy hGj hnr' (by rw [hstp G.cut hGj]; exact hbst)
    have hBtree : B ∈ (Node.frame st).tree := by
      have hpos : 0 < (ExtendingCastersAt tr H B (G.slot + 1) t).ncard :=
        lt_of_le_of_lt (Nat.zero_le _) (extendingMajorityAt_iff.mp hmaj')
      obtain ⟨x, hxE⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
      obtain ⟨hx, k, e, hv, hes, Hd, hHdU, hHdr, hBHd⟩ := extendingCastersAt_iff.mp hxE
      obtain ⟨_, Hd', hHd't, hHd'r, _⟩ := hdeliv x k e hv hx hes ⟨Hd, hHdU, hHdr, hBHd⟩
      have heq : Hd' = Hd := hU.1 (hΦU hHd't) hHdU (hHd'r.trans hHdr.symm)
      subst Hd'
      have hfa := D.geometry.lift_anc y j t ht0 hth hjt hy B Hd hBHd hHd't.1
      have htt : B ∈ st.fg.tree := by
        by_cases he : B = Hd
        · exact he ▸ hHd't.1
        · exact (Anc.mem hfa he).1
      exact ⟨htt, D.geometry.lift_anc y j t ht0 hth hjt hy _ B hFt htt⟩
    have hL3 := read_majority_of_extending_at_with D ht0 hth hy hjt G.view hmaj' hBtree hdeliv
    have hanchor : Compatible (Node.frame st).tree (AC.getAnchor sp st.ac (Node.frame st) t) B :=
      Compose.anchor_compatible_of_live_candidates hΦ fun X hX => by
        rcases hX with hX | hX
        · exact compatible_tree hΦ hU hΦU hX.1 hBtree (hlocks X hX)
        · rw [Set.mem_singleton_iff.mp hX]
          exact compatible_tree hΦ hU hΦU hΦ.rooted.1 hBtree hfc
    exact anc_acHead_of_current_certificate hΦ hΦU
      (Or.inr ⟨hBtree, hanchor, (hviab hBtree).imp_right fun h => ⟨h, hL3⟩⟩)

/-- Protection at a bounded strict read, conditional on the separate induction
and restored-vote conclusions that the outage proof discharges. -/
theorem outage_lock_protected_with
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    (hinv : ∀ i, OutageLockInvWith D i)
    (hall : ∀ y k e, HVoteAt tr H y k e → D.r < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : Anc (tr.HonestBlocksAt H) B D.P)
    {b c t : Time} (hc : Regimes.catchUp sp ≤ c) (hrec : D.b₁ + 9 * sp.Δ ≤ t)
    {y : Fin sp.n} {j : Nat} (hR : Generic.ReadyReadPoint tr H b c y j t)
    (hstrict : t < tr.time j) (hth : t ≤ horizon)
    (hBK : ∀ d ≤ t, CommitteeBoundsFrom tr H D.K 0 d) :
    Anc (tr.HonestBlocksAt H) B (Regimes.readAfter tr y j t) := by
  obtain ⟨G⟩ := outage_reader_gate_at_with D hc hrec hR hstrict
  exact outage_reader_bridge_at_with D hS hinv hall hB hR.1.1 hR.1.2.2.1 hth G hBK

end Consensus.Goldilocks.Compose.Growing

end
