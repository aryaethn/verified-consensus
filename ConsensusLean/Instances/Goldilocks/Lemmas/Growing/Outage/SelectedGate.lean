module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedRegimes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Confirmation
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HonestPool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.ServedBase
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected outage gate results

Receiver service delivers the extending majority before the update's early
cutoff. The native AC confirmation rule then returns an extending result.
-/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

/-- A restored update with an extending majority returns only extending results. -/
theorem gate_result_extends_at_with
    {g : Time} {y : Fin sp.n} {c s : Nat} (hy : y ∈ H (tr.time c))
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) g y tr.projAC)
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hu : AC.UpdateAt tr.projAC y c s ℓ)
    (hg : g ≤ sp.ts s + sp.Δ) {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hmaj : ExtendingMajorityAt tr H D.K B s (tr.time c))
    (hFB : Anc (tr.HonestBlocksAt H) ℓ.frame.F B) :
    (∃ C CV, AC.ResultAt tr.projAC y c s C CV) ∧
      ∀ C CV, AC.ResultAt tr.projAC y c s C CV → Anc (tr.HonestBlocksAt H) B C := by
  have hm := D.hrun.time_mono
  have hr := D.acRun.upTo (D.hrun.time_nonneg c)
  have hu' := (AC.upTo_updateAt hm).mpr ⟨le_rfl, hu⟩
  have hs : (tr.projAC.upTo (tr.time c)).state y c = tr.projAC.state y c :=
    Trace.upTo_state _ y (fun k hk => hm hk.le)
  have hres : ∀ k ≤ c, tr.projAC.RestartAt y k → tr.time k ≤ sp.ts s :=
    fun k hk hrk => Compose.update_restarts hr.localRun hy hu' k hk
      (ACTrace.upTo_restartAt.mpr ⟨hm hk, hrk⟩)
  have hct : sp.ts s + 2 * sp.Δ ≤ tr.time c := by
    have ht : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
    linarith [sp.toParams.hΔ]
  obtain ⟨hΦ, hΦU⟩ := AC.frameIn_of_callAt hr.localRun hy hu'.1
  set A := tr.projAC.state y c
  have hdel : ∀ x k e, HVoteAt tr H x k e → x ∈ H (tr.time c) → e.msg.slot = s →
      ∀ Hd ∈ tr.HonestBlocksAt H, Hd.root = e.msg.head → Anc (tr.HonestBlocksAt H) B Hd →
      e.msg ∈ A.pool s ∧ Hd ∈ ℓ.frame.tree ∧
        AC.resolutionTime A ℓ.frame e.msg < AC.ETime.of (sp.ts s + 2 * sp.Δ) :=
    fun x k e hv hx hes Hd hHd hHdr hBHd =>
      vote_held_before_early_at_with D hy hS hu.1 hct hg hres hv hx hes hHd hHdr
        (hFB.trans hBHd)
  have hBt : B ∈ ℓ.frame.tree := by
    have hpos : 0 < (ExtendingCastersAt tr H B s (tr.time c)).ncard :=
      lt_of_le_of_lt (Nat.zero_le _) (extendingMajorityAt_iff.mp hmaj)
    obtain ⟨x, hxE⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
    obtain ⟨hx, k, e, hv, hes, Hd, hHd, hHdr, hBHd⟩ := extendingCastersAt_iff.mp hxE
    exact AC.frame_mem_of_between sp D.coherent hΦ hΦU
      (hdel x k e hv hx hes Hd hHd hHdr hBHd).2.1 hBHd hFB
  set V : AC.View sp.n := ⟨{v | v ∈ A.pool s}, {v | v ∈ A.pool s ∧
    AC.resolutionTime A ℓ.frame v < AC.ETime.of (sp.ts s + 2 * sp.Δ)}⟩
  have hsupp : ExtendingCastersAt tr H B s (tr.time c) ⊆ AC.supporters ℓ.frame V s B := by
    intro x hxE
    obtain ⟨hx, k, e, hv, hes, Hd, hHd, hHdr, hBHd⟩ := extendingCastersAt_iff.mp hxE
    obtain ⟨hvp, hHdt, hrs⟩ := hdel x k e hv hx hes Hd hHd hHdr hBHd
    obtain ⟨hxk, ℓv, hcv, hev⟩ := hVoteAt_iff.mp hv
    have hval := (AC.castAt_specU (D.acRun.upTo (D.hrun.time_nonneg k)).localRun.toU hxk
      ⟨(Trace.upTo_callAt _).mpr ⟨le_rfl, hcv⟩, hev⟩).1
    have hne := AC.honest_pool_not_equivocator hr.localRun.toU hr.vstart hr.honest hy c s hx
    rw [hs] at hne
    exact ⟨hne, e.msg, ⟨hvp, hrs⟩, hval, by exact_mod_cast hes, Hd, hHdt, hHdr,
      ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU hBt hBHd hHdt⟩
  have hvot : AC.voters {v | v ∈ A.pool s} ⊆ ExtendingCastersAt tr H B s (tr.time c) ∪
      (D.K.committee s ∩ OpponentsAt tr H B s (tr.time c)) := by
    rintro w ⟨v, hv, rfl⟩
    have hvK := D.facts.hP.1 (tr.time c) y hy c (fun k hk => hm hk.le) s v hv
    by_cases hw : v.val ∈ H (tr.time c)
    · obtain ⟨j, hj, e, he, rfl⟩ := D.acRun.honest.pool_vote y c s hy v hv hw
      have hslot := AC.state_pool_slotU sp hr.localRun.toU hr.vstart hy c s e.msg (hs.symm ▸ hv)
      have hve := hVoteAt_iff.mpr ⟨D.hrun.antitone (hm hj.le) hw, he⟩
      by_cases hext : AC.VoteExtends (tr.HonestBlocksAt H) e.msg B
      · exact Or.inl (extendingCastersAt_iff.mpr ⟨hw, j, e, hve, hslot, hext⟩)
      · exact Or.inr ⟨hvK, opponentsAt_iff.mpr (Or.inr ⟨hw, j, e, hve, hslot, hext⟩)⟩
    · exact Or.inr ⟨hvK, opponentsAt_iff.mpr (Or.inl hw)⟩
  have hmaj' : (AC.voters {v | v ∈ A.pool s}).ncard <
      2 * AC.confirmationScore sp A ℓ.frame s B :=
    majority_of_voter_cover hvot hsupp (extendingMajorityAt_iff.mp hmaj)
  obtain ⟨C, hC, hBC, _⟩ := getConfirmation_extends_of_majority hΦ hBt (hΦ.rooted.2 B hBt) hmaj'
  refine ⟨⟨C, _, ℓ, hu, hC, rfl⟩, ?_⟩
  rintro X CV ⟨ℓ', hu'', hX, _⟩
  obtain rfl : ℓ' = ℓ := Option.some.inj (hu''.1.2.symm.trans hu.1.2)
  obtain rfl : X = C := Option.some.inj (hX.symm.trans hC)
  exact hBC.mono hΦU

/-- Delivered extending votes form a strict majority in the selected reader's latest view. -/
theorem read_majority_of_extending_at_with
    {w : Fin sp.n} {i : Nat} {d : Time} (hd : 0 ≤ d) (hdh : d ≤ horizon) (hw : w ∈ H d)
    (hi : ∀ k < i, tr.time k ≤ d) {t : Time} {B : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hs : (AC.latestView sp (tr.state w i).ac (Node.frame (tr.state w i)) t).2 = s)
    (hmaj : ExtendingMajorityAt tr H D.K B s d) (hBt : B ∈ (Node.frame (tr.state w i)).tree)
    (hdeliv : ∀ x k e, HVoteAt tr H x k e → x ∈ H d → e.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B →
      e.msg ∈ (tr.state w i).ac.pool s ∧
      ∃ Hd ∈ (Node.frame (tr.state w i)).tree, Hd.root = e.msg.head ∧
        (tr.state w i).ac.blockStamp Hd.root < ⊤) :
    (AC.voters (AC.latestView sp (tr.state w i).ac (Node.frame (tr.state w i)) t).1.votes).ncard <
      2 * (AC.supporters (Node.frame (tr.state w i))
        (AC.latestView sp (tr.state w i).ac (Node.frame (tr.state w i)) t).1
        (AC.latestView sp (tr.state w i).ac (Node.frame (tr.state w i)) t).2 B).ncard := by
  have hr := D.acRun.upTo hd
  have hst : (tr.projAC.upTo d).state w i = (tr.state w i).ac := by
    have h := projAC_stateWith (D.hrun.upTo hd).toLocalRun hw i
    rwa [RunTrace.upTo_projAC, Trace.upTo_state tr w hi] at h
  have hΦ := D.geometry.frameOK w i d hd hdh hi hw
  have hΦU : (Node.frame (tr.state w i)).tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨w, i, d, hd, hi, hw, hX.1⟩
  set A := (tr.state w i).ac
  set Φ := Node.frame (tr.state w i)
  set LV := AC.latestView sp A Φ t
  have hL : (s : Int) = LV.2 := hs.symm
  have hpool : ∀ u ∈ LV.1.votes, u ∈ ((tr.projAC.upTo d).state w i).pool s := by
    intro u hu
    rw [hst]
    exact ((latestView_mem hL u).1.1 hu).1
  have hne : ∀ x ∈ H d, x ∉ AC.equivocators {v | v ∈ A.pool s} := by
    intro x hx
    have h := AC.honest_pool_not_equivocator hr.localRun.toU hr.vstart hr.honest hw i s hx
    rwa [hst] at h
  have hsupp : ExtendingCastersAt tr H B s d ⊆ AC.supporters Φ LV.1 LV.2 B := by
    intro x hxE
    obtain ⟨hx, k, e, hv, hes, Hd, hHdU, hHdr, hBHd⟩ := extendingCastersAt_iff.mp hxE
    obtain ⟨hvp, Hd', hHd't, hHd'r, hbst⟩ := hdeliv x k e hv hx hes ⟨Hd, hHdU, hHdr, hBHd⟩
    have heq : Hd' = Hd := D.coherent.1 (hΦU hHd't) hHdU (hHd'r.trans hHdr.symm)
    subst Hd'
    obtain ⟨hxk, ℓv, hcv, hev⟩ := hVoteAt_iff.mp hv
    have hrv := D.acRun.upTo (D.hrun.time_nonneg k)
    have hv' := AC.upTo_voteAt.mpr ⟨le_rfl, ℓv, hcv, hev⟩
    obtain ⟨Hd₂, hHd₂, hHd₂r, hHd₂s⟩ := AC.honest_headU hrv.toU hxk hv'
    have heq : Hd₂ = Hd := D.coherent.1 hHd₂ hHdU (hHd₂r.trans hHdr.symm)
    subst Hd₂
    have hvp' : e.msg ∈ ((tr.projAC.upTo d).state w i).pool s := hst.symm ▸ hvp
    have hslot := AC.state_pool_slotU sp hr.localRun.toU hr.vstart hw i s e.msg hvp'
    have hvst : A.voteStamp e.msg < ⊤ := by
      have h := hvp'
      rw [← hslot] at h
      rcases AC.pool_origin hr.localRun hr.vstart hw i e.msg h with
        ⟨k', _, _, hstamp, _⟩ | ⟨k', _, _, _, _, hstamp, _⟩ <;>
        rw [hst] at hstamp <;> rw [hstamp] <;>
        exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
    have hvotes := (latestView_mem hL e.msg).1.mpr ⟨hvp, hvst⟩
    have hres : AC.resolutionTime A Φ e.msg < ⊤ :=
      (AC.resolutionTime_lt_iff hΦ).mpr ⟨⟨Hd, hHd't, hHdr, hHd₂s⟩, hvst, hHdr ▸ hbst⟩
    have hval := (AC.castAt_specU hrv.localRun.toU hxk
      ⟨(Trace.upTo_callAt _).mpr ⟨le_rfl, hcv⟩, hev⟩).1
    refine ⟨?_, e.msg, (latestView_mem hL e.msg).2.mpr ⟨⟨hvp, hvst⟩, hres⟩,
      hval, by rw [← hL, hes], Hd, hHd't, hHdr,
      ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU hBt hBHd hHd't⟩
    rintro ⟨a, ha, b, hb, hab, hav, hbv⟩
    exact hne x hx ⟨a, by rw [← hst]; exact hpool a ha,
      b, by rw [← hst]; exact hpool b hb, hab, hav, hbv⟩
  have hvot : AC.voters LV.1.votes ⊆
      ExtendingCastersAt tr H B s d ∪ (D.K.committee s ∩ OpponentsAt tr H B s d) := by
    rintro u ⟨v, hv, rfl⟩
    have hvp : v ∈ A.pool s := by rw [← hst]; exact hpool v hv
    have hvK : v.val ∈ D.K.committee s := D.facts.hP.1 d w hw i hi s v
      (by rw [Trace.upTo_state tr.projAC w hi] at hst; rw [hst]; exact hvp)
    by_cases hu : v.val ∈ H d
    · obtain ⟨j, hj, e, he, rfl⟩ := hr.honest.pool_vote w hw i s v (hpool v hv) hu
      obtain ⟨hjd, he⟩ := AC.upTo_voteAt.mp he
      have hve := hVoteAt_iff.mpr ⟨D.hrun.antitone hjd hu, he⟩
      have hes := AC.state_pool_slotU sp hr.localRun.toU hr.vstart hw i s e.msg (hpool e.msg hv)
      by_cases hext : AC.VoteExtends (tr.HonestBlocksAt H) e.msg B
      · exact Or.inl (extendingCastersAt_iff.mpr ⟨hu, j, e, hve, hes, hext⟩)
      · exact Or.inr ⟨hvK, opponentsAt_iff.mpr (Or.inr ⟨hu, j, e, hve, hes, hext⟩)⟩
    · exact Or.inr ⟨hvK, opponentsAt_iff.mpr (Or.inl hu)⟩
  exact majority_of_voter_cover hvot hsupp (extendingMajorityAt_iff.mp hmaj)

end Consensus.Goldilocks.Compose.Growing

end
