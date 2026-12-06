module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedCount
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Regimes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.OutageDelivery
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected outage majorities and receiver service

Retention preserves the original honest-block universe. Committee membership,
actual selected tick calls and receiver service suffice without stock FG replay.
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

/-- Actual selected ticks turn an all-votes extension theorem into a charged majority. -/
theorem extendingMajority_of_all_at_with
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {q : Nat} {d : Time}
    (hall : ∀ x k e, HVoteAt tr H x k e → e.msg.slot = q →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg B)
    (hd : sp.ts q + sp.Δ ≤ d)
    (hfb : AC.FaultBoundK D.K q tr.projAC (H d) (sp.ts q + sp.Δ)) :
    ExtendingMajorityAt tr H D.K B q d := by
  rw [extendingMajorityAt_iff]
  have hO : D.K.committee q ∩ OpponentsAt tr H B q d ⊆ D.K.committee q ∩ (H d)ᶜ := by
    rintro x ⟨hxK, hx⟩
    rcases opponentsAt_iff.mp hx with hx | ⟨_, k, e, hv, hs, hne⟩
    · exact ⟨hxK, hx⟩
    · exact absurd (hall x k e hv hs) hne
  have hE : D.K.committee q ∩ {y | y ∈ H d ∧ tr.projAC.awake y (sp.ts q + sp.Δ) ∧
      AC.JoinedAt tr.projAC y (sp.ts q + sp.Δ)} ⊆ ExtendingCastersAt tr H B q d := by
    rintro x ⟨hxK, hx, hw, hj⟩
    obtain ⟨k, e, hv, hs, _⟩ := vote_of_awake_joined_at_with D
      (D.hrun.antitone hd hx) hxK hw hj
    exact extendingCastersAt_iff.mpr ⟨hx, k, e, hv, hs, hall x k e hv hs⟩
  exact (Set.ncard_le_ncard hO (Set.toFinite _)).trans_lt
    (lt_of_lt_of_le hfb (Set.ncard_le_ncard hE (Set.toFinite _)))

/-- The restored-vote conclusion is an intermediate input, not a new premise field. -/
theorem extending_majority_after_r_at_with
    (hall : ∀ y k e, HVoteAt tr H y k e → D.r < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P)
    {q : Nat} (hrq : D.r < q) {d : Time} (hd₁ : sp.ts q + sp.Δ ≤ d)
    (hd₂ : d ≤ sp.ts q + 6 * sp.Δ) (hBK : CommitteeBoundsFrom tr H D.K 0 d) :
    ExtendingMajorityAt tr H D.K D.P q d :=
  extendingMajority_of_all_at_with D
    (fun x k e hv hs => hall x k e hv (hs ▸ hrq)) hd₁
    (hBK.slotK q d (Nat.zero_le _) hd₁ le_rfl hd₂)

/-- Receiver service restricts to honest validators at the horizon, retaining `U`. -/
theorem receiverService_upTo_with {g d : Time} {y : Fin sp.n}
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) g y tr.projAC)
    (hy : y ∈ H d) :
    ReceiverServiceAfter (H d) (tr.HonestBlocksAt H) g y (tr.projAC.upTo d) := by
  have hm : Monotone tr.projAC.time := D.hrun.time_mono
  refine ⟨fun x hx i m hm' j ℓ hc hdl => ?_, fun x hx i B hB j ℓ hc hdl hF => ?_⟩
  · obtain ⟨hid, hm'⟩ := (ACTrace.upTo_sendOrAdmit hm).mp hm'
    obtain ⟨hjd, hc⟩ := (Trace.upTo_callAt _).mp hc
    rw [ACTrace.upTo_deadline hm hjd] at hdl
    obtain ⟨k, hkj, hik, hp, hkdl⟩ := hS.message x i m (D.hrun.antitone hid hx) hm' j ℓ
      (D.hrun.antitone hjd hy) hc hdl
    have hkd := (hm hkj).trans hjd
    exact ⟨k, hkj, hik, ACTrace.upTo_processAt.mpr ⟨hkd, hp⟩,
      by rw [ACTrace.upTo_deadline hm hkd]; exact hkdl⟩
  · obtain ⟨hid, hB⟩ := ACTrace.upTo_acceptAt.mp hB
    obtain ⟨hjd, hc⟩ := (Trace.upTo_callAt _).mp hc
    rw [ACTrace.upTo_deadline hm hjd] at hdl
    obtain ⟨k, hkj, hk, hkdl⟩ := hS.relay x i B (D.hrun.antitone hid hx) hB j ℓ
      (D.hrun.antitone hjd hy) hc hdl hF
    have hkd := (hm hkj).trans hjd
    exact ⟨k, hkj, ACTrace.upTo_acceptAt.mpr ⟨hkd, hk⟩,
      by rw [ACTrace.upTo_deadline hm hkd]; exact hkdl⟩

private theorem frameIn_at_with {y : Fin sp.n} {c : Nat} (hy : y ∈ H (tr.time c))
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))} (hc : tr.projAC.CallAt y c ℓ) :
    FrameOK ℓ.frame ∧ ℓ.frame.tree ⊆ tr.HonestBlocksAt H :=
  AC.frameIn_of_callAt (D.acRun.upTo (D.hrun.time_nonneg c)).localRun hy
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩)

omit D in
private theorem deadline_le_two {y : Fin sp.n} {c : Nat} {t g : Time}
    (h : ∀ k ≤ c, tr.projAC.RestartAt y k → tr.time k ≤ t) (hg : g ≤ t + sp.Δ)
    {τ : Time} (hτ : τ ≤ t + sp.Δ) :
    tr.projAC.deadline y c (max τ g) ≤ t + 2 * sp.Δ := by
  have h₁ := ac_deadline_le_of_restarts h (max τ g)
  have hΔ := sp.toParams.hΔ
  linarith [max_le (max_le hτ hg) (show t ≤ t + sp.Δ by linarith)]

/-- Relay delivery and retained AC stamps resolve a block before the early deadline. -/
private theorem accepted_held_before_early_at_with
    {g : Time} {y : Fin sp.n} {q c : Nat} (hy : y ∈ H (tr.time c))
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) g y tr.projAC)
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))} (hc : tr.projAC.CallAt y c ℓ)
    (hct : sp.ts q + 2 * sp.Δ ≤ tr.time c) (hg : g ≤ sp.ts q + sp.Δ)
    (hres : ∀ k ≤ c, tr.projAC.RestartAt y k → tr.time k ≤ sp.ts q)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hBU : B ∈ tr.HonestBlocksAt H)
    (hacc : B.root = sp.genesisRoot ∨
      ∃ x k, x ∈ H (tr.time k) ∧ tr.projAC.AcceptAt x k B ∧ tr.time k ≤ sp.ts q + sp.Δ)
    (hF : Anc (tr.HonestBlocksAt H) ℓ.frame.F B) :
    B ∈ ℓ.frame.tree ∧
      (tr.projAC.state y c).blockStamp B.root < AC.ETime.of (sp.ts q + 2 * sp.Δ) := by
  have hr := D.acRun.upTo (D.hrun.time_nonneg c)
  have hΔ := sp.toParams.hΔ
  obtain ⟨hΦ, _⟩ := frameIn_at_with D hy hc
  have hc' : (tr.projAC.upTo (tr.time c)).CallAt y c ℓ :=
    (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  have hdl : ∀ k ≤ c, ∀ τ, τ ≤ sp.ts q + sp.Δ →
      tr.projAC.deadline y k (max τ g) ≤ sp.ts q + 2 * sp.Δ :=
    fun k hk _ hτ => deadline_le_two (fun k' hk' hr' => hres k' (hk'.trans hk) hr') hg hτ
  have hab : AC.AcceptedBefore (tr.projAC.upTo (tr.time c)) y B
      (sp.ts q + 2 * sp.Δ) ∧ B ∈ ℓ.frame.tree := by
    rcases hacc with hgen | ⟨x, k, hx, hax, hkt⟩
    · refine ⟨Or.inl hgen, ?_⟩
      obtain ⟨G, hGU, hGr, hGp⟩ := AC.genesis_mem_of_callU sp hr.localRun.toU hy c ℓ hc'
      obtain rfl : B = G := D.coherent.1 hBU hGU (hgen.trans hGr.symm)
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).mp hF with h | ⟨Q, _, hQ⟩
      · exact h ▸ hΦ.rooted.1
      · exact absurd (hQ.2.2.symm.trans hGp) (Option.some_ne_none _)
    · obtain ⟨ky, hky, hay, hkyt⟩ := hS.relay x k B hx hax c ℓ hy hc
        ((hdl c le_rfl (tr.time k) hkt).trans hct) hF
      have hak := ACTrace.upTo_acceptAt.mpr ⟨D.hrun.time_mono hky, hay⟩
      exact ⟨Or.inr ⟨ky, hak, hkyt.trans_le (hdl ky hky (tr.time k) hkt)⟩,
        AC.mem_tree_of_acceptAtU sp hr.localRun.toU hy hak hky hc' hF⟩
  obtain ⟨hab, hBt⟩ := hab
  refine ⟨hBt, ?_⟩
  have h := AC.blockStamp_lt_of_acceptedBeforeU sp hr.localRun.toU hr.vstart hy hc' hBt hab
    (fun k hk hrk => by
      have := hres k hk (ACTrace.upTo_restartAt.mp hrk).2
      change tr.time k < _
      linarith) (Or.inl hct)
  rwa [Trace.upTo_state tr.projAC y (fun k hk => D.hrun.time_mono hk.le)] at h

/-- An honest vote still owed at the receiver call is pooled before the early deadline. -/
private theorem vote_pooled_before_early_at_with
    {g : Time} {y : Fin sp.n} {q c : Nat} (hy : y ∈ H (tr.time c))
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) g y tr.projAC)
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))} (hc : tr.projAC.CallAt y c ℓ)
    (hct : sp.ts q + 2 * sp.Δ ≤ tr.time c) (hg : g ≤ sp.ts q + sp.Δ)
    (hres : ∀ k ≤ c, tr.projAC.RestartAt y k → tr.time k ≤ sp.ts q)
    {x : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x j e)
    (hx : x ∈ H (tr.time c)) (hes : e.msg.slot = q) :
    e.msg ∈ (tr.projAC.state y c).pool q ∧
      (tr.projAC.state y c).voteStamp e.msg < AC.ETime.of (sp.ts q + 2 * sp.Δ) := by
  obtain ⟨hxj, ℓv, hcv, hev⟩ := hVoteAt_iff.mp hv
  have hrj := (D.acRun.upTo (D.hrun.time_nonneg j)).localRun
  have hvj := AC.upTo_voteAt.mpr ⟨le_rfl, ℓv, hcv, hev⟩
  have hjt : tr.time j ≤ sp.ts q + sp.Δ := by
    have h := AC.vote_time_leU hrj.toU hxj hvj
    have hs := (AC.vote_signer_slot hrj hxj hvj).2
    rw [← hs, hes] at h
    exact h
  have hjc : tr.time j ≤ tr.time c := by linarith [sp.toParams.hΔ]
  have h := vote_pooled_before_early (D.acRun.upTo (D.hrun.time_nonneg c)) hy
    (receiverService_upTo_with D hS hy)
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩) hct hg
    (fun k hk hrk => hres k hk (ACTrace.upTo_restartAt.mp hrk).2) hx
    (AC.upTo_voteAt.mpr ⟨hjc, ℓv, hcv, hev⟩) hes
  rwa [Trace.upTo_state tr.projAC y (fun k hk => D.hrun.time_mono hk.le)] at h

/-- A delivered honest vote resolves once its accepted head lies above the receiver floor. -/
theorem vote_resolved_before_early_at_with
    {g : Time} {y : Fin sp.n} {q c : Nat} (hy : y ∈ H (tr.time c))
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) g y tr.projAC)
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))} (hc : tr.projAC.CallAt y c ℓ)
    (hct : sp.ts q + 2 * sp.Δ ≤ tr.time c) (hg : g ≤ sp.ts q + sp.Δ)
    (hres : ∀ k ≤ c, tr.projAC.RestartAt y k → tr.time k ≤ sp.ts q)
    {x : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x j e)
    (hx : x ∈ H (tr.time c)) (hes : e.msg.slot = q) {Hd : AC.Blk sp.n (List (FG.Att sp.n))}
    (hHdU : Hd ∈ tr.HonestBlocksAt H) (hHdr : Hd.root = e.msg.head) (hHds : Hd.slot ≤ q)
    (hHdacc : Hd.root = sp.genesisRoot ∨
      ∃ k, x ∈ H (tr.time k) ∧ tr.projAC.AcceptAt x k Hd ∧ tr.time k ≤ sp.ts q + sp.Δ)
    (hF : Anc (tr.HonestBlocksAt H) ℓ.frame.F Hd) :
    e.msg ∈ (tr.projAC.state y c).pool q ∧ Hd ∈ ℓ.frame.tree ∧
      AC.resolutionTime (tr.projAC.state y c) ℓ.frame e.msg <
        AC.ETime.of (sp.ts q + 2 * sp.Δ) := by
  obtain ⟨hpool, hvst⟩ := vote_pooled_before_early_at_with D hy hS hc hct hg hres hv hx hes
  obtain ⟨hHdt, hbst⟩ := accepted_held_before_early_at_with D hy hS hc hct hg hres hHdU
    (hHdacc.imp_right fun ⟨k, h⟩ => ⟨x, k, h⟩) hF
  have hΦ := (frameIn_at_with D hy hc).1
  refine ⟨hpool, hHdt, (AC.resolutionTime_lt_iff hΦ).mpr ?_⟩
  exact ⟨⟨Hd, hHdt, hHdr, by rwa [hes]⟩, hvst, hHdr ▸ hbst⟩

/-- Every actual honest vote's head has native acceptance provenance and early resolution. -/
theorem vote_held_before_early_at_with
    {g : Time} {y : Fin sp.n} {q c : Nat} (hy : y ∈ H (tr.time c))
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) g y tr.projAC)
    {ℓ : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))} (hc : tr.projAC.CallAt y c ℓ)
    (hct : sp.ts q + 2 * sp.Δ ≤ tr.time c) (hg : g ≤ sp.ts q + sp.Δ)
    (hres : ∀ k ≤ c, tr.projAC.RestartAt y k → tr.time k ≤ sp.ts q)
    {x : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x j e)
    (hx : x ∈ H (tr.time c)) (hes : e.msg.slot = q) {Hd : AC.Blk sp.n (List (FG.Att sp.n))}
    (hHdU : Hd ∈ tr.HonestBlocksAt H) (hHdr : Hd.root = e.msg.head)
    (hF : Anc (tr.HonestBlocksAt H) ℓ.frame.F Hd) :
    e.msg ∈ (tr.projAC.state y c).pool q ∧ Hd ∈ ℓ.frame.tree ∧
      AC.resolutionTime (tr.projAC.state y c) ℓ.frame e.msg <
        AC.ETime.of (sp.ts q + 2 * sp.Δ) := by
  obtain ⟨hxj, ℓv, hcv, hev⟩ := hVoteAt_iff.mp hv
  have hr := (D.acRun.upTo (D.hrun.time_nonneg j)).localRun
  have hcv' : (tr.projAC.upTo (tr.time j)).CallAt x j ℓv :=
    (Trace.upTo_callAt _).mpr ⟨le_rfl, hcv⟩
  have hvj := AC.upTo_voteAt.mpr ⟨le_rfl, ℓv, hcv, hev⟩
  obtain ⟨Hd₀, hHd₀, hHd₀r, hHd₀s⟩ := AC.honest_head_frameU hr.toU hxj ⟨hcv', hev⟩
  obtain rfl : Hd₀ = Hd := D.coherent.1 ((AC.frameIn_of_callAt hr hxj hcv').2 hHd₀)
    hHdU (hHd₀r.trans hHdr.symm)
  have htj : tr.time j ≤ sp.ts q + sp.Δ := by
    have h := AC.vote_time_leU hr.toU hxj hvj
    have hs := (AC.vote_signer_slot hr hxj hvj).2
    rw [← hs, hes] at h
    exact h
  have hacc : Hd₀.root = sp.genesisRoot ∨
      ∃ k, x ∈ H (tr.time k) ∧ tr.projAC.AcceptAt x k Hd₀ ∧ tr.time k ≤ sp.ts q + sp.Δ := by
    rcases AC.frame_acceptedU hr.toU hxj j hcv' Hd₀ hHd₀ with hgen | ⟨k, _, hak⟩
    · exact Or.inl hgen
    · obtain ⟨hkt, hak⟩ := ACTrace.upTo_acceptAt.mp hak
      exact Or.inr ⟨k, D.hrun.antitone hkt hxj, hak, hkt.trans htj⟩
  exact vote_resolved_before_early_at_with D hy hS hc hct hg hres hv hx hes hHdU hHdr
    (by rwa [hes] at hHd₀s) hacc hF

end Consensus.Goldilocks.Compose.Growing

end
