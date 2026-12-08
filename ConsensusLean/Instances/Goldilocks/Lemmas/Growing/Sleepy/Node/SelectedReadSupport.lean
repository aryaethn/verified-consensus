module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadHead
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadCommittee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadVotes
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected read support from actual honest votes -/

namespace Consensus.Goldilocks.Generic

open AC (ACParams Payload)

variable {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {horizon : Time} {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- Honest vote heads are held in the service universe, without a stock FG run. -/
theorem selected_vote_head_in_prefix
    (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {t : Time} (ht0 : 0 ≤ t) (htb : t ≤ horizon)
    {x : Fin sp.n} (hx : x ∈ H t) {k : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : AC.VoteAt (tr.projAC.upTo t) x k e) :
    ∃ B ∈ (tr.upTo t).HonestBlocks (H t), B.root = e.msg.head := by
  obtain ⟨hkt, ell, hc, hem⟩ := AC.upTo_voteAt.mp hv
  have hr := hac.upTo ht0
  obtain ⟨⟨B, hB, hBr, _⟩, _⟩ := Compose.cast_head_fcRoot hr.localRun hr.vstart hx
    (show AC.CastAt (tr.projAC.upTo t) x k ell e from
      ⟨(Trace.upTo_callAt_of_le tr.projAC hkt).mpr hc, hem⟩)
  have hfr := S.frame x k ell (hrun.antitone hkt hx) (hkt.trans htb)
    (Compose.projAC_callAt.mp hc)
  rw [hfr] at hB
  exact ⟨B, ⟨x, hx, k, by
    rw [Trace.upTo_state tr x (fun q hq => (hrun.time_mono hq.le).trans hkt)]
    exact hB.1⟩, hBr⟩

/-- Actual delivered honest slot votes give the strict supporter majority.
The first-call contract only controls equal-time event order. -/
theorem selected_read_majority_of_target_votes
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (hcal : Compose.TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {i L : Nat} {t a : Time}
    (ht0 : 0 ≤ t) (htb : t ≤ horizon) (hy : y ∈ H t)
    (hle : ∀ q < i, tr.time q ≤ t) (hti : t ≤ tr.time i)
    (hw : tr.awake y t) (hj : tr.JoinedAt y t)
    (hL : (L : Int) =
      (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2)
    (hfirst : ∀ j, tr.TickAtWith labels y j t →
      (∃ ell, tr.projAC.CallAt y j ell ∧ ell.call = .tick ∧ tr.time j = t) ∧
      ∀ q < j, tr.time q = t → ¬ tr.IsCall y q)
    (hsync : SyncACWindowBefore (H t) ((tr.upTo t).HonestBlocks (H t)) a t (tr.projAC.upTo t))
    (hcatch : CatchACWindowBefore (tr.projAC.upTo t) (H t)
      ((tr.upTo t).HonestBlocks (H t)) a (2 * sp.Δ) t) (ha : a ≤ sp.ts L)
    {R : AC.Blk sp.n (List (FG.Att sp.n))} (hR : R ∈ (Node.frame (tr.state y i)).tree)
    (hvotes : ∀ z q e, Compose.Growing.HVoteAt tr H z q e → tr.time q ≤ t →
      e.msg.slot = L → AC.VoteExtends (tr.HonestBlocksAt H) e.msg R)
    {K : AC.CommitteeDict sp.n} (hKB : Compose.Growing.CommitteeFacts tr H K)
    (hLt : sp.ts L + sp.Δ ≤ t)
    (hfb : AC.FaultBoundK K L tr.projAC (H t) (sp.ts L + sp.Δ)) :
    (AC.voters (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).1.votes).ncard <
      2 * (AC.supporters (Node.frame (tr.state y i))
        (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).1
        (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2 R).ncard := by
  have hr := hac.upTo ht0
  have hs := selected_read_ac_state hrun ht0 hle hy
  have hPhi := G.frameOK y i t ht0 htb hle hy
  have hPhiU : (Node.frame (tr.state y i)).tree ⊆ tr.HonestBlocksAt H :=
    fun B hB => ⟨y, i, t, ht0, hle, hy, hB.1⟩
  obtain ⟨jc, ell, hc, _, htc, hcut, _⟩ :=
    selected_read_service_call hrun hcal ht0 hy hle hti hw hj hL hfirst
  have hTt := (selected_read_restarts ht0 hj hL).1
  have hres := (selected_read_restarts ht0 hj hL).2
  have hcp := (Trace.upTo_callAt_of_le tr.projAC (htc.trans_le hTt)).mpr hc
  have hres' : ∀ r, ACTrace.RestartAt (tr.projAC.upTo t) y r →
      (tr.projAC.upTo t).time r ≤ t → (tr.projAC.upTo t).time r ≤ sp.ts L :=
    fun r hr hrt => hres r (Compose.projAC_restartAt.mp (ACTrace.upTo_restartAt.mp hr).2) hrt
  have hdel : ∀ x ∈ H t, ∀ k e, AC.VoteAt (tr.projAC.upTo t) x k e →
      e.msg.slot = L → e.msg ∈ ((tr.projAC.upTo t).state y i).pool L :=
    fun x hx k e hv hes => selected_vote_delivered_at_read hr hy hx hle hti hTt
      hcp htc hres' hsync ha hv hes
  have hcount : (K.committee L ∩ (H t)ᶜ).ncard <
      (AC.voters {v | v ∈ ((tr.projAC.upTo t).state y i).pool L} ∩ H t).ncard := by
    apply hfb.trans_le
    apply Set.ncard_le_ncard (ht := Set.toFinite _)
    rintro x ⟨hxK, hx, hxw, hxj⟩
    have hd : (0 : Time) ≤ sp.ts L + sp.Δ := by
      have hΔ := sp.toParams.hΔ
      simp only [ACParams.ts]; positivity
    obtain ⟨k, e, _, hv, hes, hkt⟩ := selected_vote_of_awake_joined hrun hcal hac
      (hrun.antitone hLt hx)
      (fun q hq => (hKB.hGate _ hd x (hrun.antitone hLt hx) q hq L).mpr hxK) hxw hxj
    have hvp := AC.upTo_voteAt.mpr ⟨hkt.trans hLt, hv⟩
    obtain ⟨ellv, hcv, hemv⟩ := hvp
    have hvp : AC.VoteAt (tr.projAC.upTo t) x k e := ⟨ellv, hcv, hemv⟩
    have hval := (AC.castAt_specU hr.localRun.toU hx ⟨hcv, hemv⟩).1
    exact ⟨⟨e.msg, hdel x hx k e hvp hes, hval⟩, hx⟩
  have hmaj := selected_majority_of_delivered_votes hr hy hPhi hPhiU (hs.symm ▸ hL)
    hR (fun v hv => hKB.hP.1 t y hy i hle L v (by
      rwa [Trace.upTo_state tr.projAC y hle] at hv)) hcount ?_
  · rwa [hs] at hmaj
  intro x hx k e hv hes
  obtain ⟨hkt, hv'⟩ := AC.upTo_voteAt.mp hv
  have hext := hvotes x k e
    (Compose.Growing.hVoteAt_iff.mpr ⟨hrun.antitone hkt hx, hv'⟩) hkt hes
  obtain ⟨B, hB, hBr⟩ := selected_vote_head_in_prefix S hrun hac ht0 htb hx hv
  obtain ⟨B', hB'U, hB'r, hRB⟩ := hext
  have hBU := tr.honestBlocks_upTo_subset (H := H) hrun.time_mono ht0 hB
  have heq : B' = B := hr.localRun.coherent.1 hB'U hBU (hB'r.trans hBr.symm)
  subst B'
  have hF : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F B :=
    ((hPhi.rooted.2 R hR).mono hPhiU).trans hRB
  obtain ⟨hBf, hstamp⟩ := selected_head_in_frame_at_read G S hrun hac ht0 htb hy hx hle
    hc htc hTt hcut hres hsync hcatch ha hv hes hB hBr hF
  exact ⟨⟨B, hBU, hBr, hRB⟩, hdel x hx k e hv hes, B, hBf, hBr, hs.symm ▸ hstamp⟩

end Consensus.Goldilocks.Generic

end
