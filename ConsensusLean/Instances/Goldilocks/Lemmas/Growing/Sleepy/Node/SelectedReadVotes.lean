module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HonestPool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolAt
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected read vote delivery

Strict message deadlines put processing before the observation even when the
service tick itself is later in the same-time cut sequence.
-/

namespace Consensus.Goldilocks.Generic

open AC (ACParams Payload Vote)

variable {sp : ACParams} {FGP : Type} {T : AC.GTrace sp FGP}
  {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n FGP)} {proposer : Nat → Fin sp.n}

private theorem latest_mem {A : AC.ACState sp.n} {Phi : AC.Frm sp.n FGP}
    {t : Time} {L : Nat} (hL : (L : Int) = (AC.latestView sp A Phi t).2) (v : Vote sp.n) :
    (v ∈ (AC.latestView sp A Phi t).1.votes ↔ v ∈ A.pool L ∧ A.voteStamp v < ⊤) ∧
      (v ∈ (AC.latestView sp A Phi t).1.support ↔
        (v ∈ A.pool L ∧ A.voteStamp v < ⊤) ∧ AC.resolutionTime A Phi v < ⊤) := by
  simp only [AC.latestView] at hL ⊢
  rw [← hL]
  simp only [AC.voteView, AC.voteViewList, AC.View.ofLists, AC.ACState.poolAt_natCast,
    Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, and_assoc, true_and]

/-- Window service delivers a latest-slot honest vote before the read, without
requiring the service call's cut to precede the read cut. -/
theorem selected_vote_delivered_at_read
    {ini} (hrun : AC.ACRun proposer T H U ini)
    {y x : Fin sp.n} (hy : y ∈ H) (hx : x ∈ H)
    {i jc L k : Nat} {t a : Time} {ell : ACLabel (AC.goldilocksAC sp FGP)}
    (hbefore : ∀ q < i, T.time q ≤ t)
    (hti : t ≤ T.time i) (hTt : sp.ts L + 2 * sp.Δ ≤ t)
    (hc : T.CallAt y jc ell) (htc : T.time jc = sp.ts L + 2 * sp.Δ)
    (hres : ∀ r, T.RestartAt y r → T.time r ≤ t → T.time r ≤ sp.ts L)
    {W : Set (AC.Blk sp.n FGP)} (hsync : SyncACWindowBefore H W a t T) (ha : a ≤ sp.ts L)
    {e : AC.Em sp FGP} (hv : AC.VoteAt T x k e) (hes : e.msg.slot = L) :
    e.msg ∈ (T.state y i).pool L := by
  have hr := hrun.localRun
  have hΔ := sp.toParams.hΔ
  obtain ⟨ellk, hck, hem⟩ := hv
  have hval := (AC.castAt_specU hr.toU hx ⟨hck, hem⟩).1
  have hslot := (AC.castAt_specU hr.toU hx ⟨hck, hem⟩).2.1
  have hk : T.time k ≤ sp.ts L + sp.Δ := by
    have h := AC.vote_time_leU hr.toU hx ⟨ellk, hck, hem⟩
    rwa [← hslot, hes] at h
  have hk0 : sp.ts L ≤ T.time k :=
    (AC.ts_le_iff_le_slot sp (hr.time_nonneg k) L).mpr (by omega)
  have hdl : ∀ c ≤ jc, T.deadline y c (T.time k) ≤ T.time k + sp.Δ := by
    intro c hcc
    have hb := Compose.ac_deadline_le_of_restarts (fun r hrc hrr =>
      hres r hrr ((hr.time_mono (hrc.trans hcc)).trans (htc.trans_le hTt))) (T.time k)
    simpa only [max_eq_left hk0] using hb
  have hdj : T.deadline y jc (T.time k) ≤ T.time jc := by
    rw [htc]
    linarith [hdl jc le_rfl]
  obtain ⟨p, hpj, hkp, hp, hpdl⟩ := hsync.message x hx k e.msg
    ⟨ellk, hck, Or.inl ⟨e, hem, rfl⟩⟩ (ha.trans hk0) y hy jc ell hc
    (hdj.trans (htc.trans_le hTt)) hdj
  have hpt : T.time p < sp.ts L + 2 * sp.Δ := by
    exact hpdl.trans_le ((hdl p hpj).trans (by linarith))
  have hpi : p < i := by
    by_contra hn
    have := hr.time_mono (Nat.le_of_not_gt hn)
    linarith
  have hsk : sp.slot (T.time p) = L := AC.slot_of_mem sp L (hk0.trans hkp) (by
    simp only [ACParams.ts] at hpt ⊢
    push_cast
    linarith)
  have huniq : ∀ m σ (v : Vote sp.n), v ∈ (T.state y m).pool σ →
      v.val = e.msg.val → v.slot = e.msg.slot → v = e.msg := by
    intro m σ v hm hvv hvs
    obtain ⟨j, _, e', hv', he'⟩ := hrun.honest.pool_vote y hy m σ v hm (by rwa [hvv, hval])
    rw [hvv, hval] at hv'
    obtain ⟨_, heq⟩ := AC.one_vote_per_slotU sp FGP H U T hr.toU x hx j k e' e hv'
      ⟨ellk, hck, hem⟩ (by rw [he', hvs])
    exact he'.symm.trans (congrArg (fun z => z.msg) heq)
  have hmono := AC.pool_mono hr hy (Nat.succ_le_of_lt hpi) (fun r hpr hri hrr => by
    obtain ⟨ellr, hcr, hrr'⟩ := hrr
    obtain ⟨u, _, hu, _, hprev⟩ := hr.sleep_of_restart y hy r ellr hcr hrr'
    obtain ⟨ellp, hcp, _⟩ := hp
    have h1 := hprev p (by omega) ellp hcp
    have h2 := hres r ⟨ellr, hcr, hrr'⟩ (hbefore r hri)
    linarith)
    L
  rcases AC.held_of_processAtU hr.toU hy hp (by rw [hes, hsk]; omega)
      (by rw [hes, hsk]) with held | ⟨v, hv, v', hv', hne, hvv, hvv'⟩
  · rw [hes] at held
    exact hmono held
  · have hs := AC.state_pool_slotU sp hr.toU hrun.vstart hy (p + 1) e.msg.slot
    have hvEq := huniq (p + 1) e.msg.slot v hv hvv (hs v hv)
    have hvEq' := huniq (p + 1) e.msg.slot v' hv' hvv' (hs v' hv')
    exact absurd (hvEq.trans hvEq'.symm) hne

/-- Pool votes of the latest label have finite vote stamps, independently of
the node's FG law. -/
theorem selected_mem_latest_votes
    {ini} (hrun : AC.ACRun proposer T H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {i L : Nat} {t : Time}
    {Phi : AC.Frm sp.n FGP}
    (hL : (L : Int) = (AC.latestView sp (T.state y i) Phi t).2)
    {v : Vote sp.n} (hv : v ∈ (T.state y i).pool L) :
    v ∈ (AC.latestView sp (T.state y i) Phi t).1.votes := by
  have hs := AC.state_pool_slotU sp hrun.localRun.toU hrun.vstart hy i L v hv
  have hstamp : (T.state y i).voteStamp v < ⊤ := by
    obtain ⟨q, _, _, hq, _⟩ := AC.pool_origin_sentU hrun.localRun.toU hrun.vstart hy i v (hs ▸ hv)
    rw [hq]
    exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
  exact (latest_mem hL v).1.mpr ⟨hv, hstamp⟩

/-- Actual delivered honest heads support the target. The remaining voters
are charged to faulty committee members, not to an assumed head certificate. -/
theorem selected_majority_of_delivered_votes
    {ini} (hrun : AC.ACRun proposer T H U ini)
    {y : Fin sp.n} (hy : y ∈ H) {i L : Nat} {t : Time}
    {Phi : AC.Frm sp.n FGP} (hPhi : FrameOK Phi) (hPhiU : Phi.tree ⊆ U)
    (hL : (L : Int) = (AC.latestView sp (T.state y i) Phi t).2)
    {R : AC.Blk sp.n FGP} (hR : R ∈ Phi.tree)
    {K : Set (Fin sp.n)}
    (hK : ∀ v ∈ (T.state y i).pool L, v.val ∈ K)
    (hcount : (K ∩ Hᶜ).ncard < (AC.voters {v | v ∈ (T.state y i).pool L} ∩ H).ncard)
    (hdeliv : ∀ x ∈ H, ∀ k e, AC.VoteAt T x k e → e.msg.slot = L →
      AC.VoteExtends U e.msg R ∧ e.msg ∈ (T.state y i).pool L ∧
        ∃ B ∈ Phi.tree, B.root = e.msg.head ∧ (T.state y i).blockStamp B.root < ⊤) :
    (AC.voters (AC.latestView sp (T.state y i) Phi t).1.votes).ncard <
      2 * (AC.supporters Phi (AC.latestView sp (T.state y i) Phi t).1
        (AC.latestView sp (T.state y i) Phi t).2 R).ncard := by
  let V := AC.latestView sp (T.state y i) Phi t
  let X := AC.voters {v | v ∈ (T.state y i).pool L} ∩ H
  have hpool : ∀ v ∈ V.1.votes, v ∈ (T.state y i).pool L :=
    fun v hv => ((latest_mem hL v).1.mp hv).1
  have hsupport : X ⊆ AC.supporters Phi V.1 V.2 R := by
    rintro x ⟨⟨v, hv, hvx⟩, hx⟩
    obtain ⟨k, _, e, he, hev⟩ := hrun.honest.pool_vote y hy i L v hv (hvx ▸ hx)
    have hes : e.msg.slot = L :=
      hev ▸ AC.state_pool_slotU sp hrun.localRun.toU hrun.vstart hy i L v hv
    obtain ⟨ell, hc, hem⟩ := he
    have hval := (AC.castAt_specU hrun.localRun.toU (hvx ▸ hx) ⟨hc, hem⟩).1
    have he : AC.VoteAt T v.val k e := ⟨ell, hc, hem⟩
    obtain ⟨⟨B, hBU, hBr, hRB⟩, hep, B', hB', hB'r, hstamp⟩ := hdeliv v.val (hvx ▸ hx) k e he hes
    have heq : B = B' := hrun.localRun.coherent.1 hBU (hPhiU hB') (hBr.trans hB'r.symm)
    subst B'
    obtain ⟨B', hB'U, hB'r', hBs⟩ := AC.honest_headU hrun.toU (hvx ▸ hx) he
    have heq : B' = B := hrun.localRun.coherent.1 hB'U hBU (hB'r'.trans hBr.symm)
    subst B'
    have heV := selected_mem_latest_votes hrun hy hL hep
    have hvstamp := ((latest_mem hL e.msg).1.mp heV).2
    have hresolve := (AC.resolutionTime_lt_iff hPhi).mpr
      ⟨⟨B, hB', hBr, hBs⟩, hvstamp, hBr ▸ hstamp⟩
    refine ⟨?_, e.msg, (latest_mem hL e.msg).2.mpr ⟨⟨hep, hvstamp⟩, hresolve⟩,
      hval.trans hvx, by rw [← hL, hes], B, hB', hBr,
      ProtocolBlocks.Frame.anc_tree_of_anc_U hrun.localRun.coherent hPhi hPhiU hR hRB hB'⟩
    intro heqv
    apply AC.honest_pool_not_equivocator hrun.localRun.toU hrun.vstart hrun.honest hy i L hx
    rcases heqv with ⟨a, ha, b, hb, hne, hax, hbx⟩
    exact ⟨a, hpool a ha, b, hpool b hb, hne, hax, hbx⟩
  have hcover : AC.voters V.1.votes ⊆ X ∪ (K ∩ Hᶜ) := by
    rintro x ⟨v, hv, hvx⟩
    by_cases hx : x ∈ H
    · exact Or.inl ⟨⟨v, hpool v hv, hvx⟩, hx⟩
    · exact Or.inr ⟨hvx ▸ hK v (hpool v hv), hx⟩
  have hcv := (Set.ncard_le_ncard hcover).trans (Set.ncard_union_le X (K ∩ Hᶜ))
  have hcs := Set.ncard_le_ncard hsupport
  change (K ∩ Hᶜ).ncard < X.ncard at hcount
  change (AC.voters V.1.votes).ncard < 2 * (AC.supporters Phi V.1 V.2 R).ncard
  omega

end Consensus.Goldilocks.Generic

end
