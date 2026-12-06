module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowLocal
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AgreeSetting
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SignedTick
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.WitnessFamily
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignGap
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.SignTick
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FastLockRenewal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshUpdate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Window.ProposalViable
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.CandidateReport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.OptimisticWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FullFrameWitness
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowReportOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.RegularTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLock
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.ExpiryFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AnchorPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.FGChain.QuorumMargin
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Proposal report follow over the shadow run

`proposal_report_follow_delayed_at` gives report and later proposal heads over a growing run and
a P-U frame window. The fresh report uses the adjacent update and signing calls, with the
unanimous vote heads of the P-U window. -/

namespace Consensus.Goldilocks.Shadow.PU.Growing

open AC (ACParams Payload gbar)
open Consensus.Goldilocks.Healing.Growing (ResetService CatchRun NoRestartAfter
  CommitteeHalfUpTo)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {hold : Time}

section

variable {ini : Fin sp.n → (goldilocksNode sp).State}

/-- Selected cache geometry puts a reader's finalized tip below the head of an
actual successful proposal. Both observations are bounded by the same window. -/
theorem F_anc_proposal_head_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {lo hi : Time} {M : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → lo ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg S root k, facts.Counted y j cfg S root k → facts.LiveBudget cfg hi)
    {y z : Fin sp.n} {i c s : Nat}
    (hy : y ∈ H (tr.time i)) (hz : z ∈ H (tr.time c))
    (hilo : lo ≤ tr.time i) (hihi : tr.time i ≤ hi)
    (hclo : lo ≤ tr.time c) (hchi : tr.time c ≤ hi)
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt z c ell)
    (hcall : ell.call = .proposal) (hti : tr.time c = sp.ts s)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state z c) ell.frame (tr.time c)).2 =
      some (d, pay)) :
    Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F d.head := by
  have hfr := (hrun.cutLaw z c _ (Compose.projAC_callAt.mp hc) hz).1
  obtain ⟨hFc, _, _, _, _, hmaxc, hcarrierc⟩ := geometry.cache z c (tr.time c)
    (hrun.time_nonneg c) hchi (fun k hk => hrun.time_mono hk.le) hz
  have hjc := geometry.hj_lt_hmax z c (tr.time c) (hrun.time_nonneg c) hchi
    (fun k hk => hrun.time_mono hk.le) hz
  have hfull := Healing.Growing.full_frame_viable_witness_atWith facts crossing hrun hinput
    hcoh hz (fun horizon hh => hchi.trans (hhorizon horizon hh))
    (fun cfg S root k hcount => facts.live_mono cfg hi (tr.time c)
      (hbudget z c hz hclo hchi cfg S root k hcount) hchi)
    hFc hcarrierc hjc hmaxc
  have hv := Healing.Growing.proposal_parent_viable_full_frame_atWith hac hz hc hfr hcall
    (by rwa [sp.slotTime_eq]) hd hfull
  have hwit := Healing.Growing.early_witness_viable_atWith hrun.time_mono
    hrun.time_nonneg hframe hz hclo hchi hfr hv
  have hD : d.head ∈ (tr.state z c).fg.tree := by
    rw [hfr, Node.frame_eq, Store.toFrame_viableHeads] at hv
    exact hv.1
  obtain ⟨hF, _, hFJ, _, _, _, hcarrier⟩ := geometry.cache y i (tr.time i)
    (hrun.time_nonneg i) hihi (fun k hk => hrun.time_mono hk.le) hy
  have hj := geometry.hj_lt_hmax y i (tr.time i) (hrun.time_nonneg i) hihi
    (fun k hk => hrun.time_mono hk.le) hy
  have hroot := (geometry.genesis z c (tr.time c) (hrun.time_nonneg c) hchi
    (fun k hk => hrun.time_mono hk.le) hz).2.2.2.2
  have hheight := fun B C hBC => (geometry.height z c (tr.time c)
    (hrun.time_nonneg c) hchi (fun k hk => hrun.time_mono hk.le) hz B C hBC).1
  exact hframe.finalized_below_descendant_atWith facts crossing hrun hinput hcoh hy hz
    (fun horizon hh => hihi.trans (hhorizon horizon hh))
    (fun horizon hh => hchi.trans (hhorizon horizon hh))
    (fun cfg S root k hcount => facts.live_mono cfg hi _
      (hbudget y i hy hilo hihi cfg S root k hcount) (max_le hihi hchi))
    (fun cfg S root k hcount => facts.live_mono cfg hi _
      (hbudget z c hz hclo hchi cfg S root k hcount) (max_le hihi hchi))
    hilo hihi hF hFJ hj hcarrier hroot hheight (fun _ => rfl) hwit hD .refl

/-- A window reader's finalized tip is below every honest proposal head in the window
(`FrameWindow.fcRoot_anc_proposal_head_at` over the shadow frame, where `fc_root = F`). -/
private theorem F_anc_proposal_head_at {lo hi : Time} {M : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y z : Fin sp.n} {i c s : Nat}
    (hy : y ∈ H (tr.time i)) (hz : z ∈ H (tr.time c))
    (hf : (H (max (tr.time i) (tr.time c)))ᶜ.ncard < 2 * sp.toParams.fg.q - sp.n)
    (hilo : lo ≤ tr.time i) (hihi : tr.time i ≤ hi)
    (hclo : lo ≤ tr.time c) (hchi : tr.time c ≤ hi)
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt z c ell)
    (hcall : ell.call = .proposal) (hti : tr.time c = sp.ts s)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state z c) ell.frame (tr.time c)).2 =
      some (d, pay)) :
    Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F d.head := by
  have hfc : (H (tr.time c))ᶜ.ncard < 2 * sp.toParams.fg.q - sp.n :=
    lt_of_le_of_lt (Set.ncard_le_ncard (Set.compl_subset_compl.mpr
      (hrun.antitone (le_max_right _ _)))) hf
  have hv := Healing.Growing.proposal_parent_viable_full_frame_at hrun hnc hz hfc hc hcall
    (by rwa [sp.slotTime_eq]) hd
  have hwit := Healing.Growing.early_witness_viable hrun hframe hz hclo hchi hc hv
  have hX : d.head ∈ (tr.state z c).fg.tree := by
    rw [Compose.Growing.frame_of_projAC_at hrun hz hc, Node.frame_eq,
      Store.toFrame_viableHeads] at hv
    exact hv.1
  exact hframe.finalized_below_descendant_at hrun hnc hy hz hz hf hilo hihi hX hwit hX .refl

/-- **A remapped optimistic write is followed by later honest proposal heads**
(`FrameWindow.optimistic_write_later_proposal_head_at` over the shadow run). The stock source
premise `A ⪯ fc_root ∨ ∃ Q, floor ≤ σ(Q).h ∧ (kindJ → J ⪯ A) ∧ A ⪯ Q` becomes the shadow frame's
viable-ancestor alternative: `A ⪯ F`, or `A` below a P-U viable head `Q` of the writer's frame
(`early_witness_viable'` gives `Q`'s witness clause inside the window); no `J ⪯ A` is asked. -/
theorem optimistic_write_later_proposal_head_at
    {g ΔF b : Time} {s₀ j N M : Nat} {isTop : Prop}
    {J R A D : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) (sp.ts N + sp.Δ) M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ sp.n - 1)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g ≤ sp.ts s₀) (hmb : sp.ts N + sp.Δ ≤ b) (hj : s₀ ≤ j)
    {y : Fin sp.n} {a : Nat} (hy : y ∈ H (tr.time a)) {CV : Set (AC.Vote sp.n)}
    {ellw : ACLabel (goldilocksNode sp)} (hcw : tr.projAC.CallAt y a ellw)
    (halo : sp.ts s₀ ≤ tr.time a) (hat : tr.time a < sp.ts j + 2 * sp.Δ)
    (hopt : AC.OptimisticLockAt tr.projAC y a j D CV)
    (hRA : Anc (tr.HonestBlocksAt H) R A) (hAD : Anc (tr.HonestBlocksAt H) A D)
    (hsource : ellw.frame.Anc A ellw.frame.F ∨
      ∃ Q ∈ ellw.frame.viableHeads, ellw.frame.Anc A Q)
    {r : Nat} (hrlo : j + 1 ≤ r) (hrN : r ≤ N)
    {z : Fin sp.n} {c : Nat} (hz : z ∈ H (tr.time c))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt z c ell)
    (hcall : ell.call = .proposal) (hti : tr.time c = sp.ts r)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state z c) ell.frame (tr.time c)).2 =
      some (d, pay)) (hK : CommitteeHalfUpTo tr H K g b) :
    Anc (tr.HonestBlocksAt H) R d.head := by
  have hts {p q : Nat} (hpq : p ≤ q) : sp.ts p ≤ sp.ts q :=
    (AC.ts_le_iff sp).2 (by exact_mod_cast hpq)
  have hahi : tr.time a ≤ sp.ts N + sp.Δ := by
    have ht := hts (hrlo.trans hrN)
    have he := AC.ts_succ j (sp := sp)
    linarith only [hat, ht, he, sp.toParams.hΔ]
  have hclo : sp.ts s₀ ≤ tr.time c := by rw [hti]; exact hts (by omega)
  have hchi : tr.time c ≤ sp.ts N + sp.Δ := by
    rw [hti]; linarith only [hts hrN, sp.toParams.hΔ]
  have hW := Compose.Growing.frameIn_at hrun hnc hy hcw
  rcases hsource with hroot | ⟨Q, hvQ, hAQ⟩
  · have hFe : ellw.frame.F = (tr.state y a).fg.F := by
      rw [Compose.Growing.frame_of_projAC_at hrun hy hcw, Node.frame_eq, Store.toFrame_F]
    have hrootU := hroot.mono hW.2
    rw [hFe] at hrootU
    exact hRA.trans (hrootU.trans (F_anc_proposal_head_at hframe hrun hnc hy hz
      (sp.toParams.fg.faults_lt_quorum_margin (hf (max (tr.time a) (tr.time c))
        ((hrun.time_nonneg a).trans (le_max_left _ _)) ((max_le hahi hchi).trans hmb)))
      halo hahi hclo hchi hc hcall hti hd))
  · have hslot : sp.slot (tr.time a) = j := by
      obtain ⟨_, _, _, hs, _⟩ := hopt
      exact hs
    have hjlo : sp.ts j ≤ tr.time a :=
      (AC.ts_le_iff_le_slot sp (hrun.time_nonneg a) _).2 (by rw [hslot])
    have hQw : Q ∈ ellw.frame.tree := by
      have hv := hvQ
      rw [Compose.Growing.frame_of_projAC_at hrun hy hcw, Node.frame_eq,
        Store.toFrame_viableHeads] at hv
      rw [Compose.Growing.frame_of_projAC_at hrun hy hcw, Node.frame_eq, Store.toFrame_tree]
      exact ⟨hv.1, hv.2.1⟩
    exact hRA.trans ((optimistic_later_heads_of_early_witness_at hrun hnc hsvc hawake hf
      hcatch hnr (hm.trans (hts hj)) hmb (hframe.mono (hts hj) le_rfl) hy hopt hAD hy hjlo
      hat hcw hQw hvQ (hAQ.mono hW.2) hK r hrlo hrN).2 z c ell hz hc hcall hti d pay hd)

end

/-- **A later honest proposal head extends an actual report above a slot-`u` block**
(`FrameWindow.toFG_later_proposal_head_after_at` over the shadow run). -/
theorem toFG_later_proposal_head_after_at
    {g ΔF b : Time} {s₀ u N M : Nat} {isTop : Prop}
    {J P R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) (sp.ts N + sp.Δ) M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ sp.n - 1)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀) (hwarm : s₀ + 2 * sp.k ≤ u)
    (hmb : sp.ts N + sp.Δ ≤ b)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hto : AC.ToFGAt tr.projAC y i ell R)
    (hPs : P.slot = u) (hPR : Anc (tr.HonestBlocksAt H) P R)
    (hihi : tr.time i ≤ sp.ts N + sp.Δ)
    {r : Nat} (ht : tr.time i < sp.ts r) (hrN : r ≤ N)
    {z : Fin sp.n} {c : Nat} (hz : z ∈ H (tr.time c))
    {ellp : ACLabel (goldilocksNode sp)} (hcp : tr.projAC.CallAt z c ellp)
    (hcall : ellp.call = .proposal) (hti : tr.time c = sp.ts r)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state z c) ellp.frame (tr.time c)).2 =
      some (d, pay)) (hK : CommitteeHalfUpTo tr H K g b) :
    Anc (tr.HonestBlocksAt H) R d.head := by
  have hts {p q : Nat} (hpq : p ≤ q) : sp.ts p ≤ sp.ts q :=
    (AC.ts_le_iff sp).2 (by exact_mod_cast hpq)
  have hk := sp.two_le_k
  have hU := Compose.Growing.honestBlocksAt_coherent hrun hnc
  obtain ⟨a, hai, j, ellw, D, CV, hya, ha, hD, hfast, hRA⟩ | ⟨hfb, hslow⟩
    := Healing.Growing.toFG_fast_candidate_origin_at hrun hnc hy hto
  swap
  · obtain ⟨Dd, _, _, hRdeep⟩ := hfb
    have hi0 := hrun.time_nonneg i
    have hr := Compose.Growing.acRun_upTo hrun hnc hi0
    obtain ⟨hΦ, hΦU⟩ := Compose.Growing.frameIn_at hrun hnc hy hto.1
    by_cases hanc : AC.highestLiveLock sp (tr.projAC.state y i).locks ell.frame (tr.time i) = none
    · have hRF : Anc (tr.HonestBlocksAt H) R (tr.state y i).fg.F := by
        have h := hRdeep.2.1
        simp only [AC.getAnchor, hanc, Option.getD_none] at h
        have hFe : ell.frame.F = (tr.state y i).fg.F := by
          rw [Compose.Growing.frame_of_projAC_at hrun hy hto.1, Node.frame_eq, Store.toFrame_F]
        rw [← hFe]
        exact h.mono hΦU
      have hchi : tr.time c ≤ sp.ts N + sp.Δ := by
        rw [hti]; linarith only [hts hrN, sp.toParams.hΔ]
      have hilo : sp.ts s₀ ≤ tr.time i := by
        have hRs := Compose.Growing.frame_slot_le_at hrun hnc hy hto.1 R hRdeep.1.1
        have hPRs := (Anc.slot_le hU hPR).1
        have hsi := (AC.ts_le_iff_le_slot sp hi0 (s₀ : Int)).2 (by omega)
        exact hsi
      have hclo : sp.ts s₀ ≤ tr.time c := by rw [hti]; exact hilo.trans ht.le
      exact hRF.trans (F_anc_proposal_head_at hframe hrun hnc hy hz
        (sp.toParams.fg.faults_lt_quorum_margin (hf (max (tr.time i) (tr.time c))
          (hi0.trans (le_max_left _ _)) ((max_le hihi hchi).trans hmb)))
        hilo hihi hclo hchi hcp hcall hti hd)
    obtain ⟨A, hanc⟩ := Option.ne_none_iff_exists'.mp hanc
    simp only [AC.getAnchor, hanc, Option.getD_some] at hRdeep
    obtain ⟨hRv, hRA, -, -⟩ := hRdeep
    obtain ⟨hAt, l, hl, hlA⟩ := (AC.deepest_mem hanc).1
    have hlf := hslow A hanc l hl hlA
    have hstate := Compose.Growing.projAC_upTo_state hrun (y := y) (le_refl (tr.time i))
    have hwf : AC.LocksWF sp (tr.projAC.state y i).locks := by
      have h := AC.locksWF_state hr.localRun hr.vstart hy i
      rwa [hstate] at h
    have hslot := hwf.slot_le_of_live hl
    obtain ⟨l₀, hl₀, B₀, hB₀, hB₀r, -, rfl⟩ := hl
    change sp.slot (tr.time i) ≤ l₀.slot + sp.k at hslot
    change l₀.fast = false at hlf
    obtain ⟨k, hki, D', ⟨ℓu, C, hu, hC, hD'⟩, L, hL, hLr, hLD⟩ :=
      AC.slow_lock_provenance hr.localRun hr.vstart hy i l₀ (hstate.symm ▸ hl₀) hlf
    obtain ⟨hkt, hu⟩ := (AC.upTo_updateAt hrun.time_mono).1 hu
    change tr.time k ≤ tr.time i at hkt
    have hs : (tr.projAC.upTo (tr.time i)).state y k = tr.projAC.state y k :=
      Trace.upTo_state _ y fun _ hq => (hrun.time_mono hq.le).trans hkt
    rw [hs] at hC hD'
    rw [Trace.upTo_time] at hD'
    have hsub := RunTrace.honestBlocks_upTo_subset (H := H) hrun.time_mono hi0
    obtain rfl : A = ell.frame.viableAncestor B₀ :=
      hΦ.coherent.1 hAt (AC.viableAncestor_anc hΦ hB₀).1 hlA.symm
    obtain rfl : B₀ = L := hU.1 (hΦU hB₀) (hsub hL) (hB₀r.trans hLr.symm)
    have hRD : Anc (tr.HonestBlocksAt H) R D' :=
      (Anc.mono hΦU (hRA.trans (AC.viableAncestor_anc hΦ hB₀).2)).trans (hLD.mono hsub)
    have hPR' := (Anc.slot_le hU hPR).1
    have hRs := Compose.Growing.frame_slot_le_at hrun hnc hy hto.1 R hRv.1
    have hsr : l₀.slot + 2 ≤ r := by
      by_contra hn
      have hlo := hts (show r ≤ l₀.slot + 1 by omega)
      have hstep := AC.ts_succ l₀.slot (sp := sp)
      have hwrite : tr.time k = sp.ts l₀.slot + 6 * sp.Δ := hu.2.2.1
      push_cast at hstep hlo
      linarith only [hlo, hstep, hwrite, hkt, ht, sp.toParams.hΔ]
    exact hRD.trans ((Healing.PU.regular_later_heads_at hframe hrun hnc hsvc hawake hf hcatch
      hnr (s := l₀.slot) (by omega) (by omega) (by omega) hm (by omega) hmb
      (hrun.antitone hkt hy) (Or.inr ⟨ℓu, C, hu, hC, hD'⟩) hK r (by omega) hrN).2 hsr
      z c ellp hz hcp hcall hti d pay hd)
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  have hr := hac.upTo (hrun.time_nonneg a)
  have ha' := (Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, ha⟩
  have hW := AC.frameIn_of_callAt hr.localRun hya ha'
  have hAD := (AC.viableAncestor_anc hW.1 hD).2.mono hW.2
  have hRD := hRA.trans hAD
  have hatime := hrun.time_mono hai.le
  have hfast' := (AC.upTo_fastLockAt (d := tr.time a) hrun.time_mono).mpr ⟨le_rfl, hfast⟩
  have hfast'' : AC.FastLockAt (tr.upTo (tr.time a)).projAC y a j D CV := by
    simpa only [RunTrace.upTo_projAC] using hfast'
  have hjtime : sp.ts j ≤ tr.time a := by
    rcases hfast with ⟨_, _, hu, _⟩ | ⟨_, _, _, hs, _⟩
    · have he : tr.time a = sp.ts j + 6 * sp.Δ := hu.2.2.1
      linarith only [he, sp.toParams.hΔ]
    · have hs' : sp.slot (tr.time a) = j := hs
      exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg a) _).2 (by rw [hs'])
  have hPD := (Anc.slot_le hac.localRun.coherent (hPR.trans hRD)).1
  have hs₀j : sp.ts s₀ ≤ sp.ts j := by
    have hDa := Compose.Growing.frame_slot_le_at hrun hnc hya ha D hD
    have hsa : sp.slot (tr.time a) ≤ j + 1 := by
      rcases hfast with ⟨_, _, hu, _⟩ | ⟨_, _, _, hs, _⟩
      · have he : tr.time a = sp.ts j + 6 * sp.Δ := hu.2.2.1
        by_contra hn
        have h2 := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg a) ((j + 2 : Nat) : Int)).2
          (by push_cast; omega)
        have h8 : sp.ts ((j + 2 : Nat) : Int) = sp.ts j + 8 * sp.Δ := by
          simp only [ACParams.ts]; push_cast; ring
        linarith only [he, h2, h8, sp.toParams.hΔ]
      · have hs' : sp.slot (tr.time a) = j := hs
        omega
    exact hts (by omega)
  have hDj := Healing.fast_selection_slot_le (hrun.upTo (hrun.time_nonneg a)) (hnc.upTo _)
    (by
      rw [RunTrace.upTo_projAC]
      exact AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hK.facts.hP _)
    hya hfast'' (hK.cs2 j (by linarith only [hm, hs₀j, sp.toParams.hΔ])
      (hjtime.trans (hatime.trans (hihi.trans hmb)))
      (tr.time a) (hrun.time_nonneg a) (hatime.trans (hihi.trans hmb)))
  have hjlo : u ≤ j := by omega
  have hjr : j < r := by
    by_contra hn
    exact (not_lt_of_ge ((hts (by omega : r ≤ j)).trans (hjtime.trans hatime))) ht
  rcases hfast with hreg | hopt
  · have hjr₂ : j + 2 ≤ r := by
      by_contra hn
      have hlo := hts (show r ≤ j + 1 by omega)
      have hstep := AC.ts_succ j (sp := sp)
      obtain ⟨_, _, hu, _⟩ := hreg
      have hwrite : tr.time a = sp.ts j + 6 * sp.Δ := hu.2.2.1
      push_cast at hstep hlo
      linarith only [hlo, hstep, hwrite, hatime, ht, sp.toParams.hΔ]
    exact hRD.trans ((Healing.PU.regular_later_heads_at hframe hrun hnc hsvc hawake hf hcatch
      hnr (by omega) (by omega) (by omega) hm (by omega) hmb hya
      (Or.inl ⟨CV, hreg⟩) hK r (by omega) hrN).2 (by omega) z c ellp hz hcp hcall hti d pay
      hd)
  · have halo : sp.ts s₀ ≤ tr.time a := hs₀j.trans hjtime
    have ho := (AC.upTo_optimisticLockAt hrun.time_mono).mpr ⟨le_rfl, hopt⟩
    have hat := (AC.optimisticLockAt_spec hr hya ho (AC.CommitteeDict.full sp.n)
      (fun _ _ _ => AC.mem_full _ _)).1
    apply optimistic_write_later_proposal_head_at hframe hrun hnc hsvc hawake hf hcatch hnr
      (by linarith only [hm, sp.toParams.hΔ]) hmb (by omega) hya ha halo hat hopt hRA hAD
      ?_ (by omega) hrN hz hcp hcall hti hd hK
    rcases Frame.ancestorCandidate_iff.mp
      (Frame.isViableAncestor_iff.mp (AC.viableAncestor_spec hW.1 hD)).2.1 with
      hbelow | hAv
    · exact Or.inl hbelow
    · obtain ⟨Q, hQ, hvQ, hAQ⟩ := Frame.viableTree_witness hAv
      exact Or.inr ⟨Q, hvQ, hAQ⟩

/-- Reports up to `e` slots after `t_{u+1} + 2Δ` precede proposals from slot `u + 3 + e`
(`FrameWindow.toFG_later_proposal_head_within_at` over the shadow run). -/
theorem toFG_later_proposal_head_within_at
    {g ΔF b : Time} {s₀ u N M e : Nat} {isTop : Prop}
    {J P R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) (sp.ts N + sp.Δ) M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ sp.n - 1)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀) (hwarm : s₀ + 2 * sp.k ≤ u)
    (hmb : sp.ts N + sp.Δ ≤ b)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hto : AC.ToFGAt tr.projAC y i ell R)
    (hPs : P.slot = u) (hPR : Anc (tr.HonestBlocksAt H) P R)
    (hihi : tr.time i ≤ sp.ts N + sp.Δ)
    (ht : tr.time i ≤ sp.ts (u + 1 + e : Nat) + 2 * sp.Δ)
    {r : Nat} (hrlo : u + 3 + e ≤ r) (hrN : r ≤ N)
    {z : Fin sp.n} {c : Nat} (hz : z ∈ H (tr.time c))
    {ellp : ACLabel (goldilocksNode sp)} (hcp : tr.projAC.CallAt z c ellp)
    (hcall : ellp.call = .proposal) (hti : tr.time c = sp.ts r)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state z c) ellp.frame (tr.time c)).2 =
      some (d, pay)) (hK : CommitteeHalfUpTo tr H K g b) :
    Anc (tr.HonestBlocksAt H) R d.head := by
  have hlo : sp.ts (u + 1 + e + 1 : Nat) ≤ sp.ts r :=
    (AC.ts_le_iff sp).2 (by push_cast; omega)
  have hstep := AC.ts_succ (u + 1 + e) (sp := sp)
  have hlt : tr.time i < sp.ts r := by
    push_cast at hlo hstep ht
    linarith only [ht, hlo, hstep, sp.toParams.hΔ]
  exact toFG_later_proposal_head_after_at hframe hrun hnc hsvc hawake hf hcatch hnr hm hwarm
    hmb hy hto hPs hPR hihi hlt hrN hz hcp hcall hti hd hK

/-- At a public signing time after a warm update deadline, a node honest then executes a joined
`ac_to_fg` call (`toFG_call_of_sign_at` over the shadow run and its calendar). -/
theorem toFG_call_of_sign_at {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {g : Time} (hnr : NoRestartAfter tr H (gbar g))
    {sign : Fin sp.n → Time → Bool} (hcal : tr.SignCalendarAt proposer dg H sign)
    {y : Fin sp.n} {t : Time} {u : Nat} (hy : y ∈ H t) (hgu : gbar g ≤ sp.ts u)
    (ht : sp.ts u + 6 * sp.Δ ≤ t) (hpub : sp.toParams.IsPublic t) (hawake : tr.awake y t)
    (hsign : sign y t = true) :
    ∃ i ell, tr.projAC.CallAt y i ell ∧ ell.call = .toFG ∧ tr.time i = t ∧
      AC.joined sp (tr.projAC.state y i) (tr.time i) := by
  have hΔ := sp.toParams.hΔ
  have ht0 : 0 ≤ t := by
    have hu0 : 0 ≤ sp.ts u := by simp only [ACParams.ts]; positivity
    linarith
  obtain ⟨j, hj⟩ := Healing.Growing.signTickAt_of_calendar_at hrun hcal hy ht0 hpub hawake hsign
  obtain ⟨x, hg⟩ := hj
  obtain ⟨k, ell, hc, hcall, htime⟩ := Healing.toFG_call_of_signing_tick hg
  exact ⟨j + k, ell, hc, hcall, htime,
    Healing.Growing.joined_of_restart_le_at hrun hnc hy (by linarith)
    (fun r _ hyr hrs => (hnr y r hyr hrs).trans hgu) htime⟩

/-- A block of an honest frame above a non-genesis block is not genesis
(`root_ne_genesis_of_anc` over the shadow run). -/
private theorem root_ne_genesis_of_anc {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    {P B : AC.Blk sp.n (List (FG.Att sp.n))} (hPg : P.root ≠ sp.genesisRoot)
    (hPB : Anc (tr.HonestBlocksAt H) P B) (hB : B ∈ ell.frame.tree) :
    B.root ≠ sp.genesisRoot := by
  intro hg
  have hr := (Compose.goldilocks_ac_projection_from (hrun.upTo (hrun.time_nonneg i))
    (hnc.upTo (tr.time i))).localRun
  rw [RunTrace.upTo_projAC] at hr
  have hc' : (tr.projAC.upTo (tr.time i)).CallAt y i ell :=
    (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  obtain ⟨G, hGU, hGr, hGp⟩ := AC.genesis_mem_of_callU sp hr.toU hy _ _ hc'
  have hsub := RunTrace.honestBlocks_upTo_subset (H := H) hrun.time_mono (hrun.time_nonneg i)
  have hU := Compose.Growing.honestBlocksAt_coherent hrun hnc
  have hBU : B ∈ tr.HonestBlocksAt H := hsub ((AC.frameIn_of_callAt hr hy hc').2 hB)
  obtain rfl : B = G := hU.1 hBU (hsub hGU) (hg.trans hGr.symm)
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hPB with h | ⟨c, -, hcG⟩
  · exact hPg (by rw [← h]; exact hg)
  · simp [hcG.2.2] at hGp

/-- Follow one allowed signing time within the gap. Only the candidate acquisition differs
between the warm update and a later signing. -/
private theorem proposal_report_follow_of_sign_at
    {g ΔF b t' : Time} {s₀ u N M G : Nat} {isTop : Prop}
    {J P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀)
      (max (sp.ts N + 2 * sp.Δ) (sp.ts (u + 1 : Nat) + 2 * sp.Δ + (G : Time) * sp.Δ))
      M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ sp.n - 1)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀) (hwarm : s₀ + 2 * sp.k ≤ u)
    (hN : u + 1 ≤ N)
    (hmb : max (sp.ts N + 2 * sp.Δ) (sp.ts (u + 1 : Nat) + 2 * sp.Δ + (G : Time) * sp.Δ) ≤ b)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts u + sp.Δ)) (hdes : z = proposer u)
    {kP : Nat} (hP : tr.ProposesAt z kP P) (hPs : P.slot = u)
    {sign : Fin sp.n → Time → Bool} (hcal : tr.SignCalendarAt proposer dg H sign)
    {y : Fin sp.n} (hy : y ∈ H (sp.ts (u + 1 : Nat) + 2 * sp.Δ + (G : Time) * sp.Δ))
    (htl : sp.ts (u + 1 : Nat) + 2 * sp.Δ ≤ t')
    (htr : t' ≤ sp.ts (u + 1 : Nat) + 2 * sp.Δ + (G : Time) * sp.Δ)
    (hpub' : sp.toParams.IsPublic t') (hs' : sign y t' = true)
    (hK : CommitteeHalfUpTo tr H K g b) :
    ∃ i ell R, y ∈ H (tr.time i) ∧ AC.ToFGAt tr.projAC y i ell R ∧
      sp.ts u ≤ tr.time i ∧ tr.time i ≤ sp.ts (u + 1 : Nat) + 2 * sp.Δ + (G : Time) * sp.Δ ∧
      Anc (tr.HonestBlocksAt H) P R ∧
      ∀ x, u + 3 + (G + 3) / 4 ≤ x → x ≤ N → ∀ w c ellp, w ∈ H (tr.time c) →
        tr.projAC.CallAt w c ellp → ellp.call = .proposal → tr.time c = sp.ts x →
        ∀ d pay, (AC.acProposal sp (tr.projAC.state w c) ellp.frame (tr.time c)).2 =
          some (d, pay) → Anc (tr.HonestBlocksAt H) R d.head := by
  have hΔ := sp.toParams.hΔ
  have hts {p q : Nat} (hpq : p ≤ q) : sp.ts p ≤ sp.ts q :=
    (AC.ts_le_iff sp).2 (by exact_mod_cast hpq)
  have hstep (a : Nat) : sp.ts (a + 1 : Nat) = sp.ts a + 4 * sp.Δ := AC.ts_succ a
  set T := sp.ts (u + 1 : Nat) + 2 * sp.Δ with hTdef
  have hT : T = sp.ts u + 6 * sp.Δ := by rw [hTdef, hstep]; ring
  have hyt' : y ∈ H t' := hrun.antitone htr hy
  have hsu := hts (show s₀ ≤ u by omega)
  have hgu : gbar g ≤ sp.ts u := by linarith
  have hm1 := le_max_left (sp.ts N + 2 * sp.Δ) (T + (G : Time) * sp.Δ)
  have hm2 := le_max_right (sp.ts N + 2 * sp.Δ) (T + (G : Time) * sp.Δ)
  have huN := hts (show u ≤ N by omega)
  have hun := Healing.Growing.Shadow.honest_vote_heads_eq_at
    (hframe.mono le_rfl (by linarith only [huN, hΔ, hm1]))
    hrun hnc hsvc hawake hf hcatch hnr hm hwarm (by linarith only [huN, hΔ, hm1, hmb])
    hz hdes hP hPs hK
  obtain ⟨i, ell, hc, hcall, hti, hjoin, B, hB, hPB⟩ : ∃ i ell,
      tr.projAC.CallAt y i ell ∧ ell.call = .toFG ∧ tr.time i = t' ∧
      AC.joined sp (tr.projAC.state y i) (tr.time i) ∧
      ∃ B ∈ AC.toFGCandidates sp (tr.projAC.state y i) ell.frame (tr.time i),
        Anc (tr.HonestBlocksAt H) P B := by
    rcases htl.eq_or_lt with heq | hlt
    · have hmargin : gbar g + 2 * sp.Δ ≤ sp.ts u := by linarith
      have hTN : T ≤ sp.ts N + 2 * sp.Δ := add_le_add (hts hN) le_rfl
      have hTb := hTN.trans (hm1.trans hmb)
      have hshort := hframe.mono hsu (hTN.trans hm1)
      have hk := sp.two_le_k
      have hj := fun w hw => Healing.Growing.joined_voteTime_of_warm_frame_at hrun hnr hm
        (by omega : s₀ + 1 ≤ u) (y := w) hw
      have hyT : y ∈ H T := heq.symm ▸ hyt'
      have hsT : sign y T = true := heq.symm ▸ hs'
      obtain ⟨k, ell, ell', hu, hc, hto, ht, hframes⟩ :=
        Healing.Growing.update_toFG_calls_of_awake_at hrun hnc hawake hnr hmargin
          hTb hcal hyT hsT
      have hku : tr.time k = sp.ts u + 6 * sp.Δ := hu.2.2.1
      have hyk : y ∈ H (tr.time k) := by rw [hku, ← hT]; exact hyT
      obtain ⟨hvi, hconf, hfast, hva⟩ :=
        Healing.Growing.Shadow.unanimous_update_selection_primed_at'
          hshort hrun hnc hsvc hawake hf hcatch hnr hmargin hj hTb hz hdes hP hPs hun hK hyk hu
      have hnv := Healing.Growing.Shadow.unanimous_update_no_veto_primed_at' hshort hrun hnc
        hsvc hawake hf hcatch hnr hmargin hj hTb hz hdes hP hPs hun hK hyk hu
      obtain ⟨e, he, hlock⟩ := Healing.Growing.fresh_fast_lock_of_selection_at hrun hnc hyk hu
        hvi.1 hconf hnv hfast hva
      have hl : (⟨P.root, u, true, e⟩ : AC.Lock) ∈ (tr.projAC.state y (k + 1)).locks := by
        simpa only [Trace.state_succ_of_call tr.projAC hu.1] using hlock
      have hj' := Healing.Growing.joined_of_restart_le_at hrun hnc hyT
        (by rw [hT]; linarith only [hΔ] : sp.ts u + 4 * sp.Δ ≤ T)
        (fun r _ hyr hrs => (hnr y r hyr hrs).trans hgu) ht
      exact ⟨k + 1, ell', hc, hto, ht.trans heq, hj', P,
        Healing.fresh_lock_toFG_candidate (hframes.symm ▸ hvi) (hframes.symm ▸ hva) hl he ht,
        .refl⟩
    · have ht'b : t' ≤ b := htr.trans (hm2.trans hmb)
      obtain ⟨i, ell, hc, hcall, hti, hjoin⟩ := toFG_call_of_sign_at hrun hnc hnr hcal hyt' hgu
        (by rw [← hT]; exact htl) hpub' (hawake y t' hyt' (by linarith) ht'b) hs'
      exact ⟨i, ell, hc, hcall, hti, hjoin,
        Healing.Growing.toFG_candidate_pre_within_primed_at' hframe hrun hnc hsvc
          hawake hf hcatch hnr hm hwarm hmb hz hdes hP hPs hun hK (hti ▸ hyt') hc
          (by rw [hti]; exact hlt) (by rw [hti]; exact htr.trans hm2)⟩
  have hyi : y ∈ H (tr.time i) := hti ▸ hyt'
  -- `P` is not genesis: it was accepted by its honest proposer
  have hptime : tr.time kP = sp.ts u := by
    simpa only [sp.slotTime_eq, hPs, ACParams.ts] using hP.2.2
  have hzk : z ∈ H (tr.time kP) := hrun.antitone (by rw [hptime]; linarith only [hΔ]) hz
  have hP' : (tr.upTo (tr.time kP)).ProposesAt z kP P :=
    ⟨(RunTrace.upTo_ownBlockAt _).mpr ⟨le_rfl, hP.1⟩, hP.2⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hacc, _⟩ :=
    Healing.honestProposalRun_of_proposesAt (hrun.upTo (hrun.time_nonneg kP))
      (hnc.upTo _) hzk hdes hP' hPs
  rw [← hdes] at hacc
  have hPg := AC.accept_ne_genesisU sp
    (Compose.goldilocks_ac_projection_from (hrun.upTo (hrun.time_nonneg kP))
      (hnc.upTo _)).localRun.toU hzk hacc
  have hBg := root_ne_genesis_of_anc hrun hnc hyi hc hPg hPB hB.1.1
  obtain ⟨r, ellr, R, hR, hrt, hBR⟩ :=
    Healing.Growing.report_of_compatible_candidate_of_run_at hrun hnc hyi hc hcall hjoin hBg hB
      (Healing.Growing.toFG_candidates_compatible_at_call_at hrun hnc hyi hc hB)
  have hPR := hPB.trans hBR
  have hrlo :=
    Healing.Growing.toFG_time_ge_of_ancestor_slot_at hrun hnc (hrun.antitone hrt hyi) hR hPs hPR
  have hrhi : tr.time r ≤ T + (G : Time) * sp.Δ := hrt.trans (by rw [hti]; exact htr)
  refine ⟨r, ellr, R, hrun.antitone hrt hyi, hR, hrlo, hrhi, hPR, ?_⟩
  intro x hx hxN w c ellp hw hcp hcallp htc d pay hd
  -- a head witness puts `t_N` after the delayed report
  have he : (G : Time) * sp.Δ ≤ sp.ts (u + 1 + (G + 3) / 4 : Nat) - sp.ts (u + 1 : Nat) := by
    have h4 : (G : Time) ≤ 4 * (((G + 3) / 4 : Nat) : Time) := by
      have : G ≤ 4 * ((G + 3) / 4) := by omega
      exact_mod_cast this
    have hte : sp.ts (u + 1 + (G + 3) / 4 : Nat) =
        sp.ts (u + 1 : Nat) + 4 * sp.Δ * (((G + 3) / 4 : Nat) : Time) := by
      simp only [ACParams.ts]; push_cast; ring
    have hm4 : (G : Time) * sp.Δ ≤ 4 * sp.Δ * (((G + 3) / 4 : Nat) : Time) := by
      nlinarith
    linarith
  have hxN' := hts (show u + 1 + (G + 3) / 4 + 1 ≤ N by omega)
  have hxs := hstep (u + 1 + (G + 3) / 4)
  have hNΔ : sp.ts N + sp.Δ ≤ max (sp.ts N + 2 * sp.Δ) (T + (G : Time) * sp.Δ) := by
    linarith
  exact toFG_later_proposal_head_within_at (e := (G + 3) / 4) (hframe.mono le_rfl hNΔ) hrun
    hnc hsvc hawake hf hcatch hnr hm hwarm (hNΔ.trans hmb) (hrun.antitone hrt hyi) hR hPs hPR
    (by linarith) (by linarith) (by omega) hxN hw hcp hcallp htc hd hK

private theorem warm_signing_public (u : Nat) :
    sp.toParams.IsPublic (sp.ts (u + 1 : Nat) + 2 * sp.Δ) :=
  ⟨4 * (u : Int) + 6, by rw [AC.ts_succ]; simp only [ACParams.ts]; ring⟩

/-- The report and subsequent proposal heads under a bounded signing gap. -/
theorem proposal_report_follow_delayed_at
    {g ΔF b t₀ : Time} {s₀ u N M G : Nat} {isTop : Prop}
    {J P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀)
      (max (sp.ts N + 2 * sp.Δ) (sp.ts (u + 1 : Nat) + 2 * sp.Δ + (G : Time) * sp.Δ))
      M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ sp.n - 1)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀) (hwarm : s₀ + 2 * sp.k ≤ u)
    (hN : u + 1 ≤ N)
    (hmb : max (sp.ts N + 2 * sp.Δ) (sp.ts (u + 1 : Nat) + 2 * sp.Δ + (G : Time) * sp.Δ) ≤ b)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts u + sp.Δ)) (hdes : z = proposer u)
    {kP : Nat} (hP : tr.ProposesAt z kP P) (hPs : P.slot = u)
    {sign : Fin sp.n → Time → Bool} (hcal : tr.SignCalendarAt proposer dg H sign)
    (hgap : SignGapAt sp.toParams sign G t₀) (ht₀ : t₀ ≤ sp.ts (u + 1 : Nat) + 2 * sp.Δ)
    {y : Fin sp.n} (hy : y ∈ H (sp.ts (u + 1 : Nat) + 2 * sp.Δ + (G : Time) * sp.Δ))
    (hK : CommitteeHalfUpTo tr H K g b) :
    ∃ i ell R, y ∈ H (tr.time i) ∧ AC.ToFGAt tr.projAC y i ell R ∧
      sp.ts u ≤ tr.time i ∧ tr.time i ≤ sp.ts (u + 1 : Nat) + 2 * sp.Δ + (G : Time) * sp.Δ ∧
      Anc (tr.HonestBlocksAt H) P R ∧
      ∀ x, u + 3 + (G + 3) / 4 ≤ x → x ≤ N → ∀ w c ellp, w ∈ H (tr.time c) →
        tr.projAC.CallAt w c ellp → ellp.call = .proposal → tr.time c = sp.ts x →
        ∀ d pay, (AC.acProposal sp (tr.projAC.state w c) ellp.frame (tr.time c)).2 =
          some (d, pay) → Anc (tr.HonestBlocksAt H) R d.head := by
  obtain ⟨t', htl, htr, hpub, hs⟩ := hgap.of_public (y := y) ht₀ (warm_signing_public u)
  exact proposal_report_follow_of_sign_at hframe hrun hnc hsvc hawake hf hcatch hnr hm hwarm
    hN hmb hz hdes hP hPs hcal hy htl htr hpub hs hK

end Consensus.Goldilocks.Shadow.PU.Growing

end
