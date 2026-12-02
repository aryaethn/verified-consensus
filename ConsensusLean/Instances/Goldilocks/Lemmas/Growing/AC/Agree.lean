module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.MergedOpponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewAgree
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Ready
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Proposer agreement with honesty through the consuming vote -/

namespace Consensus.Goldilocks.AC.Growing

variable {FGP : Type} {sp : ACParams}

/-- `Sync[a, b]` with time-indexed honesty gives `Sync[a, b]` on the prefix up to `d` for the
validators honest at `d`. -/
private theorem syncAC_upTo
    {H : Time → Set (Fin sp.n)} {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {ini}
    (hr : Goldilocks.Growing.ACLocalRun (goldilocksAC sp FGP) H U tr ini) {a b d : Time}
    (hsync : SyncACAt (goldilocksAC sp FGP) H U a b tr) :
    SyncAC (goldilocksAC sp FGP) (H d) U a b (tr.upTo d) := by
  refine ⟨?_, ?_⟩
  · intro x hx k v hsend ha hb y hy c ℓ hcc hdl
    obtain ⟨hkd, hsend⟩ := (ACTrace.upTo_sendOrAdmit hr.time_mono).mp hsend
    obtain ⟨hcd, hcc⟩ := (Trace.upTo_callAt tr).mp hcc
    rw [ACTrace.upTo_deadline hr.time_mono hcd] at hdl
    obtain ⟨r, hrc, hkr, hproc, ht⟩ := hsync.1 x k v (hr.antitone hkd hx) hsend ha hb
      y c ℓ (hr.antitone hcd hy) hcc hdl
    have hrd := (hr.time_mono hrc).trans hcd
    exact ⟨r, hrc, hkr, (ACTrace.upTo_processAt (A := goldilocksAC sp FGP)).mpr ⟨hrd, hproc⟩,
      by rwa [ACTrace.upTo_deadline hr.time_mono hrd]⟩
  · intro x hx k B hacc ha hb y hy c ℓ hcc hdl hanc
    obtain ⟨hkd, hacc⟩ := (ACTrace.upTo_acceptAt (A := goldilocksAC sp FGP)).mp hacc
    obtain ⟨hcd, hcc⟩ := (Trace.upTo_callAt tr).mp hcc
    rw [ACTrace.upTo_deadline hr.time_mono hcd] at hdl
    obtain ⟨r, hrc, hacc, ht⟩ := hsync.2 x k B (hr.antitone hkd hx) hacc ha hb
      y c ℓ (hr.antitone hcd hy) hcc hdl hanc
    have hrd := (hr.time_mono hrc).trans hcd
    exact ⟨r, hrc, (ACTrace.upTo_acceptAt (A := goldilocksAC sp FGP)).mpr ⟨hrd, hacc⟩,
      by rwa [ACTrace.upTo_deadline hr.time_mono hrd]⟩

/-- **Every vote an honest proposal declares is counted at an honest slot-`(s+1)` vote**, with
time-indexed honesty: `count_declared_of_syncU` on the prefix up to the vote, for a proposer
honest at the vote and a voter honest at it. -/
theorem count_declared_of_syncAt
    {H : Time → Set (Fin sp.n)} {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    {proposer : Nat → Fin sp.n} {ini} (hrun : ACRun proposer tr H U ini)
    {s : Nat} {p y : Fin sp.n} {i j : Nat} {ℓp ℓy : ACLabel (goldilocksAC sp FGP)}
    {pay : Payload sp.n} {e : Em sp FGP}
    (hp : p ∈ H (tr.time j)) (hy : y ∈ H (tr.time j))
    (hprop : ProposalAt tr p i ℓp pay) (hti : tr.time i = sp.ts (s + 1 : Nat))
    (hc : CastAt tr y j ℓy e) (hs : e.msg.slot = s + 1)
    (hP : ∃ P ∈ ℓy.frame.tree, P.slot = s + 1 ∧ P.acPayload = pay)
    (hdeadline : tr.time j = sp.ts (s + 1 : Nat) + sp.Δ)
    (hsync : SyncACAt (goldilocksAC sp FGP) H U (sp.ts s) (sp.ts (s + 1 : Nat)) tr) :
    ∀ v ∈ (tr.state p i).pool s, ShouldCountDeclaredVote sp e.readPoint v := by
  have hr := hrun.localRun
  have hd := hr.time_nonneg j
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hjt : tr.time i ≤ tr.time j := by
    obtain ⟨P, hP, hPs, _⟩ := hP
    have hslot := frame_slot_leU sp (hr.upTo hd).toU hy hc'.1 P hP
    rw [hPs] at hslot
    rw [hti]
    exact (ts_le_iff_le_slot sp hd (s + 1 : Nat)).mpr (by exact_mod_cast hslot)
  have hstate : (tr.upTo (tr.time j)).state p i = tr.state p i :=
    Trace.upTo_state tr p fun _ hk => (hr.time_mono hk.le).trans hjt
  have hprop' : ProposalAt (tr.upTo (tr.time j)) p i ℓp pay := by
    obtain ⟨hc, hcall, d, hp⟩ := hprop
    refine ⟨(Trace.upTo_callAt tr).mpr ⟨hjt, hc⟩, hcall, d, ?_⟩
    simpa only [hstate, Trace.upTo_time] using hp
  have h := count_declared_of_syncU (hrun.upTo hd).localRun.toU hrun.vstart hp hy
    hprop' hti hc' hs hP hdeadline (syncAC_upTo hr hsync)
  rwa [hstate] at h

/-- Proposer honesty covers both frame-reading cuts. -/
theorem proposer_voters_agree_of_honest_max
    {H : Time → Set (Fin sp.n)} {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    {proposer : Nat → Fin sp.n} (hrun : ACRun proposer tr H U)
    {s : Nat} {p y : Fin sp.n} {i j : Nat} {ℓp ℓy : ACLabel (goldilocksAC sp FGP)}
    {pay : Payload sp.n} {e : Em sp FGP}
    (hpmax : p ∈ H (max (tr.time i) (tr.time j))) (hy : y ∈ H (tr.time j))
    (hpp : p = proposer (s + 1)) (hprop : ProposalAt tr p i ℓp pay)
    (hti : tr.time i = sp.ts (s + 1 : Nat)) (hc : CastAt tr y j ℓy e)
    (hs : e.msg.slot = s + 1)
    (hPy : ∃ P ∈ ℓy.frame.tree, P.slot = s + 1 ∧ P.acPayload = pay)
    (hsync : SyncACAt (goldilocksAC sp FGP) H U (sp.ts s) (sp.ts (s + 1 : Nat)) tr)
    (heq : {X | X ∈ ℓp.frame.tree ∧ X.slot ≤ s} = {X | X ∈ ℓy.frame.tree ∧ X.slot ≤ s}) :
    (∀ B ∈ ℓp.frame.tree, B.slot ≤ s →
      opponents sp ℓy.frame (mergedVoteView sp e.readPoint ℓy.frame (s + 1)) s B ⊆
        opponents sp ℓp.frame (View.ofLists pay) s B) ∧
    (tr.time j < sp.ts (s + 1 : Nat) + sp.Δ →
      ∃ P ∈ ℓy.frame.tree, P.slot = s + 1 ∧ P.acPayload = pay ∧ e.msg.head = P.root) ∧
    (tr.time j = sp.ts (s + 1 : Nat) + sp.Δ →
      ∀ B ∈ ℓp.frame.tree, B.slot ≤ s →
        opponents sp ℓp.frame (View.ofLists pay) s B =
          opponents sp ℓy.frame (mergedVoteView sp e.readPoint ℓy.frame (s + 1)) s B) := by
  have hr := hrun.localRun
  have hm := hr.time_mono
  have hp := hr.antitone (le_max_left _ _) hpmax
  have hpr := hrun.upTo (hr.time_nonneg i)
  have hyr := hrun.upTo (hr.time_nonneg j)
  have statep : (tr.upTo (tr.time i)).state p i = tr.state p i :=
    Trace.upTo_state tr p fun _ hk => hm hk.le
  have statey : (tr.upTo (tr.time j)).state y (j + 1) = tr.state y (j + 1) :=
    Trace.upTo_state tr y fun _ hk => hm (Nat.le_of_lt_succ hk)
  obtain ⟨hcp, hcall, d, hpay⟩ := hprop
  have hcp' := (Trace.upTo_callAt tr).mpr ⟨le_rfl, hcp⟩
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  obtain ⟨hΦp, hΦpU⟩ := frameIn_of_callU hpr.localRun.toU hp hcp'
  obtain ⟨hΦy, hΦyU⟩ := frameIn_of_callU hyr.localRun.toU hy hc'.1
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hts : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hcast : ((s + 1 : Nat) : Int) - 1 = (s : Int) := by push_cast; ring
  have hsi : sp.slot (tr.time i) = s + 1 := by
    rw [hti]; exact slot_of_mem sp (s + 1) le_rfl ((ts_lt_iff sp).2 (by push_cast; omega))
  obtain ⟨hjp, hpay', hrt⟩ := proposal_payload hpay
  rw [hsi, hcast] at hpay'
  subst hpay'
  have hrsp : ∀ k ≤ i, tr.RestartAt p k → tr.time k ≤ sp.ts s := by
    have he := hpr.localRun.exec i ℓp hcp'.2 (hcp'.1 ▸ hp)
    rw [hcp'.1, hcall] at he
    have hj' : joined sp ((tr.upTo (tr.time i)).post i) (tr.time i) := by
      have hpost : (tr.upTo (tr.time i)).post i =
          (acProposal sp ((tr.upTo (tr.time i)).state p i) ℓp.frame (tr.time i)).1 :=
        (congrArg Prod.fst he).symm
      unfold joined; rw [hpost, statep, hrt]; exact hjp
    intro k hk hrk
    have hh := (AC.joined_awake sp FGP _ U _ hpr.localRun p hp i ℓp hcp' hj').2 k hk
      ((ACTrace.upTo_restartAt (A := goldilocksAC sp FGP)).mpr ⟨hm hk, hrk⟩)
    simpa only [Trace.upTo_time, hsi, hcast] using hh
  obtain ⟨_, hys, hyj, _⟩ := castAt_specU hyr.localRun.toU hy hc'
  have hsj : sp.slot (tr.time j) = s + 1 := by change e.msg.slot = sp.slot (tr.time j) at hys; omega
  have hrsy : ∀ k ≤ j, tr.RestartAt y k → tr.time k ≤ sp.ts s := by
    have hj' : joined sp ((tr.upTo (tr.time j)).post j) (tr.time j) := by
      unfold joined; rw [restartTime_of_castAtU hyr.localRun.toU hy hc']; exact hyj
    intro k hk hrk
    have hh := (AC.joined_awake sp FGP _ U _ hyr.localRun y hy j ℓy hc'.1 hj').2 k hk
      ((ACTrace.upTo_restartAt (A := goldilocksAC sp FGP)).mpr ⟨hm hk, hrk⟩)
    simpa only [Trace.upTo_time, hsj, hcast] using hh
  obtain ⟨P, hP, hPs, hPpay⟩ := hPy
  have hPv : declaredHeadVotes P = (voteViewList (tr.state p i) ℓp.frame (s : Int) ⊤).1 := by
    simp only [declaredHeadVotes, hPpay]
  have hPsup : declaredSupportVotes P = (voteViewList (tr.state p i) ℓp.frame (s : Int) ⊤).2 := by
    simp only [declaredSupportVotes, hPpay]
  have huniq : ∀ k ℓk, k ≤ j → tr.CallAt y k ℓk → ∀ X ∈ ℓk.frame.tree,
      X.slot = s + 1 → X = P := by
    intro k ℓk hkj hck X hX hXs
    have hkt := hm hkj
    have hyk := hr.antitone hkt hy
    have hpj := hr.antitone (le_max_right _ _) hpmax
    have hpk := hr.antitone hkt hpj
    have hck' := (Trace.upTo_callAt tr).mpr ⟨hkt, hck⟩
    have hXp := hrun.honest.proposer X ⟨y, k, ℓk, hyk, hck, hX⟩ (by
      intro hroot
      obtain ⟨G, hG, hGr, hGs⟩ := AC.genesis_mem hyr.localRun hy k hck'
      have he := hr.coherent.1 ((frameIn_of_callU hyr.localRun.toU hy hck').2 hX) hG
        (hroot.trans hGr.symm)
      rw [he, hGs] at hXs
      omega)
    have hPp := hrun.honest.proposer P ⟨y, j, ℓy, hy, hc.1, hP⟩ (by
      intro hroot
      obtain ⟨G, hG, hGr, hGs⟩ := AC.genesis_mem hyr.localRun hy j hc'.1
      have he := hr.coherent.1 (hΦyU hP) hG (hroot.trans hGr.symm)
      rw [he, hGs] at hPs
      omega)
    rw [hXs, ← hpp] at hXp
    rw [hPs, ← hpp] at hPp
    exact hrun.honest.one_block y k ℓk X y j ℓy P hyk hck hX hy hc.1 hP
      (hXp ▸ hr.antitone (max_le hkt le_rfl) hpj) (hXp.trans hPp.symm) (hXs.trans hPs.symm)
  have hpool : ∀ w ∈ (tr.state p i).pool s, (tr.state p i).voteStamp w < ⊤ := by
    intro w hw
    have hw' : w ∈ ((tr.upTo (tr.time i)).state p i).pool s := statep.symm ▸ hw
    have hws := state_pool_slotU sp hpr.localRun.toU (fun _ => voteStart_initial _) hp i s w hw'
    rcases pool_origin hpr.localRun (fun _ => voteStart_initial _) hp i w (hws ▸ hw') with
      ⟨k, _, _, h, _⟩ | ⟨k, _, ℓ, _, _, h, _⟩ <;>
      rw [statep] at h <;> exact h ▸ etime_of_lt_top _
  have hstar : ∀ x ∈ e.readPoint.pool s, e.readPoint.voteStamp x < ETime.of (sp.ts s + 3 * sp.Δ) →
      x ∈ (tr.state p i).pool s ∨ x.val ∈ equivocators {w | w ∈ (tr.state p i).pool s} := by
    intro x hx hxt
    obtain ⟨hx1, hx2⟩ := readPoint_poolU hyr.localRun.toU hy hc' hx
    have hxs := state_pool_slotU sp hyr.localRun.toU (fun _ => voteStart_initial _) hy (j + 1) s x
        hx1
    rcases pool_origin hyr.localRun (fun _ => voteStart_initial _) hy (j + 1) x (hxs ▸ hx1) with
      ⟨k, hk, hsend, hst, hsl⟩ | ⟨k, hk, ℓk, hck, _, _, X, hX, hxX⟩
    · rw [hx2 hxs] at hst
      have htk : tr.time k < sp.ts s + 3 * sp.Δ := etime_of_lt_of.1 (hst ▸ hxt)
      have hsk : sp.ts s ≤ tr.time k :=
        (ts_le_iff_le_slot sp (hr.time_nonneg k) s).2 (by rw [← hxs]; exact_mod_cast hsl)
      obtain ⟨hkt, hsend⟩ := (ACTrace.upTo_sendOrAdmit hm).mp hsend
      have hh := sync_forward hr hsync (hr.antitone hkt hy) hsend hsk
        (by rw [hts]; linarith) hp hcp
        (fun k' hk' hr' => (hrsp k' hk' hr').trans hsk) (by rw [hti, hts]; linarith)
        fun t h₁ h₂ => by
          rw [slot_of_mem sp s (hsk.trans h₁) (by rw [hts]; linarith), hxs]; omega
      rwa [hxs] at hh
    · have hvp := (frame_validPayloadU sp hyr.localRun.toU hy hck X hX).1 x hxX
      obtain ⟨_, hck⟩ := (Trace.upTo_callAt tr).mp hck
      rw [huniq k ℓk (Nat.le_of_lt_succ hk) hck X hX (by omega)] at hxX
      exact Or.inl (mem_voteViewList_fst.1 (hPv ▸ hxX)).1
  -- the proposer has stamped the blocks of its tree
  have hbs : ∀ Hd ∈ ℓp.frame.tree, (tr.state p i).blockStamp Hd.root ≠ ⊤ := by
    intro Hd hHd
    have hh := blockStamp_lt_of_acceptedBeforeU sp hpr.localRun.toU
      (fun _ => voteStart_initial _) hp hcp' hHd
      (T := tr.time i + 1) (by
        rcases frame_acceptedU hpr.localRun.toU hp i hcp' Hd hHd with h | ⟨k, hk, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨k, h, by change tr.time k < tr.time i + 1; linarith [hm hk]⟩)
      (fun k hk hrk => by
        have ht := hrsp k hk ((ACTrace.upTo_restartAt
          (A := goldilocksAC sp FGP)).mp hrk).2
        change tr.time k < tr.time i + 1
        rw [hti, hts]; linarith only [ht, hΔ])
      (Or.inr (by rw [hcall]; simp))
    rw [statep] at hh
    exact (hh.trans (etime_of_lt_top _)).ne
  have hres := fun x hx Hd hHd hHdr hHds =>
    resolutionTime_ne_top hΦp hHd hHdr hHds (hpool x hx).ne (hHdr ▸ hbs Hd hHd)
  refine ⟨fun B _ hBs => opponents_subset_of_merged hΦp hΦy heq hPv hPsup
    (huniq j ℓy le_rfl hc.1) hpool hres hstar hBs, ?_, ?_⟩
  · intro hearly
    obtain ⟨Q, hQ, hQs, hQroot⟩ := cast_proposalU hyr.localRun.toU hy hc' (by rwa [hs])
    have hQP : Q = P := huniq j ℓy le_rfl hc.1 Q hQ (hQs.trans hs)
    subst Q
    exact ⟨P, hP, hPs, hPpay, hQroot⟩
  · intro hdeadline B _ hBs
    have hcount := count_declared_of_syncAt hrun (hr.antitone (le_max_right _ _) hpmax) hy
      ⟨hcp, hcall, d, hpay⟩ hti hc hs ⟨P, hP, hPs, hPpay⟩ hdeadline hsync
    exact opponents_eq_of_merged hΦp hΦy heq hP hPs hPv hPsup
      (huniq j ℓy le_rfl hc.1) hpool hres hstar hcount hBs

/-- Finite service survives retention for validators honest at the horizon. -/
theorem ServiceWindowBefore.upTo
    {H : Time → Set (Fin sp.n)} {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    (hr : Goldilocks.Growing.ACLocalRun (goldilocksAC sp FGP) H U tr)
    {a b d : Time} (h : ServiceWindowBefore H U a b tr) :
    AC.ServiceWindowBefore (H d) U a b (tr.upTo d) := by
  have hm := hr.time_mono
  refine ⟨?_, ?_⟩
  · intro x hx i v hsend hai y hy j ℓ hc hdb hdj
    obtain ⟨hid, hsend⟩ := (ACTrace.upTo_sendOrAdmit hm).mp hsend
    obtain ⟨hjd, hc⟩ := (Trace.upTo_callAt tr).mp hc
    rw [ACTrace.upTo_deadline hm hjd] at hdb hdj
    exact (upTo_messageServedBefore hm hjd).mpr
      (h.message x i v (hr.antitone hid hx) hsend hai y j ℓ
        (hr.antitone hjd hy) hc hdb hdj)
  · intro x hx i B hi hai y hy j ℓ hc hdb hdj hanc
    obtain ⟨hid, hi⟩ := (ACTrace.upTo_acceptAt (A := goldilocksAC sp FGP)).mp hi
    obtain ⟨hjd, hc⟩ := (Trace.upTo_callAt tr).mp hc
    rw [ACTrace.upTo_deadline hm hjd] at hdb hdj
    obtain ⟨k, hk, hacc, ht⟩ := h.relay x i B (hr.antitone hid hx) hi hai y j ℓ
      (hr.antitone hjd hy) hc hdb hdj hanc
    have hkd := (hm hk).trans hjd
    exact ⟨k, hk, (ACTrace.upTo_acceptAt (A := goldilocksAC sp FGP)).mpr ⟨hkd, hacc⟩,
      by rwa [ACTrace.upTo_deadline hm hkd]⟩

theorem view_agree_window_before
    {H : Time → Set (Fin sp.n)} {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    {proposer : Nat → Fin sp.n} (hrun : ACRun proposer tr H U)
    {s : Nat} {p y : Fin sp.n} {i j : Nat}
    {ℓp ℓy : ACLabel (goldilocksAC sp FGP)} {pay : Payload sp.n} {e : Em sp FGP}
    (hp : p ∈ H (max (tr.time i) (tr.time j))) (hy : y ∈ H (tr.time j))
    (hpp : p = proposer (s + 1)) (hprop : ProposalAt tr p i ℓp pay)
    (hti : tr.time i = sp.ts (s + 1 : Nat)) (hc : CastAt tr y j ℓy e) (hes : e.msg.slot = s + 1)
    (hP : ∃ P ∈ ℓy.frame.tree, P.slot = s + 1 ∧ P.acPayload = pay)
    (hdeadline : tr.time j = sp.ts (s + 1 : Nat) + sp.Δ)
    {a b : Time} (hsync : ServiceWindowBefore H U a b tr) (ha : a ≤ sp.ts s) (hb : tr.time i ≤ b)
    (hjb : tr.time j ≤ b)
    (hyp : ∀ Hd ∈ ℓy.frame.tree, Hd.slot ≤ s →
      e.readPoint.blockStamp Hd.root < ETime.of (freeze sp (s + 1)) → Anc U ℓp.frame.F Hd →
        Hd ∈ ℓp.frame.tree)
    (hpy : ∀ x ∈ pay.2, ∀ Hd ∈ ℓp.frame.tree, Hd.root = x.head → Anc U ℓy.frame.F Hd →
      Hd ∈ ℓy.frame.tree) :
    equivocators (View.ofLists pay).votes =
        equivocators (mergedVoteView sp e.readPoint ℓy.frame (s + 1)).votes ∧
      voters (View.ofLists pay).votes =
        voters (mergedVoteView sp e.readPoint ℓy.frame (s + 1)).votes ∧
      ∀ X ∈ ℓp.frame.tree, X ∈ ℓy.frame.tree →
        supporters ℓp.frame (View.ofLists pay) s X =
          supporters ℓy.frame (mergedVoteView sp e.readPoint ℓy.frame (s + 1)) s X := by
  have hr := hrun.localRun
  have hd := hr.time_nonneg j
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hjt : tr.time i ≤ tr.time j := by
    obtain ⟨P, hP, hPs, _⟩ := hP
    have hslot := frame_slot_leU sp (hr.upTo hd).toU hy hc'.1 P hP
    rw [hPs] at hslot
    rw [hti]
    exact (ts_le_iff_le_slot sp hd (s + 1 : Nat)).mpr (by exact_mod_cast hslot)
  have hprop' : ProposalAt (tr.upTo (tr.time j)) p i ℓp pay := by
    obtain ⟨hc, hcall, d, hp⟩ := hprop
    refine ⟨(Trace.upTo_callAt tr).mpr ⟨hjt, hc⟩, hcall, d, ?_⟩
    have hstate : (tr.upTo (tr.time j)).state p i = tr.state p i :=
      Trace.upTo_state tr p fun _ hk => (hr.time_mono hk.le).trans hjt
    simpa only [hstate, Trace.upTo_time] using hp
  exact AC.view_agree_window_before (hrun.upTo hd) (fun _ => AC.voteStart_initial _)
    (hr.antitone (le_max_right _ _) hp) hy
    hpp hprop' hti hc' hes hP (hsync.upTo hr) hdeadline ha hb hjb hyp hpy

theorem view_agree
    {H : Time → Set (Fin sp.n)} {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}
    {proposer : Nat → Fin sp.n} {ini} (hrun : ACRun proposer tr H U ini)
    {s : Nat} {p y : Fin sp.n} {i j : Nat}
    {ℓp ℓy : ACLabel (goldilocksAC sp FGP)} {pay : Payload sp.n} {e : Em sp FGP}
    (hp : p ∈ H (max (tr.time i) (tr.time j))) (hy : y ∈ H (tr.time j))
    (hpp : p = proposer (s + 1)) (hprop : ProposalAt tr p i ℓp pay)
    (hti : tr.time i = sp.ts (s + 1 : Nat)) (hc : CastAt tr y j ℓy e) (hes : e.msg.slot = s + 1)
    (hP : ∃ P ∈ ℓy.frame.tree, P.slot = s + 1 ∧ P.acPayload = pay)
    (hdeadline : tr.time j = sp.ts (s + 1 : Nat) + sp.Δ)
    (hsync : SyncACAt (goldilocksAC sp FGP) H U (sp.ts s) (sp.ts (s + 1 : Nat)) tr)
    (hyp : ∀ Hd ∈ ℓy.frame.tree, Hd.slot ≤ s →
      e.readPoint.blockStamp Hd.root < ETime.of (freeze sp (s + 1)) → Anc U ℓp.frame.F Hd →
        Hd ∈ ℓp.frame.tree)
    (hpy : ∀ x ∈ pay.2, ∀ Hd ∈ ℓp.frame.tree, Hd.root = x.head → Anc U ℓy.frame.F Hd →
      Hd ∈ ℓy.frame.tree) :
    equivocators (View.ofLists pay).votes =
        equivocators (mergedVoteView sp e.readPoint ℓy.frame (s + 1)).votes ∧
      voters (View.ofLists pay).votes =
        voters (mergedVoteView sp e.readPoint ℓy.frame (s + 1)).votes ∧
      ∀ X ∈ ℓp.frame.tree, X ∈ ℓy.frame.tree →
        supporters ℓp.frame (View.ofLists pay) s X =
          supporters ℓy.frame (mergedVoteView sp e.readPoint ℓy.frame (s + 1)) s X := by
  have hr := hrun.localRun
  have hd := hr.time_nonneg j
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hjt : tr.time i ≤ tr.time j := by
    obtain ⟨P, hP, hPs, _⟩ := hP
    have hslot := frame_slot_leU sp (hr.upTo hd).toU hy hc'.1 P hP
    rw [hPs] at hslot
    rw [hti]
    exact (ts_le_iff_le_slot sp hd (s + 1 : Nat)).mpr (by exact_mod_cast hslot)
  have hprop' : ProposalAt (tr.upTo (tr.time j)) p i ℓp pay := by
    obtain ⟨hc, hcall, d, hp⟩ := hprop
    refine ⟨(Trace.upTo_callAt tr).mpr ⟨hjt, hc⟩, hcall, d, ?_⟩
    have hstate : (tr.upTo (tr.time j)).state p i = tr.state p i :=
      Trace.upTo_state tr p fun _ hk => (hr.time_mono hk.le).trans hjt
    simpa only [hstate, Trace.upTo_time] using hp
  have hsync' := syncAC_upTo (d := tr.time j) hr hsync
  exact AC.view_agree (hrun.upTo hd) (hr.antitone (le_max_right _ _) hp) hy
    hpp hprop' hti hc' hes hP hdeadline hsync' hyp hpy

end Consensus.Goldilocks.AC.Growing

end
