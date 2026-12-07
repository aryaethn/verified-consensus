module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Compatible
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Compatible.Later
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.LockWriter
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Next
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected high-origin vote induction

Native AC execution and bounded held geometry supply no-Catch carries.
Domain membership and numerical service bounds stay explicit inputs.
-/

namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- A selected high origin retains the actual raw head at its write. -/
theorem selected_highOrigin_raw_head_at
    {horizon : Time} (G : HeldStoreGeometry horizon tr H)
    (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {g : Time} {x : Fin sp.n} {r l : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x r l O) (hrb : tr.time r ≤ horizon) :
    ∃ ell D CV, tr.projAC.CallAt x r ell ∧ AC.FastLockAt tr.projAC x r l D CV ∧
      Anc (tr.HonestBlocksAt H) O D := by
  obtain ⟨hxz, _, ⟨CV, ell, D, hc, hf, rfl⟩, _⟩ := ho
  have hx := hrun.antitone (le_max_right _ _) hxz
  obtain ⟨ell', hc', hD⟩ := Healing.fastLock_mem hf
  obtain rfl : ell = ell' := Option.some.inj (hc.2.symm.trans hc'.2)
  have hfr := S.frame x r ell hx hrb (Compose.projAC_callAt.mp hc)
  have hok : FrameOK ell.frame := hfr ▸ G.frameOK x r (tr.time r)
    (hrun.time_nonneg r) hrb (fun _ hq => hrun.time_mono hq.le) hx
  refine ⟨ell, D, CV, hc, hf,
    (AC.viableAncestor_anc hok hD).2.mono ?_⟩
  intro W hW
  rw [hfr] at hW
  exact ⟨x, r, tr.time r, hrun.time_nonneg r, fun _ hq => hrun.time_mono hq.le, hx, hW.1⟩

/-- A high origin's descendant cannot be genesis, even in a different honest store. -/
theorem selected_not_genesis_above_origin
    {horizon : Time} (G : HeldStoreGeometry horizon tr H)
    (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (hU : Coherent (tr.HonestBlocksAt H))
    {g : Time} {x z : Fin sp.n} {i j k c : Nat} {t : Time}
    {B W : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x i j B) (hib : tr.time i ≤ horizon)
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (ht : 0 ≤ t) (htb : t ≤ horizon) (hle : ∀ q < k, tr.time q ≤ t) (hz : z ∈ H t)
    (hW : W ∈ (tr.state z k).fg.tree) (hBW : Anc (tr.HonestBlocksAt H) B W) :
    W.root ≠ sp.genesisRoot := by
  intro hg
  have hxz := hrun.antitone (le_max_left _ _) ho.1
  have hgen := G.genesis z k t ht htb hle hz
  have he : W = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload :=
    hU.1 ⟨z, k, t, ht, hle, hz, hW⟩ ⟨z, k, t, ht, hle, hz, hgen.1⟩ hg
  have hh := selected_high_of_ancestor_geometry G S hrun ho hib ht htb hle hz hW hBW
  rw [he] at hh
  have hgroot : (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload).root =
      sp.genesisRoot := rfl
  rw [hgroot, hgen.2.1] at hh
  have hsgen := G.genesis x c (Healing.cutZ sp.toParams g) hz0 hzb hsnap.1 hxz
  have hb := (G.cache x c (Healing.cutZ sp.toParams g) hz0 hzb hsnap.1 hxz).2.2.2.2.1
    _ hsgen.1
  rw [hgroot, hsgen.2.1] at hb
  have hmax : (tr.state x c).fg.hmax ≤ Healing.Growing.HZ tr H g := by
    refine le_csSup (((Set.finite_range fun v => (tr.state v c).fg.hmax).subset ?_).bddAbove)
      ⟨x, hxz, c, hsnap, rfl⟩
    rintro _ ⟨v, _, c', hc', rfl⟩
    obtain rfl := hc'.unique hsnap
    exact ⟨v, rfl⟩
  omega

theorem selected_origin_cutZ_le_label_geometry
    {horizon : Time} (G : HeldStoreGeometry horizon tr H)
    (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    (hpos : 0 < sp.committeeSize)
    {g : Time} {x : Fin sp.n} {i j c : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x i j B) (hib : tr.time i ≤ horizon)
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g)) :
    Healing.cutZ sp.toParams g ≤ sp.ts j := by
  have hx := hrun.antitone (le_max_right _ _) ho.1
  have hxZ := hrun.antitone (le_max_left _ _) ho.1
  obtain ⟨ell, D, CV, hci, hfl, hBD⟩ := selected_highOrigin_raw_head_at G S hrun ho hib
  obtain ⟨v, hv⟩ := Healing.fastLock_counted_nonempty hpos hfl
  obtain ⟨_, _, W, hWU, _, hDW, hacc⟩ :=
    Healing.fastLock_writer (hac.localRun.upTo (hrun.time_nonneg i)) hac.vstart hx
      ((AC.upTo_fastLockAt hrun.time_mono).mpr ⟨le_rfl, hfl⟩) v hv
  have hBW := hBD.trans hDW
  rcases hacc with hg | ⟨q, hacc, hqt⟩
  · obtain ⟨z, d, t, ht, hle, hz, hW⟩ := hWU
    -- Coherence identifies genesis in the bounded origin writer's store.
    have hgen := G.genesis x i (tr.time i) (hrun.time_nonneg i) hib
      (fun q hq => hrun.time_mono hq.le) hx
    have he : W = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload :=
      hac.localRun.coherent.1 ⟨z, d, t, ht, hle, hz, hW⟩
        ⟨x, i, tr.time i, hrun.time_nonneg i, fun q hq => hrun.time_mono hq.le, hx, hgen.1⟩ hg
    exact (selected_not_genesis_above_origin G S hrun hac.localRun.coherent ho hib
      hz0 hzb hsnap (hrun.time_nonneg i) hib (fun q hq => hrun.time_mono hq.le) hx
      (he ▸ hgen.1) hBW hg).elim
  obtain ⟨hqi, ellq, hcq, heq⟩ := ACTrace.upTo_acceptAt.mp hacc
  have hqb : tr.time q ≤ horizon := hqi.trans hib
  have hxq := hrun.antitone hqi hx
  have hfr := S.frame x q ellq hxq hqb (Compose.projAC_callAt.mp hcq)
  have hcq' := (Trace.upTo_callAt tr.projAC).mpr (And.intro le_rfl hcq)
  have hWf := (AC.accept_new sp (hac.localRun.upTo (hrun.time_nonneg q)) hxq
    ⟨ellq, hcq', heq⟩).1 ellq hcq'
  have hWq : W ∈ (tr.state x q).fg.tree := by
    rw [hfr] at hWf
    exact hWf.1
  have hh := selected_high_of_ancestor_geometry G S hrun ho hib
    (hrun.time_nonneg q) hqb (fun d hd => hrun.time_mono hd.le) hxq hWq hBW
  have hck := selected_snapshot_lt_of_high_geometry G hrun.time_mono hz0 hzb hsnap hxZ hWq hh
  have hqt' : tr.time q < sp.ts j + 2 * sp.Δ := hqt
  rw [Healing.cutZ_eq] at hck ⊢
  refine (AC.ts_le_iff sp).2 ?_
  by_contra hn
  have hn' := (AC.ts_le_iff sp).2
    (show (j : Int) + 1 ≤ ((sp.slot (AC.gbar g) + 3 : Nat) : Int) by omega)
  simp only [AC.ACParams.ts] at hn' hck hqt'
  linarith [sp.toParams.hΔ]

theorem selected_origins_compatible_before_geometry
    {horizon : Time} (G : HeldStoreGeometry horizon tr H)
    (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    {g : Time} {k : Nat}
    (hcount : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
      tr.time i ≤ horizon →
      2 * (K.committee j ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hcountEnd : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
      tr.time i ≤ horizon →
      2 * (K.committee j ∩ (H horizon)ᶜ).ncard < sp.committeeSize)
    (hsync : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
      tr.time i ≤ horizon → SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
        (tr.HonestBlocksAt H) (sp.ts j) (sp.ts (j + 1 : Nat) + sp.Δ) tr.projAC)
    (hvote : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
      tr.time i ≤ horizon → ∀ z c e, c < k → z ∈ H (tr.time c) →
        tr.time c ≤ horizon → AC.VoteAt tr.projAC z c e → j < e.msg.slot →
          AC.VoteExtends (tr.HonestBlocksAt H) e.msg B)
    {x z : Fin sp.n} {i j r l : Nat} {B O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x i j B) (hib : tr.time i ≤ horizon)
    (hact : i < k ∨ ∀ c, tr.time c < sp.ts (j + 1 : Nat) → c < k)
    (hO : Healing.Growing.HighOrigin tr H g z r l O) (hrb : tr.time r ≤ horizon)
    (hrk : r < k) : Compatible (tr.HonestBlocksAt H) B O := by
  have hr := hac.localRun
  have hU := hr.coherent
  have hPK := fun t => AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hK.hP t
  have hx := hrun.antitone (le_max_right _ _) ho.1
  have hz := hrun.antitone (le_max_right _ _) hO.1
  obtain ⟨_, D, CV, _, hfl, hBD⟩ := selected_highOrigin_raw_head_at G S hrun ho hib
  obtain ⟨_, D', CV', _, hfl', hOD⟩ := selected_highOrigin_raw_head_at G S hrun hO hrb
  rcases lt_trichotomy l j with hlt | rfl | hgt
  · have hDO := AC.fastLock_compatible_of_votes (hac.upTo (hrun.time_nonneg i)) K
      (hPK _) hx (Nat.lt_succ_self i)
      ((AC.upTo_fastLockAt hrun.time_mono).mpr ⟨le_rfl, hfl⟩)
      (hcount x i j B ho hib) (B := O) ?_
    · by_contra hn
      exact AC.not_compatible_of_anc hU hBD (fun h => hn h.symm) hDO.symm
    · intro v hv c hci e hve hs
      obtain ⟨hct, hve⟩ := AC.upTo_voteAt.mp hve
      have hv := hrun.antitone hct hv
      have hck : c < k := by
        rcases hact with hi | ht
        · omega
        · apply ht c
          obtain ⟨ellv, hcast⟩ := hve
          have hslot := (AC.castAt_specU (hac.upTo (hrun.time_nonneg c)).localRun.toU hv
            (AC.upTo_castAt.mpr ⟨le_rfl, hcast⟩)).2.1
          change e.msg.slot = sp.slot (tr.time c) at hslot
          by_contra hn
          have := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg c) (j + 1 : Nat)).mp
            (not_lt.mp hn)
          omega
      exact hvote z r l O hO hrb v c e hck hv
        ((hrun.time_mono (by omega)).trans hib) hve (by omega)
  · rcases AC.Growing.fastLock_same_slot hac K hPK hK.hsize hx hfl hz hfl'
        (hsync x i l B ho hib) (d := horizon) (fun _ => hib) hrb
        (hcountEnd x i l B ho hib) with h | h
    · exact AC.anc_total hU (hBD.trans h) hOD
    · exact AC.anc_total hU hBD (hOD.trans h)
  · have hDB := AC.fastLock_compatible_of_votes (hac.upTo (hrun.time_nonneg r)) K
      (hPK _) hz (Nat.lt_succ_self r)
      ((AC.upTo_fastLockAt hrun.time_mono).mpr ⟨le_rfl, hfl'⟩)
      (hcount z r l O hO hrb) (B := B) ?_
    · by_contra hn
      exact AC.not_compatible_of_anc hU hOD hn hDB.symm
    · intro v hv c hcr e hve hs
      obtain ⟨hct, hve⟩ := AC.upTo_voteAt.mp hve
      have hv := hrun.antitone hct hv
      exact hvote x i j B ho hib v c e (by omega) hv
        ((hrun.time_mono (by omega)).trans hrb) hve (by omega)

theorem selected_carry_of_post_gst_senders
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {g : Time} {s : Nat} (hgs : g ≤ sp.ts s)
    (hsync : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g (sp.ts s + 2 * sp.Δ) tr.projAC)
    {y : Fin sp.n} {i : Nat} {ell : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = s + 1)
    {CV : Set (AC.Vote sp.n)}
    (hW : ∀ v ∈ CV, v.slot = s ∧
      (∃ w k, w ∈ H (tr.time k) ∧ tr.projAC.SendOrAdmit w k v ∧ sp.ts s ≤ tr.time k ∧
        tr.time k < sp.ts s + 2 * sp.Δ) ∧
      ∃ W : AC.Blk sp.n (List (FG.Att sp.n)), W.root = v.head ∧
        Anc (tr.HonestBlocksAt H) ell.frame.F W ∧
        ∃ w k, w ∈ H (tr.time k) ∧ tr.projAC.AcceptAt w k W ∧
          g ≤ tr.time k ∧ tr.time k < sp.ts s + 2 * sp.Δ) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV := by
  have hm := hrun.time_mono
  have hr := hac.localRun.upTo (hrun.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hcarry := Compose.Growing.carryAt_of_delivered hr hac.vstart hy hc'
      hs (CV := CV) fun v hv => by
    obtain ⟨hvs, ⟨w, k, hw, hsend, hk1, hk2⟩, W, hWr, hFW,
      w', kw, hw', hacc, hgk, hkwt⟩ := hW v hv
    refine ⟨hvs, ⟨tr.time k, hk1, hk2, fun hdl => ?_⟩, W, hWr,
      Or.inl ⟨tr.time kw, hkwt, fun hdl => ?_⟩⟩
    · rw [ACTrace.upTo_deadline (tr := tr.projAC) (d := tr.time i) hm le_rfl] at hdl
      obtain ⟨k', hk', hk1', ⟨ell', hcall, hm'⟩, hk2'⟩ := hsync.1 w k v hw hsend
        (hgs.trans hk1) hk2.le y i ell hy hc.1 hdl
      exact (AC.messageServedBefore_iff _ _ _ _).mpr (Or.inl ⟨k', hk', hk1',
        ⟨ell', (Trace.upTo_callAt _).mpr ⟨hm hk', hcall⟩, hm'⟩,
        by rw [ACTrace.upTo_deadline (tr := tr.projAC) (d := tr.time i) hm (hm hk')]
           exact hk2'⟩)
    · rw [ACTrace.upTo_deadline (tr := tr.projAC) (d := tr.time i) hm le_rfl] at hdl
      obtain ⟨ky, hky, ⟨ella, hca, hcall⟩, hkyt⟩ := hsync.2 w' kw W hw' hacc hgk hkwt.le
        y i ell hy hc.1 hdl hFW
      exact ⟨ky, hky, ⟨ella, (Trace.upTo_callAt _).mpr ⟨hm hky, hca⟩, hcall⟩,
        by rw [ACTrace.upTo_deadline (tr := tr.projAC) (d := tr.time i) hm (hm hky)]
           exact hkyt⟩
  refine ⟨hcarry.awake.1, hcarry.joined, fun v hv => ?_, hcarry.holds⟩
  obtain ⟨W, hW, hWr, hacc⟩ := hcarry.heads v hv
  refine ⟨W, hW, hWr, fun X hX => ?_⟩
  exact (hacc X hX).imp_right
    fun ⟨k, hk, hkt⟩ => ⟨k, (ACTrace.upTo_acceptAt.mp hk).2, hkt⟩

theorem selected_gst_le_acceptance_above_origin
    {horizon : Time} (G : HeldStoreGeometry horizon tr H)
    (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {g : Time} {x w : Fin sp.n} {i j q c : Nat}
    {B W : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x i j B) (hib : tr.time i ≤ horizon)
    (hqb : tr.time q ≤ horizon)
    (hw : w ∈ H (max (tr.time q) (Healing.cutZ sp.toParams g)))
    (hacc : tr.projAC.AcceptAt w q W) (hBW : Anc (tr.HonestBlocksAt H) B W)
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g)) : g ≤ tr.time q := by
  have hwq := hrun.antitone (le_max_left _ _) hw
  obtain ⟨ell, hc, he⟩ := hacc
  have hc' := (Trace.upTo_callAt tr.projAC).mpr (And.intro le_rfl hc)
  have hWf := (AC.accept_new sp (hac.localRun.upTo (hrun.time_nonneg q)) hwq
    ⟨ell, hc', he⟩).1 ell hc'
  have hfr := S.frame w q ell hwq hqb (Compose.projAC_callAt.mp hc)
  have hWq : W ∈ (tr.state w q).fg.tree := by
    rw [hfr] at hWf
    exact hWf.1
  have hh := selected_high_of_ancestor_geometry G S hrun ho hib (hrun.time_nonneg q)
    hqb (fun d hd => hrun.time_mono hd.le) hwq hWq hBW
  have hz : w ∈ H (Healing.cutZ sp.toParams g) := hrun.antitone (le_max_right _ _) hw
  have hcut := selected_snapshot_lt_of_high_geometry G hrun.time_mono hz0 hzb hsnap hz hWq hh
  linarith [Healing.lt_cutZ sp g, AC.le_gbar g, sp.toParams.hΔ]

theorem selected_first_carry_above_origin
    {horizon : Time} (G : HeldStoreGeometry horizon tr H)
    (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    (hpos : 0 < sp.committeeSize)
    {g : Time} {x y : Fin sp.n} {i j k c : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (ho : Healing.Growing.HighOrigin tr H g x i j B) (hib : tr.time i ≤ horizon)
    (hfl : Compose.StoredFastLockAt tr x i j B CV)
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (hsync : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g (sp.ts j + 2 * sp.Δ) tr.projAC)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time k)) (hc : AC.CastAt tr.projAC y k ell e)
    (hs : e.msg.slot = j + 1) (hF : Anc (tr.HonestBlocksAt H) ell.frame.F B) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y k e j CV := by
  have hx := hrun.antitone (le_max_right _ _) ho.1
  have hxZ := hrun.antitone (le_max_left _ _) ho.1
  have hcut := selected_origin_cutZ_le_label_geometry G S hrun hac hpos ho hib hz0 hzb hsnap
  have hgj : g ≤ sp.ts j := by
    linarith [Healing.lt_cutZ sp g, AC.le_gbar g, sp.toParams.hΔ]
  obtain ⟨ellw, D, hcw, hflD, rfl⟩ := hfl
  have hfr := S.frame x i ellw hx hib (Compose.projAC_callAt.mp hcw)
  have hsub : ellw.frame.tree ⊆ tr.HonestBlocksAt H := by
    intro W hW
    rw [hfr] at hW
    exact ⟨x, i, tr.time i, hrun.time_nonneg i, fun q hq => hrun.time_mono hq.le, hx, hW.1⟩
  have hBD := (AC.anc_viableAncestor ellw.frame D).mono hsub
  refine selected_carry_of_post_gst_senders hrun hac hgj hsync hy hc hs ?_
  intro v hv
  obtain ⟨hvs, ⟨q, hsend, hq1, hq2⟩, W, hWU, hWr, hDW, hacc⟩ :=
    Healing.fastLock_writer (hac.localRun.upTo (hrun.time_nonneg i)) hac.vstart hx
      ((AC.upTo_fastLockAt hrun.time_mono).mpr ⟨le_rfl, hflD⟩) v hv
  obtain ⟨hqi, hsend⟩ := (ACTrace.upTo_sendOrAdmit hrun.time_mono).mp hsend
  have hBW := hBD.trans hDW
  refine ⟨hvs, ⟨x, q, hrun.antitone hqi hx, hsend, hq1, hq2⟩, W, hWr, hF.trans hBW, ?_⟩
  rcases hacc with hg | ⟨q, hacc, hqt⟩
  · have hgen := G.genesis x i (tr.time i) (hrun.time_nonneg i) hib
      (fun q hq => hrun.time_mono hq.le) hx
    have he : W = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload :=
      hac.localRun.coherent.1 hWU
        ⟨x, i, tr.time i, hrun.time_nonneg i, fun q hq => hrun.time_mono hq.le, hx, hgen.1⟩ hg
    exact (selected_not_genesis_above_origin G S hrun hac.localRun.coherent ho hib
      hz0 hzb hsnap (hrun.time_nonneg i) hib (fun q hq => hrun.time_mono hq.le) hx
      (he ▸ hgen.1) hBW hg).elim
  obtain ⟨hqi, hacc⟩ := ACTrace.upTo_acceptAt.mp hacc
  have hxq := hrun.antitone hqi hx
  change x ∈ H (tr.time q) at hxq
  have hxmax : x ∈ H (max (tr.time q) (Healing.cutZ sp.toParams g)) := by
    rcases le_total (tr.time q) (Healing.cutZ sp.toParams g) with h | h
    · simpa only [max_eq_right h] using hxZ
    · simpa only [max_eq_left h] using hxq
  exact ⟨x, q, hxq, hacc, selected_gst_le_acceptance_above_origin G S hrun hac ho hib
    (hqi.trans hib) hxmax hacc hBW hz0 hzb hsnap, hqt⟩

theorem selected_later_carry_above_origin
    {horizon : Time} (G : HeldStoreGeometry horizon tr H)
    (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    (hpos : 0 < sp.committeeSize)
    {g : Time} {x y : Fin sp.n} {i j k c m : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x i j B) (hib : tr.time i ≤ horizon)
    (hkb : tr.time k ≤ horizon)
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    (hsync : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g (sp.ts m + 2 * sp.Δ) tr.projAC)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time k)) (hc : AC.CastAt tr.projAC y k ell e)
    (hs : e.msg.slot = m + 1) (hjm : j < m)
    (hF : Anc (tr.HonestBlocksAt H) ell.frame.F B)
    (hprior : ∀ z q e', q < k → z ∈ H (tr.time q) →
      AC.VoteAt tr.projAC z q e' → e'.msg.slot = m →
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y k e m
      {v | ∃ z q e', Compose.Growing.HVoteAt tr H z q e' ∧ e'.msg = v ∧ v.slot = m} := by
  have hm := hrun.time_mono
  have hU := hac.localRun.coherent
  have hΔ := sp.toParams.hΔ
  have hZj := selected_origin_cutZ_le_label_geometry G S hrun hac hpos ho hib hz0 hzb hsnap
  have hjm' := (AC.ts_le_iff sp).mpr (show (j : Int) ≤ m by omega)
  have hgm : g ≤ sp.ts m := by
    linarith [Healing.lt_cutZ sp g, AC.le_gbar g]
  have hrk := hac.localRun.upTo (hrun.time_nonneg k)
  have hck := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have hyk := (AC.castAt_specU hrk.toU hy hck).2.1
  change e.msg.slot = sp.slot (tr.time k) at hyk
  refine selected_carry_of_post_gst_senders hrun hac hgm hsync hy hc hs ?_
  rintro v ⟨z, q, e', hzv, rfl, hvs⟩
  obtain ⟨hzq, ellq, hcq, he'⟩ := Compose.Growing.hVoteAt_iff.mp hzv
  have hrq := hac.localRun.upTo (hrun.time_nonneg q)
  have hcq' : AC.CastAt (tr.projAC.upTo (tr.time q)) z q ellq e' :=
    ⟨(Trace.upTo_callAt _).mpr ⟨le_rfl, hcq⟩, he'⟩
  have hzs := (AC.castAt_specU hrq.toU hzq hcq').2.1
  change e'.msg.slot = sp.slot (tr.time q) at hzs
  change e'.msg.slot = m at hvs
  have hqk : q < k := by
    by_contra hn
    have := AC.slot_mono sp (hrun.time_nonneg k) (hm (not_lt.mp hn))
    omega
  obtain ⟨W, hWU, hWr, hBW⟩ := hprior z q e' hqk hzq ⟨ellq, hcq, he'⟩ hvs
  obtain ⟨⟨D, hD, hDr, _⟩, hqt⟩ := Compose.cast_head_fcRoot hrq hac.vstart hzq hcq'
  have hDU := (AC.frameIn_of_callAt hrq hzq hcq'.1).2 hD
  obtain rfl : D = W := hU.1 hDU hWU (hDr.trans hWr.symm)
  change tr.time q ≤ sp.ts e'.msg.slot + sp.Δ at hqt
  rw [hvs] at hqt
  have hqt' : tr.time q < sp.ts m + 2 * sp.Δ := by linarith
  have hmq : sp.ts m ≤ tr.time q :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg q) m).mpr (by omega)
  refine ⟨hvs, ⟨z, q, hzq, ⟨ellq, hcq, Or.inl ⟨e', he', rfl⟩⟩, hmq, hqt'⟩,
    D, hDr, hF.trans hBW, ?_⟩
  have hZq : Healing.cutZ sp.toParams g ≤ tr.time q := hZj.trans (hjm'.trans hmq)
  have hcq'' := (Trace.upTo_callAt tr.projAC).mpr (And.intro le_rfl hcq)
  rcases Compose.frame_anc_acceptedU hrq.toU hzq q ellq hcq'' D hD D .refl with hg |
      ⟨d, hdq, hacc⟩
  · have hfr := S.frame z q ellq hzq ((hm hqk.le).trans hkb) (Compose.projAC_callAt.mp hcq)
    have hDs : D ∈ (tr.state z q).fg.tree := by
      rw [hfr] at hD
      exact hD.1
    exact (selected_not_genesis_above_origin G S hrun hU ho hib hz0 hzb hsnap
      (hrun.time_nonneg q) ((hm hqk.le).trans hkb) (fun d hd => hm hd.le) hzq hDs hBW hg).elim
  obtain ⟨_, hacc⟩ := ACTrace.upTo_acceptAt.mp hacc
  have hdt : tr.time d ≤ tr.time q := hm hdq
  have hzmax : z ∈ H (max (tr.time d) (Healing.cutZ sp.toParams g)) :=
    hrun.antitone (max_le hdt hZq) hzq
  exact ⟨z, d, hrun.antitone hdt hzq, hacc,
    selected_gst_le_acceptance_above_origin G S hrun hac ho hib
      (hdt.trans ((hm hqk.le).trans hkb)) hzmax hacc hBW hz0 hzb hsnap,
    hdt.trans_lt hqt'⟩

theorem selected_committeeTAt
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K) :
    AC.CommitteeTAt K tr.projAC H := by
  intro y i ell e hy hc m v hv
  have hr := hac.upTo (hrun.time_nonneg i)
  have hb : ∀ k < i + 1, tr.time k ≤ tr.time i := fun k hk =>
    hrun.time_mono (Nat.lt_succ_iff.mp hk)
  have hcU := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hpool : ∀ k, ∀ w ∈ e.readPoint.pool k, w.slot = k := fun k w hw =>
    AC.state_pool_slotU _ hr.localRun.toU hr.vstart hy (i + 1) k w
      (AC.readPoint_poolU hr.localRun.toU hy hcU hw).1
  have hmem : ∀ w ∈ e.readPoint.pool v.slot, w.val = v.val → v.val ∈ K.committee v.slot := by
    intro w hw hwv
    have hp := (AC.readPoint_poolU hr.localRun.toU hy hcU hw).1
    rw [Trace.upTo_state tr.projAC y hb] at hp
    exact hwv ▸ hK.hP.1 (tr.time i) y hy (i + 1) hb _ w hp
  rcases AC.merged_declared_backing_at_vote_slot hpool hv with h | ⟨w, hw, _, _, _, hwv, _⟩
  · exact hmem v h rfl
  · exact hmem w hw hwv

theorem selected_high_vote_extends_of_domain
    {horizon : Time} (G : HeldStoreGeometry horizon tr H)
    (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    (hpos : 0 < sp.committeeSize)
    {g : Time} {x y : Fin sp.n} {i j k c : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x i j B) (hib : tr.time i ≤ horizon)
    (hkb : tr.time k ≤ horizon)
    (hz0 : 0 ≤ Healing.cutZ sp.toParams g) (hzb : Healing.cutZ sp.toParams g ≤ horizon)
    (hsnap : Healing.FirstCutAfter tr c (Healing.cutZ sp.toParams g))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hsync : ∀ m, j ≤ m → m < e.msg.slot →
      SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H (tr.HonestBlocksAt H)
        g (sp.ts m + 2 * sp.Δ) tr.projAC)
    (hfirstSync : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) (sp.ts j) (tr.time k) tr.projAC)
    (hfault : ∀ m, j ≤ m → m < e.msg.slot →
      AC.FaultBoundK K m tr.projAC (H (tr.time k)) (tr.time k))
    (hcount : 2 * (K.committee e.msg.slot ∩ (H (tr.time k))ᶜ).ncard < sp.committeeSize)
    (hhalf : ∀ m, j < m → e.msg.slot = m + 1 →
      sp.committeeSize ≤ 2 * {z | z ∈ H (tr.time k) ∧ ∃ q e', z ∈ H (tr.time q) ∧
        AC.VoteAt tr.projAC z q e' ∧ e'.msg.slot = m}.ncard)
    (hy : y ∈ H (tr.time k)) (hc : AC.CastAt tr.projAC y k ell e) (hj : j < e.msg.slot)
    (hvi : Anc (tr.HonestBlocksAt H) B ell.frame.F ∨
      B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot))
    (hprior : ∀ z q e', q < k → z ∈ H (tr.time q) → AC.VoteAt tr.projAC z q e' →
      j < e'.msg.slot → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  have hrk := hac.localRun.upTo (hrun.time_nonneg k)
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt hrk hy hc'.1
  obtain ⟨⟨D, hD, hDr, hFD⟩, _⟩ := Compose.cast_head_fcRoot hrk hac.vstart hy hc'
  rcases hvi with hBF | hvi
  · exact ⟨D, hPhiU hD, hDr, hBF.trans (hFD.mono hPhiU)⟩
  have hF := (hPhi.rooted.2 B hvi.1.1).mono hPhiU
  have hPK := fun t => AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hK.hP t
  have hTK := selected_committeeTAt hrun hac hK
  have htime : tr.projAC.time = tr.time := rfl
  have he : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) k e.msg.slot B := by
    intro z q hq hz e' hv hs
    exact hprior z q e' hq hz hv (by omega)
  by_cases hs : e.msg.slot = j + 1
  · obtain ⟨CV, ellx, D, hcx, hfl, hBD⟩ := ho.2.2.1
    have hfr := S.frame x i ellx (hrun.antitone (le_max_right _ _) ho.1) hib
      (Compose.projAC_callAt.mp hcx)
    have hsub : ellx.frame.tree ⊆ tr.HonestBlocksAt H := by
      intro W hW
      rw [hfr] at hW
      exact ⟨x, i, tr.time i, hrun.time_nonneg i, fun q hq => hrun.time_mono hq.le,
        hrun.antitone (le_max_right _ _) ho.1, hW.1⟩
    have hBD' : Anc (tr.HonestBlocksAt H) B D := by
      rw [hBD]
      exact (AC.anc_viableAncestor ellx.frame D).mono hsub
    exact AC.Growing.first_transfer_stored hac K hPK
      (AC.CommitteeTAt.upTo hrun.antitone hTK) hK.hsize
      (hrun.antitone (le_max_right _ _) ho.1) hfl hBD' hy hc hs hfirstSync
      (selected_first_carry_above_origin G S hrun hac hpos ho hib
        ⟨ellx, D, hcx, hfl, hBD⟩ hz0 hzb hsnap (hsync j le_rfl (by omega)) hy hc hs hF)
      (hfault j le_rfl hj) (by simpa only [htime, hs] using hcount)
      (Or.inl (by simpa only [← hs] using hvi)) (by simpa only [hs] using he)
  · obtain ⟨m, hm⟩ : ∃ m, e.msg.slot = m + 1 := ⟨e.msg.slot - 1, by omega⟩
    have hjm : j < m := by omega
    refine AC.Growing.next_transfer_from hac K hK.hP hTK hK.hsize hy hc hm ?_
      (hhalf m hjm hm) ?_ (hfault m hjm.le (by omega))
      (by simpa only [htime, hm] using hcount) (Or.inl (by simpa only [← hm] using hvi))
      (by simpa only [hm] using he)
    · intro z q e' hz hv hs'
      obtain ⟨ell', hcq⟩ := hv
      have hzs := (AC.castAt_specU (hac.localRun.upTo (hrun.time_nonneg q)).toU hz
        (AC.upTo_castAt.mpr ⟨le_rfl, hcq⟩)).2.1
      have hys := (AC.castAt_specU hrk.toU hy hc').2.1
      change e'.msg.slot = sp.slot (tr.time q) at hzs
      change e.msg.slot = sp.slot (tr.time k) at hys
      have hqk : q < k := by
        by_contra hn
        have := AC.slot_mono sp (hrun.time_nonneg k) (hrun.time_mono (not_lt.mp hn))
        omega
      exact hprior z q e' hqk hz ⟨ell', hcq⟩ (by omega)
    · have hcarry := selected_later_carry_above_origin G S hrun hac hpos ho hib hkb
        hz0 hzb hsnap (hsync m hjm.le (by omega)) hy hc hm hjm hF
        (fun z q e' hq hz hv hs => hprior z q e' hq hz hv (by omega))
      simpa only [htime, Compose.Growing.hVoteAt_iff, and_assoc] using hcarry

theorem selected_high_origin_votes_of_domain
    {horizon : Time} (G : HeldStoreGeometry horizon tr H)
    (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    (hpos : 0 < sp.committeeSize)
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
    (hdomain : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
      tr.time i ≤ horizon → ∀ y k ell e, y ∈ H (tr.time k) →
      AC.CastAt tr.projAC y k ell e → tr.time k ≤ horizon → j < e.msg.slot →
      (∀ z d n O, d < k → Healing.Growing.HighOrigin tr H g z d n O →
        Compatible (tr.HonestBlocksAt H) B O) →
      (∀ z d n O, d < k → Healing.Growing.HighOrigin tr H g z d n O →
        ∀ z' d' n' O', d' < k → Healing.Growing.HighOrigin tr H g z' d' n' O' →
          Compatible (tr.HonestBlocksAt H) O O') →
      Anc (tr.HonestBlocksAt H) B ell.frame.F ∨
        B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot)) :
    ∀ k, tr.time k ≤ horizon → ∀ x i j B,
      Healing.Growing.HighOrigin tr H g x i j B → tr.time i ≤ horizon →
      ∀ y ell e, y ∈ H (tr.time k) → AC.CastAt tr.projAC y k ell e → j < e.msg.slot →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hkb x i j B ho hib y ell e hy hc hj
    have prior : ∀ x i j B, Healing.Growing.HighOrigin tr H g x i j B →
        tr.time i ≤ horizon → ∀ z d e', d < k → z ∈ H (tr.time d) →
          tr.time d ≤ horizon → AC.VoteAt tr.projAC z d e' → j < e'.msg.slot →
            AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B := by
      rintro x i j B ho hib z d e' hdk hz hdb ⟨ell', hc'⟩ hj'
      exact ih d hdk hdb x i j B ho hib z ell' e' hz hc' hj'
    have hslot := (AC.castAt_specU (hac.localRun.upTo (hrun.time_nonneg k)).toU hy
      (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1
    change e.msg.slot = sp.slot (tr.time k) at hslot
    have hts : sp.ts e.msg.slot ≤ tr.time k :=
      (AC.ts_le_iff_le_slot sp (hrun.time_nonneg k) _).mpr (by omega)
    have hact : sp.ts (j + 1 : Nat) ≤ tr.time k :=
      ((AC.ts_le_iff sp).mpr (by omega)).trans hts
    have compare : ∀ z d n O, d < k → Healing.Growing.HighOrigin tr H g z d n O →
        Compatible (tr.HonestBlocksAt H) B O := by
      intro z d n O hdk hO
      exact selected_origins_compatible_before_geometry G S hrun hac hK hcount hcountEnd
        horiginSync prior ho hib
        (Or.inr fun q hqt => not_le.mp fun hkq =>
          (not_lt_of_ge (hact.trans (hrun.time_mono hkq))) hqt)
        hO ((hrun.time_mono hdk.le).trans hkb) hdk
    have pair : ∀ z d n O, d < k → Healing.Growing.HighOrigin tr H g z d n O →
        ∀ z' d' n' O', d' < k → Healing.Growing.HighOrigin tr H g z' d' n' O' →
          Compatible (tr.HonestBlocksAt H) O O' := by
      intro z d n O hdk hO z' d' n' O' hdk' hO'
      exact selected_origins_compatible_before_geometry G S hrun hac hK hcount hcountEnd
        horiginSync prior hO ((hrun.time_mono hdk.le).trans hkb) (Or.inl hdk)
        hO' ((hrun.time_mono hdk'.le).trans hkb) hdk'
    obtain ⟨hsync, hfirst, hfault, hcount', hhalf⟩ :=
      htransfer x i j B ho hib y k ell e hy hc hkb hj
    exact selected_high_vote_extends_of_domain G S hrun hac hK hpos ho hib hkb hz0 hzb hsnap
      hsync hfirst hfault hcount' hhalf hy hc hj
      (hdomain x i j B ho hib y k ell e hy hc hkb hj compare pair)
      (fun z d e' hdk hz hv hj' => prior x i j B ho hib z d e' hdk hz
        ((hrun.time_mono hdk.le).trans hkb) hv hj')

end Consensus.Goldilocks.Generic

end
