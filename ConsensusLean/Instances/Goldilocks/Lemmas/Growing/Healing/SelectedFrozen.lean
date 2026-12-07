module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
public import ConsensusLean.Lemmas.Tactic.Linarith

/-!
# Selected high-origin heads in frozen voter trees

The exact intermediate synchrony input is
`SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
  (tr.HonestBlocksAt H) g horizon tr.projAC`.
Native composition must discharge this input with `nativeACTrace_syncACAt`;
it is not an additional premise of a dynasty row endpoint.
-/

public section

namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {horizon : Time} {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- A timely relayed ancestor is present before the later cast's tree freeze. -/
theorem selected_relay_mem_voterBlockTree_at
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : Growing.ACLocalRun (goldilocksNode sp) H (tr.HonestBlocksAt H) tr.projAC acIni)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (acIni y))
    {y : Fin sp.n} {kw i s : Nat} {W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hkwt : tr.time kw < sp.ts s + 2 * sp.Δ)
    (hy : y ∈ H (tr.time i)) {ell : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ell e)
    (hs : s + 1 ≤ e.msg.slot) (hF : Anc (tr.HonestBlocksAt H) ell.frame.F W)
    (hrelay : tr.projAC.deadline y i (tr.time kw) ≤ tr.time i →
      ∃ k ≤ i, tr.projAC.AcceptAt y k W ∧
        tr.time k < tr.projAC.deadline y k (tr.time kw)) :
    W ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot := by
  have hm := hrun.time_mono
  have hr := hac.upTo (hrun.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨_, hys, hyj, _⟩ := AC.castAt_specU hr.toU hy hc'
  change e.msg.slot = sp.slot (tr.time i) at hys
  have hslot : sp.ts ((e.msg.slot : Int) - 1) + 4 * sp.Δ = sp.ts e.msg.slot := by
    simp only [AC.ACParams.ts]; ring
  have hti : sp.ts e.msg.slot ≤ tr.time i :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).2 (by rw [hys])
  have hsm : sp.ts s ≤ sp.ts ((e.msg.slot : Int) - 1) :=
    (AC.ts_le_iff sp).2 (by omega)
  have hrsy : ∀ k ≤ i, tr.projAC.RestartAt y k →
      tr.time k ≤ sp.ts ((e.msg.slot : Int) - 1) := by
    have hj' : AC.joined sp ((tr.projAC.upTo (tr.time i)).post i) (tr.time i) := by
      unfold AC.joined
      rw [AC.restartTime_of_castAtU hr.toU hy hc']
      exact hyj
    intro k hk hrk
    have := ((AC.joined_awakeU sp) _ _ _ _ hr.toU y hy i ell hc'.1 hj').2 k hk
      (ACTrace.upTo_restartAt.mpr ⟨hm hk, hrk⟩)
    change tr.time k ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) at this
    rwa [← hys] at this
  have hdl : ∀ k ≤ i, tr.projAC.deadline y k (tr.time kw) <
      sp.ts ((e.msg.slot : Int) - 1) + 3 * sp.Δ := by
    intro k hk
    have h₁ := Compose.ac_deadline_le_of_restarts
      (fun k' hk' hr' => hrsy k' (hk'.trans hk) hr') (tr.time kw)
    have h₂ := max_lt (show tr.time kw < sp.ts ((e.msg.slot : Int) - 1) + 2 * sp.Δ by
        linarith only [hkwt, hsm])
      (show sp.ts ((e.msg.slot : Int) - 1) < sp.ts ((e.msg.slot : Int) - 1) + 2 * sp.Δ by
        linarith only [hΔ])
    change tr.projAC.deadline y k (tr.time kw) ≤
      max (tr.time kw) (sp.ts ((e.msg.slot : Int) - 1)) + sp.Δ at h₁
    linarith only [h₂, h₁]
  obtain ⟨ky, hky, hacc, hkyt⟩ := hrelay
    (by linarith only [hΔ, hslot, hti, hdl i le_rfl])
  have hkyt' : tr.time ky < AC.freeze sp e.msg.slot := by
    have := hdl ky hky
    unfold AC.freeze
    linarith only [hkyt, this]
  have hfz : AC.freeze sp e.msg.slot ≤ tr.time i := by
    unfold AC.freeze
    linarith only [hΔ, hslot, hti]
  have hacc' := ACTrace.upTo_acceptAt.mpr (And.intro (hm hky) hacc)
  have hWt := AC.mem_tree_of_acceptAtU sp hr.toU hy hacc' hky hc'.1 hF
  have hbs := AC.blockStamp_lt_of_acceptedBeforeU sp hr.toU hini hy hc'.1 hWt
    (Or.inr ⟨ky, hacc', hkyt'⟩)
    (fun k hk hrk => lt_of_le_of_lt (hrsy k hk (ACTrace.upTo_restartAt.mp hrk).2)
      (by unfold AC.freeze; linarith only [hΔ])) (Or.inl hfz)
  have hne : ∀ B, ell.call = .block B → W.root ≠ B.root := by
    intro B hcall hB
    have hB' := (AC.accept_new sp hr hy ⟨ell, hc'.1, hcall⟩).1 ell hc'.1
    obtain rfl : B = W := hr.coherent.1 ((AC.frameIn_of_callAt hr hy hc'.1).2 hB')
      ((AC.frameIn_of_callAt hr hy hc'.1).2 hWt) hB.symm
    have heq := AC.accept_uniqueU sp hr.toU hy hacc' ⟨ell, hc'.1, hcall⟩
    rw [heq] at hkyt'
    linarith only [hkyt', hfz]
  refine ⟨hWt, Or.inl ?_⟩
  rw [AC.readPoint_blockStampU hr.toU hy hc' hne]
  exact hbs

/-- Native fast-lock voters supply a descendant of the high origin in each
later voter's frozen tree, using intermediate AC synchrony. -/
theorem selected_high_origin_frozen_head_geometry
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
    (hy : y ∈ H (tr.time k))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e) (hl : l < e.msg.slot)
    (hFO : Anc (tr.HonestBlocksAt H) ell.frame.F O) :
    ∃ D ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
      Anc (tr.HonestBlocksAt H) O D := by
  have hm := hrun.time_mono
  obtain ⟨ellX, D, CV, _, hfl, hOD⟩ := selected_highOrigin_raw_head_at G S hrun ho hrb
  have hr := hac.upTo (hrun.time_nonneg r)
  obtain ⟨z, hz, j, ev, hv, hes, W, hW, hWr, hDW⟩ :=
    AC.fastLock_honest_vote hr _
      (AC.CommitteePAt.upTo hm hrun.antitone hK.hP _)
      (hrun.antitone (le_max_right _ _) ho.1)
      ((AC.upTo_fastLockAt hm).mpr ⟨le_rfl, hfl⟩) hcount
  obtain ⟨hjr, hv₀⟩ := AC.upTo_voteAt.mp hv
  have hzj := hrun.antitone hjr hz
  obtain ⟨ellZ, hcz, he⟩ := hv₀
  have hrj := hac.localRun.upTo (hrun.time_nonneg j)
  have hcz' := (Trace.upTo_callAt tr.projAC).mpr (And.intro le_rfl hcz)
  obtain ⟨⟨W', hW't, hW'r, _⟩, hjt⟩ :=
    Compose.cast_head_fcRoot hrj hac.vstart hzj ⟨hcz', he⟩
  have heq : W' = W := hac.localRun.coherent.1
    ((AC.frameIn_of_callAt hrj hzj hcz').2 hW't) hW (hW'r.trans hWr.symm)
  subst W'
  have hOW := hOD.trans hDW
  have hfr := S.frame z j ellZ hzj (hjr.trans hrb) (Compose.projAC_callAt.mp hcz)
  have hWz : W ∈ (tr.state z j).fg.tree := by
    rw [hfr] at hW't
    exact hW't.1
  rcases Compose.frame_anc_acceptedU hrj.toU hzj j ellZ hcz' W hW't W .refl with hg |
      ⟨q, hqj, hacc⟩
  · exact (selected_not_genesis_above_origin G S hrun hac.localRun.coherent ho hrb
      hz0 hzb hsnap (hrun.time_nonneg j) (hjr.trans hrb)
      (fun q hq => hm hq.le) hzj hWz hOW hg).elim
  have hqtj : tr.time q ≤ tr.time j := hm hqj
  have hacc₀ := (ACTrace.upTo_acceptAt.mp hacc).2
  have hzq := hrun.antitone hqtj hzj
  have hWq : W ∈ (tr.state z q).fg.tree := by
    obtain ⟨ellQ, hcQ, heQ⟩ := hacc₀
    have hfrQ := S.frame z q ellQ hzq (hqtj.trans (hjr.trans hrb))
      (Compose.projAC_callAt.mp hcQ)
    have hcQ' := (Trace.upTo_callAt tr.projAC).mpr (And.intro le_rfl hcQ)
    have hWQ := (AC.accept_new sp (hac.localRun.upTo (hrun.time_nonneg q)) hzq
      ⟨ellQ, hcQ', heQ⟩).1 ellQ hcQ'
    rw [hfrQ] at hWQ
    exact hWQ.1
  have hlabel := selected_origin_cutZ_le_label_geometry G S hrun hac hpos ho hrb hz0 hzb hsnap
  have htsr : sp.ts l ≤ tr.time r := by
    rcases hfl with ⟨_, _, ⟨_, _, ht, _⟩, _⟩ | ⟨_, _, _, hs, _⟩
    · have ht' : tr.time r = sp.ts l + 6 * sp.Δ := ht
      rw [ht']
      linarith [sp.toParams.hΔ]
    · change sp.slot (tr.time r) = l at hs
      exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg r) l).mpr (by omega)
  have hzZ := hrun.antitone (hlabel.trans htsr) hz
  have hh := selected_high_of_ancestor_geometry G S hrun ho hrb
    (hrun.time_nonneg q) (hqtj.trans (hjr.trans hrb)) (fun d hd => hm hd.le) hzq hWq hOW
  have hZq := selected_snapshot_lt_of_high_geometry G hm hz0 hzb hsnap hzZ hWq hh
  have hgq : g ≤ tr.time q := by
    have := Healing.lt_cutZ sp g
    have := AC.le_gbar g
    linarith [sp.toParams.hΔ]
  have hqbound : tr.time q < sp.ts l + 2 * sp.Δ := by
    have hjt' := hjt
    change tr.time j ≤ sp.ts ev.msg.slot + sp.Δ at hjt'
    rw [hes] at hjt'
    linarith [sp.toParams.hΔ]
  have relay := hsync.2 z q W hzq hacc₀ hgq (hqtj.trans (hjr.trans hrb))
    y k ell hy hc.1
  exact ⟨W, selected_relay_mem_voterBlockTree_at hrun hac.localRun hac.vstart hqbound
    hy hc (by omega) (hFO.trans hOW) (fun hd => relay hd (hFO.trans hOW)), hOW⟩

end Consensus.Goldilocks.Generic

end
