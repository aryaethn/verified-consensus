module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedSupport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ETimeOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Restored carry over the retained selected AC execution -/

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

/-- Receiver service relays an earlier honest head before the restored freeze. -/
theorem honest_head_accepted_after_at_with
    {g : Time} {y : Fin sp.n}
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) g y tr.projAC)
    {q : Nat} (hg : g ≤ sp.ts q + sp.Δ) {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = q + 1) {x : Fin sp.n} {k : Nat}
    {e' : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x k e') (hs' : e'.msg.slot ≤ q)
    {Hd : AC.Blk sp.n (List (FG.Att sp.n))} (hHd : Hd ∈ tr.HonestBlocksAt H)
    (hHdr : Hd.root = e'.msg.head) (hFHd : Anc (tr.HonestBlocksAt H) ℓ.frame.F Hd) :
    AC.AcceptedBefore tr.projAC y Hd (sp.ts q + 3 * sp.Δ) := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨hxk, ℓ', hcx, hex⟩ := hVoteAt_iff.mp hv
  obtain ⟨⟨Hd', hHd't, hHd'r, _⟩, hkt⟩ := cast_head_fcRoot_at_with D hxk ⟨hcx, hex⟩
  have hr := (D.acRun.upTo (D.hrun.time_nonneg k)).localRun
  have hΦU := (AC.frameIn_of_callAt hr hxk
    ((Trace.upTo_callAt_of_le _ le_rfl).mpr hcx)).2
  obtain rfl : Hd = Hd' := (D.coherent.1 (hΦU hHd't) hHd (hHd'r.trans hHdr.symm)).symm
  have hkt' : tr.time k ≤ sp.ts q + sp.Δ := by
    have h2 := ts_le_ts (sp := sp) hs'
    linarith only [hkt, h2]
  obtain ⟨hrs, hti⟩ := honest_vote_restarts_at_with D hy hc hs
  rcases frame_anc_accepted_at_with D hxk hcx hHd't .refl with hgen | ⟨m, hmk, hacc⟩
  · exact Or.inl hgen
  have hxm := D.hrun.antitone (D.hrun.time_mono hmk) hxk
  have hmt := (D.hrun.time_mono hmk).trans hkt'
  have hdl : ∀ c ≤ i, tr.projAC.deadline y c (max (tr.projAC.time m) g) ≤
      sp.ts q + 2 * sp.Δ := fun c hc' => by
    have h := Compose.ac_deadline_le_of_restarts (T := tr.projAC)
      (fun k hk hr' => hrs k (hk.trans hc') hr') (max (tr.projAC.time m) g)
    have h₁ : max (max (tr.projAC.time m) g) (sp.ts q) ≤ sp.ts q + sp.Δ :=
      max_le (max_le hmt hg) (le_add_of_nonneg_right hΔ.le)
    change tr.projAC.deadline y c _ ≤ max _ (sp.ts q) + sp.Δ at h
    linarith only [h, h₁]
  obtain ⟨k', hk'i, hAy, hk't⟩ := hS.relay x m Hd hxm hacc i ℓ hy hc.1
    (by have := hdl i le_rfl; change _ ≤ tr.time i; linarith only [this, hti, hΔ]) hFHd
  exact Or.inr ⟨k', hAy, by have := hdl k' hk'i; linarith only [this, hk't, hΔ]⟩

/-- Service carries honest slot votes and their heads into the restored read point. -/
theorem carryAt_after_at_with
    {g : Time} {y : Fin sp.n}
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) g y tr.projAC)
    {s : Nat} (hg : g ≤ sp.ts s + sp.Δ) {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) {CV : Set (Vote sp.n)}
    (hCV : ∀ v ∈ CV, ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg = v ∧ v.slot = s ∧
      ∃ Hv ∈ tr.HonestBlocksAt H, Hv.root = v.head ∧
        Anc (tr.HonestBlocksAt H) ℓ.frame.F Hv) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV := by
  have hd := D.hrun.time_nonneg i
  have hU := D.coherent
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hm := D.hrun.time_mono
  set T : ACTrace (AC.goldilocksAC sp (List (FG.Att sp.n))) := tr.projAC.upTo (tr.time i)
  have hr := (D.acRun.upTo hd).localRun
  have hcT : AC.CastAt T y i ℓ e := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hts : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hyj := (AC.castAt_specU hr.toU hy hcT).2.2.1
  obtain ⟨hrsy, hti⟩ := honest_vote_restarts_at_with D hy hc hs
  have hrsyT : ∀ c ≤ i, T.RestartAt y c → T.time c ≤ sp.ts s := fun c hc' hrc =>
    hrsy c hc' (ACTrace.upTo_restartAt.mp hrc).2
  have hdl : ∀ k ≤ i, ∀ τ, τ < sp.ts s + 2 * sp.Δ →
      tr.projAC.deadline y k τ < sp.ts s + 3 * sp.Δ := by
    intro k hk τ hτ
    have h₁ := Compose.ac_deadline_le_of_restarts (T := tr.projAC)
      (fun k' hk' hr' => hrsy k' (hk'.trans hk) hr') τ
    have h₂ := max_lt hτ (show sp.ts s < sp.ts s + 2 * sp.Δ by linarith only [hΔ])
    change tr.projAC.deadline y k τ ≤ max τ (sp.ts s) + sp.Δ at h₁
    linarith only [h₁, h₂]
  obtain ⟨G, hGU, hGr, hGp⟩ := AC.genesis_mem_of_callU sp hr.toU hy i ℓ hcT.1
  refine ⟨(hr.awake_of_call y hy i ℓ hcT.1).1, hyj, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨x, k, e', hv', rfl, hvs, Hv, hHv, hHvr, hFHv⟩ := hCV _ hv
    refine ⟨Hv, hHv, hHvr, fun X hX => ?_⟩
    rcases honest_head_accepted_after_at_with D hS hg hy hc hs hv' hvs.le hHv hHvr hFHv with
      hgen | ⟨ky, ⟨ℓk, hck, hcall⟩, hkyt⟩
    · left
      obtain rfl : Hv = G := hU.1 hHv hGU (hgen.trans hGr.symm)
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).mp hX with rfl | ⟨Q, _, hQ⟩
      · exact hGr
      · exact absurd (hQ.2.2.symm.trans hGp) (Option.some_ne_none _)
    · have hkyi : ky ≤ i := by
        by_contra h
        have := hm (le_of_not_ge h)
        change tr.time ky < _ at hkyt
        linarith only [this, hkyt, hti, hΔ]
      have hyk := D.hrun.antitone (hm hkyi) hy
      have hrk := (D.acRun.upTo (D.hrun.time_nonneg ky)).localRun
      have hHvk : Hv ∈ ℓk.frame.tree := (AC.accept_new sp hrk hyk
        (ACTrace.upTo_acceptAt.mpr ⟨le_rfl, ℓk, hck, hcall⟩)).1 ℓk
        ((Trace.upTo_callAt_of_le _ le_rfl).mpr hck)
      rcases frame_anc_accepted_at_with D hyk hck hHvk hX with hgen | ⟨k, hk, hkX⟩
      · exact Or.inl hgen
      · exact Or.inr ⟨k, hkX, lt_of_le_of_lt (hm hk) hkyt⟩
  · obtain ⟨x, k, ev, hvk, hev, hvs, _⟩ := hCV v hv
    obtain ⟨hxk, ℓv, hcv, hevv⟩ := hVoteAt_iff.mp hvk
    have hsend : tr.projAC.SendOrAdmit x k v := ⟨ℓv, hcv, Or.inl ⟨ev, hevv, hev⟩⟩
    have hrx := (D.acRun.upTo (D.hrun.time_nonneg k)).localRun
    have hcx := AC.upTo_castAt.mpr (And.intro le_rfl (And.intro hcv hevv))
    have hk2 := (cast_head_fcRoot_at_with D hxk ⟨hcv, hevv⟩).2
    have hslot := (AC.castAt_specU hrx.toU hxk hcx).2.1
    have hk1 := (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg k) (v.slot : Int)).mpr
      (by rw [← hev]; exact_mod_cast hslot.le)
    rw [hev, hvs] at hk2
    rw [hvs] at hk1
    have hk1 : sp.ts s ≤ tr.projAC.time k := hk1
    have hk2 : tr.projAC.time k ≤ sp.ts s + sp.Δ := hk2
    have hmx : max (tr.projAC.time k) g < sp.ts s + 2 * sp.Δ :=
      max_lt (by linarith only [hk2, hΔ]) (by linarith only [hg, hΔ])
    obtain ⟨k', hk'i, hkk', hp, hk'dl⟩ := hS.message x k v hxk hsend i ℓ hy hc.1
      (by have := hdl i le_rfl _ hmx; change _ ≤ tr.time i; linarith only [this, hti, hΔ])
    have hk'lt : T.time k' < sp.ts s + 3 * sp.Δ := hk'dl.trans (hdl k' hk'i _ hmx)
    have hpT : T.ProcessAt y k' v := ACTrace.upTo_processAt.mpr ⟨hm hk'i, hp⟩
    obtain ⟨ℓ', hc', _⟩ := id hpT
    have hnr : ∀ r, k' + 1 ≤ r → r < i + 1 → ¬ T.RestartAt y r := by
      rintro r hr1 hr2 ⟨ℓr, hcr, hrr⟩
      obtain ⟨u, _, hu, _, hprev⟩ := hr.sleep_of_restart y hy r ℓr hcr hrr
      have h₁ := hprev k' (by omega) ℓ' hc'
      have h₂ := hrsyT r (by omega) ⟨ℓr, hcr, hrr⟩
      have hkk'' : sp.ts s ≤ T.time k' := hk1.trans hkk'
      linarith only [h₁, h₂, hu, hkk'']
    have hsk' : sp.slot (T.time k') = s :=
      AC.slot_of_mem sp s (hk1.trans hkk') (by rw [hts]; linarith only [hk'lt, hΔ])
    have hheld : ∀ u ∈ (T.state y (k' + 1)).pool s,
        AC.HeldBefore e.readPoint u (sp.ts s + 3 * sp.Δ) := by
      intro u hu
      have hus : u.slot = s := AC.state_pool_slotU sp hr.toU D.hrun.vstart hy _ s u hu
      obtain ⟨hpool, hstamp⟩ := Healing.readPoint_pool_of_ne hr hy hcT (σ := s) (by omega)
      have hu' := AC.pool_mono hr hy (show k' + 1 ≤ i + 1 by omega) hnr s hu
      refine ⟨by rw [hus, ← hpool]; exact hu', ?_⟩
      rw [← hstamp u hus]
      rcases AC.pool_origin hr D.hrun.vstart hy (i + 1) u (by rw [hus]; exact hu') with
        ⟨k₁, hk₁, hsend₁, hst₁, _⟩ | ⟨k₁, hk₁, ℓ₁, hc₁, hr₁, hst₁, _⟩
      · rw [hst₁, AC.etime_of_lt_of]
        by_cases hk₁k' : k₁ ≤ k'
        · exact lt_of_le_of_lt (hr.time_mono hk₁k') hk'lt
        · obtain ⟨ℓ₁, hc₁, ⟨e₁, he₁, rfl⟩ | ⟨_, hn₁, _⟩⟩ := hsend₁
          · have h := (cast_head_fcRoot hr D.hrun.vstart hy ⟨hc₁, he₁⟩).2
            rw [hus] at h
            linarith only [h, hΔ]
          · exact absurd (AC.pool_mono hr hy (show k' + 1 ≤ k₁ by omega)
              (fun r h₁ h₂ => hnr r h₁ (by omega)) _ (by rw [hus]; exact hu)) hn₁
      · rw [hst₁, AC.etime_of_lt_of]
        have := hrsyT k₁ (by omega) ⟨ℓ₁, hc₁, hr₁⟩
        linarith only [this, hΔ]
    by_cases hv' : v ∈ (T.state y (k' + 1)).pool s
    · exact Or.inl (hheld v hv')
    · rcases AC.held_of_processAtU hr.toU hy hpT (by rw [hvs, hsk']; omega)
        (by rw [hvs, hsk']) with h | ⟨a, ha, c, hc'', hac, hav, hcv⟩
      · rw [hvs] at h
        exact absurd h hv'
      · have ha' : a ∈ (T.state y (k' + 1)).pool s := by rw [← hvs]; exact ha
        have hc' : c ∈ (T.state y (k' + 1)).pool s := by rw [← hvs]; exact hc''
        refine Or.inr ⟨a, c, hac, ?_, ?_, hav, hcv,
          AC.state_pool_slotU sp hr.toU D.hrun.vstart hy _ s a ha',
          AC.state_pool_slotU sp hr.toU D.hrun.vstart hy _ s c hc', hheld a ha', hheld c hc'⟩
        · rintro rfl; exact hv' ha'
        · rintro rfl; exact hv' hc'

end Consensus.Goldilocks.Compose.Growing

end
