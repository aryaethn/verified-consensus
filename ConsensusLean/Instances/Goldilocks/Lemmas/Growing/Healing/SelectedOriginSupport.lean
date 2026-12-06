module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedParticipation
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.SideCount
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ResultAnc
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Selected origin support

Native AC and the selected tick calendar supply honest supporters of bounded
results and optimistic sources. Held geometry places every healed member below
an origin without stock FG execution. These are source-cover suppliers, not an
assumed S1 or S2 conclusion.
-/

public section
namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {horizon : Time} {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

theorem selected_high_origins_compatible_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    {g : Time}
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
      tr.time i ≤ horizon → ∀ z c e, z ∈ H (tr.time c) →
        tr.time c ≤ horizon → AC.VoteAt tr.projAC z c e → j < e.msg.slot →
          AC.VoteExtends (tr.HonestBlocksAt H) e.msg B)
    {x z : Fin sp.n} {i j r l : Nat} {B O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x i j B) (hib : tr.time i ≤ horizon)
    (hO : Healing.Growing.HighOrigin tr H g z r l O) (hrb : tr.time r ≤ horizon) :
    Compatible (tr.HonestBlocksAt H) B O := by
  exact selected_origins_compatible_before_geometry G S hrun hac hK hcount hcountEnd hsync
    (fun x i j B ho hib z c e _ hz hcb hve hs => hvote x i j B ho hib z c e hz hcb hve hs)
    ho hib (Or.inl (show i < max i r + 1 by omega)) hO hrb (by omega)

private theorem selected_lock_below_origin_geometry
    (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {x : Fin sp.n} {i s : Nat} (hx : x ∈ H (tr.time i)) (hib : tr.time i ≤ horizon)
    {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : (∃ CV, AC.FastLockAt tr.projAC x i s C CV) ∨ AC.SlowLockAt tr.projAC x i s C) :
    ∃ O OV, (AC.ResultAt tr.projAC x i s O OV ∨ AC.OptimisticLockAt tr.projAC x i s O OV) ∧
      Anc (tr.HonestBlocksAt H) C O := by
  have frame : ∀ ell, tr.projAC.CallAt x i ell → ell.frame.tree ⊆ tr.HonestBlocksAt H := by
    intro ell hc W hW
    rw [S.frame x i ell hx hib (Compose.projAC_callAt.mp hc)] at hW
    exact ⟨x, i, tr.time i, hrun.time_nonneg i, fun _ hq => hrun.time_mono hq.le, hx, hW.1⟩
  rcases h with ⟨CV, ⟨ell, O, hu, hconf, hdeep, _⟩ | hop⟩ | ⟨ell, O, hu, hconf, hdeep⟩
  · exact ⟨O, _, Or.inl ⟨ell, hu, hconf, rfl⟩,
      ((AC.deepest_mem hdeep).1.1.2.2).mono (frame ell hu.1)⟩
  · exact ⟨C, CV, Or.inr hop, .refl⟩
  · exact ⟨O, _, Or.inl ⟨ell, hu, hconf, rfl⟩,
      ((AC.deepest_mem hdeep).1.1.2.2).mono (frame ell hu.1)⟩

theorem selected_healed_member_below_origin_geometry
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {g : Time} {rL rO : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hC : Compose.Growing.HealedOrigin tr H g rL rO C s horizon) :
    ∃ O, Compose.Growing.OriginWithin tr H O s horizon ∧ Anc (tr.HonestBlocksAt H) C O := by
  rcases Compose.Growing.healedOrigin_iff.mp hC with ⟨_, h⟩ | ⟨_, h⟩ | ⟨x, i, hib, ho⟩
  · exact ⟨C, h, .refl⟩
  · obtain ⟨x, i, hx, hib, h⟩ := Compose.Growing.lockWithin_iff.mp h
    obtain ⟨O, OV, hO, hCO⟩ := selected_lock_below_origin_geometry S hrun hx hib h
    exact ⟨O, Compose.Growing.originWithin_iff.mpr ⟨x, i, OV, hx, hib, hO⟩, hCO⟩
  · have hx := hrun.antitone (le_max_right _ _) ho.1
    obtain ⟨ell, D, CV, _, hfl, hCD⟩ := selected_highOrigin_raw_head_at G S hrun ho hib
    obtain ⟨O, OV, hO, hDO⟩ := selected_lock_below_origin_geometry S hrun hx hib
      (Or.inl ⟨CV, hfl⟩)
    exact ⟨O, Compose.Growing.originWithin_iff.mpr ⟨x, i, OV, hx, hib, hO⟩, hCD.trans hDO⟩

theorem selected_optimistic_supporter_geometry
    (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    (hpos : 0 < sp.committeeSize)
    {x : Fin sp.n} {r s : Nat} (hx : x ∈ H (tr.time r)) (hrb : tr.time r ≤ horizon)
    (hf : 2 * (K.committee s ∩ (H (tr.time r))ᶜ).ncard < sp.committeeSize)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hop : AC.OptimisticLockAt tr.projAC x r s B CV) :
    ∃ z q e, z ∈ H (tr.time q) ∧ tr.time q ≤ horizon ∧ AC.VoteAt tr.projAC z q e ∧
      e.msg.slot = s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  have hr := hac.upTo (hrun.time_nonneg r)
  have hop' := (AC.upTo_optimisticLockAt hrun.time_mono).mpr ⟨le_rfl, hop⟩
  obtain ⟨ell, A, hpt, hsl, hsel, _⟩ := hop'
  have h34 := AC.optimisticSelect_pass hsel
  rw [hsl] at h34
  have hOK : AC.optimisticVoters sp A ell.frame s B ⊆ K.committee s :=
    fun _ ⟨v, hv, hvu, _⟩ => hvu ▸
      (AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hK.hP (tr.time r)).2
        x hx r ell A hpt s v hv
  obtain ⟨z, hzO, hz⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := K.committee s ∩ (H (tr.time r))ᶜ)
    (t := AC.optimisticVoters sp A ell.frame s B) (by omega)
  have hzH : z ∈ H (tr.time r) := by_contra fun h => hz ⟨hOK hzO, h⟩
  rw [← hsl] at hzO
  obtain ⟨v, hv, rfl, R, hR, hRr, hBR⟩ := hzO
  obtain ⟨hvs, q, hqr, e, he, rfl⟩ := AC.optimisticPoint_pool_voteU hr.toU hx hpt hv hzH
  have hq := (hrun.time_mono hqr).trans hrb
  have hframe : ell.frame.tree ⊆ tr.HonestBlocksAt H := by
    intro W hW
    have hc := (Trace.upTo_callAt _).mp hpt.1
    rw [S.frame x r ell hx hrb (Compose.projAC_callAt.mp hc.2)] at hW
    exact ⟨x, r, tr.time r, hrun.time_nonneg r, fun _ h => hrun.time_mono h.le, hx, hW.1⟩
  exact ⟨_, q, e, hrun.antitone (hrun.time_mono hqr) hzH, hq,
    (AC.upTo_voteAt.mp he).2, hvs.trans hsl, R, hframe hR, hRr, hBR.mono hframe⟩

theorem selected_optimistic_sources_compatible_geometry
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    {acIni : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acIni)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    {x y : Fin sp.n} {r q s : Nat} (hx : x ∈ H (tr.time r)) (hy : y ∈ H (tr.time q))
    (hf : 2 * (K.committee s ∩ (H (max (tr.time r) (tr.time q)))ᶜ).ncard < sp.committeeSize)
    {C D : AC.Blk sp.n (List (FG.Att sp.n))} {CV DV : Set (AC.Vote sp.n)}
    (hC : AC.OptimisticLockAt tr.projAC x r s C CV)
    (hD : AC.OptimisticLockAt tr.projAC y q s D DV) :
    Compatible (tr.HonestBlocksAt H) C D := by
  have hr := hac.upTo (hrun.time_nonneg r)
  have hq := hac.upTo (hrun.time_nonneg q)
  have hd := hac.upTo ((hrun.time_nonneg r).trans (le_max_left _ (tr.time q)))
  have hC' := (AC.upTo_optimisticLockAt hrun.time_mono).mpr ⟨le_rfl, hC⟩
  have hD' := (AC.upTo_optimisticLockAt hrun.time_mono).mpr ⟨le_rfl, hD⟩
  obtain ⟨ell, A, hpt, hsl, hsel, _⟩ := hC'
  obtain ⟨ell', A', hpt', hsl', hsel', _⟩ := hD'
  have hU := (AC.frameIn_of_callAt hr.localRun hx hpt.1).2
  have hU' := (AC.frameIn_of_callAt hq.localRun hy hpt'.1).2
  have h34 := AC.optimisticSelect_pass hsel
  have h34' := AC.optimisticSelect_pass hsel'
  rw [hsl] at h34
  rw [hsl'] at h34'
  have hPK := fun t => AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hK.hP t
  have hOK : AC.optimisticVoters sp A ell.frame s C ⊆ K.committee s :=
    fun _ ⟨v, hv, hvu, _⟩ => hvu ▸ (hPK (tr.time r)).2 x hx r ell A hpt s v hv
  have hOK' : AC.optimisticVoters sp A' ell'.frame s D ⊆ K.committee s :=
    fun _ ⟨v, hv, hvu, _⟩ => hvu ▸ (hPK (tr.time q)).2 y hy q ell' A' hpt' s v hv
  rw [← hK.hsize s] at hf
  obtain ⟨z, ⟨⟨v, hv, rfl, R, hR, hRr, hCR⟩,
      ⟨v', hv', hvz, R', hR', hRr', hDR⟩⟩, hz⟩ :=
    AC.quorums_meet _ (hK.hsize s) hOK hOK' h34 h34' hf
  have hz := not_not.mp hz
  have hzr := hrun.antitone (le_max_left _ _) hz
  have hzq := hrun.antitone (le_max_right _ _) (hvz ▸ hz)
  obtain ⟨hvs, i, _, e, he, rfl⟩ := AC.optimisticPoint_pool_voteU hr.toU hx hpt hv hzr
  obtain ⟨hvs', i', _, e', he', rfl⟩ := AC.optimisticPoint_pool_voteU hq.toU hy hpt' hv' hzq
  rw [hvz] at he'
  obtain ⟨hit, he₀⟩ := AC.upTo_voteAt.mp he
  obtain ⟨hit', he₀'⟩ := AC.upTo_voteAt.mp he'
  have heD := (AC.upTo_voteAt (d := max (tr.time r) (tr.time q))).mpr
    ⟨hit.trans (le_max_left _ _), he₀⟩
  have heD' := (AC.upTo_voteAt (d := max (tr.time r) (tr.time q))).mpr
    ⟨hit'.trans (le_max_right _ _), he₀'⟩
  obtain ⟨_, rfl⟩ := AC.one_vote_per_slotU sp _ _ _ _ hd.localRun.toU _ hz i i' e e' heD
    heD' (hvs.trans hvs'.symm)
  obtain rfl : R = R' := hac.localRun.coherent.1 (hU hR) (hU' hR') (hRr.trans hRr'.symm)
  exact AC.anc_total hac.localRun.coherent (hCR.mono hU) (hDR.mono hU')

private theorem selected_sync_upTo
    {a b d : Time}
    (hac : Growing.ACLocalRun (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) tr.projAC ini)
    (hsync : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) a b tr.projAC) :
    SyncAC (AC.goldilocksAC sp (List (FG.Att sp.n))) (H d) (tr.HonestBlocksAt H)
      a b (tr.projAC.upTo d) := by
  refine ⟨?_, ?_⟩
  · intro x hx k v hsend ha hb y hy c ell hcc hdl
    obtain ⟨hkd, hsend⟩ := (ACTrace.upTo_sendOrAdmit hac.time_mono).mp hsend
    obtain ⟨hcd, hcc⟩ := (Trace.upTo_callAt tr.projAC).mp hcc
    rw [ACTrace.upTo_deadline hac.time_mono hcd] at hdl
    obtain ⟨r, hrc, hkr, hproc, ht⟩ := hsync.1 x k v (hac.antitone hkd hx) hsend ha hb
      y c ell (hac.antitone hcd hy) hcc hdl
    have hrd := (hac.time_mono hrc).trans hcd
    exact ⟨r, hrc, hkr, (ACTrace.upTo_processAt (A := AC.goldilocksAC sp _)).mpr ⟨hrd, hproc⟩,
      by rwa [ACTrace.upTo_deadline hac.time_mono hrd]⟩
  · intro x hx k B hacc ha hb y hy c ell hcc hdl hanc
    obtain ⟨hkd, hacc⟩ := (ACTrace.upTo_acceptAt (A := AC.goldilocksAC sp _)).mp hacc
    obtain ⟨hcd, hcc⟩ := (Trace.upTo_callAt tr.projAC).mp hcc
    rw [ACTrace.upTo_deadline hac.time_mono hcd] at hdl
    obtain ⟨r, hrc, hacc, ht⟩ := hsync.2 x k B (hac.antitone hkd hx) hacc ha hb
      y c ell (hac.antitone hcd hy) hcc hdl hanc
    have hrd := (hac.time_mono hrc).trans hcd
    exact ⟨r, hrc, (ACTrace.upTo_acceptAt (A := AC.goldilocksAC sp _)).mpr ⟨hrd, hacc⟩,
      by rwa [ACTrace.upTo_deadline hac.time_mono hrd]⟩

private theorem selected_update_participant
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (calendar : Compose.TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {g : Time}
    (hsync : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g horizon tr.projAC)
    {s : Nat} (hgs : g ≤ sp.ts s)
    {X : Fin sp.n} {r : Nat} {ellX : ACLabel (goldilocksNode sp)}
    (hX : X ∈ H (tr.time r)) (hu : AC.UpdateAt tr.projAC X r s ellX)
    (hrb : tr.time r ≤ horizon)
    {y : Fin sp.n} (hy : y ∈ H (tr.time r))
    (hmay : ∀ i, (∀ q < i, tr.time q ≤ sp.ts s + sp.Δ) →
      (tr.state y i).ac.mayVote s = true)
    (hw : tr.awake y (sp.ts s + sp.Δ))
    (hj : AC.JoinedAt tr.projAC y (sp.ts s + sp.Δ)) :
    y ∈ AC.voters {v | v ∈ (tr.projAC.state X r).pool s} := by
  have hΔ := sp.toParams.hΔ
  have ht : tr.time r = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have hsr : sp.ts s + sp.Δ ≤ tr.time r := by linarith
  obtain ⟨k, e, _, hv, hes, hk⟩ := selected_vote_of_awake_joined hrun calendar hac
    (hrun.antitone hsr hy) hmay hw hj
  obtain ⟨ell, hc, he⟩ := hv
  have hkr : tr.time k ≤ tr.time r := hk.trans hsr
  have hr := hac.upTo (hrun.time_nonneg r)
  have hcast := (AC.upTo_castAt).mpr ⟨hkr, hc, he⟩
  have hyk := hrun.antitone hkr hy
  obtain ⟨hval, hslot, _, _⟩ := AC.castAt_specU hr.localRun.toU hy hcast
  change e.msg.slot = sp.slot (tr.time k) at hslot
  have hsk : sp.ts s ≤ tr.time k :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg k) s).mpr (by rw [← hes, hslot])
  have hsync' := selected_sync_upTo hac.localRun hsync (d := tr.time r)
  have hu' := (AC.upTo_updateAt hrun.time_mono).mpr ⟨le_rfl, hu⟩
  have hback := AC.sync_forwardU hr.localRun.toU hsync' hy
    ⟨ell, hcast.1, Or.inl ⟨e, hcast.2, rfl⟩⟩ (hgs.trans hsk) (hkr.trans hrb)
    hX hu'.1
    (fun q hqr hrest => (Compose.update_restarts hr.localRun hX hu' q hqr hrest).trans hsk)
    (by change tr.time k + sp.Δ ≤ tr.time r; linarith)
    (by
      intro t h1 h2
      change t < tr.time k + sp.Δ at h2
      have hts : sp.slot t = s := AC.slot_of_mem sp s (hsk.trans h1) (by
        rw [AC.ts_succ]; linarith)
      rw [hes, hts]
      omega)
  rw [hes] at hback
  rw [Trace.upTo_state tr.projAC X (fun _ h => hrun.time_mono h.le)] at hback
  rw [← hval]
  exact AC.voter_of_backed hback

theorem selected_update_participants
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (calendar : Compose.TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {g : Time}
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ horizon → tr.awake y t)
    (hsync : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g horizon tr.projAC)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    {s : Nat} (hcut : Healing.cutZ sp.toParams g ≤ sp.ts s)
    {X : Fin sp.n} {r : Nat} {ellX : ACLabel (goldilocksNode sp)}
    (hX : X ∈ H (tr.time r)) (hu : AC.UpdateAt tr.projAC X r s ellX)
    (hrb : tr.time r ≤ horizon)
    (hf : 2 * (K.committee s ∩ (H (tr.time r))ᶜ).ncard < sp.committeeSize) :
    2 * ((H (tr.time r))ᶜ ∩ AC.voters {v | v ∈ (tr.projAC.state X r).pool s}).ncard <
      (AC.voters {v | v ∈ (tr.projAC.state X r).pool s}).ncard := by
  have hΔ := sp.toParams.hΔ
  have ht : tr.time r = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have hsr : sp.ts s + sp.Δ ≤ tr.time r := by linarith
  have hgt : AC.gbar g ≤ sp.ts s + sp.Δ :=
    (Healing.gbar_le_of_cutZ_le sp hcut).trans (by linarith)
  have hd0 := (AC.gbar_nonneg g).trans hgt
  have hdb := hsr.trans hrb
  have hsl : sp.slot (sp.ts s + sp.Δ) = s :=
    AC.slot_of_mem sp s (by linarith) (by rw [AC.ts_succ]; linarith)
  have hs3 : sp.slot (AC.gbar g) + 3 ≤ s := by
    have h := (AC.ts_le_iff sp).mp ((Healing.cutZ_eq sp g) ▸ hcut)
    exact_mod_cast h
  let W := AC.voters {v | v ∈ (tr.projAC.state X r).pool s}
  have hWK : W ⊆ K.committee s := by
    rintro z ⟨v, hv, rfl⟩
    exact hK.hP.1 _ X hX r (fun _ hq => hrun.time_mono hq.le) s v hv
  have hsub : K.committee s ∩ H (tr.time r) ⊆ W ∩ H (tr.time r) := by
    rintro y ⟨hyK, hy⟩
    have hyd := hrun.antitone hsr hy
    have hj : AC.JoinedAt tr.projAC y (sp.ts s + sp.Δ) := by
      intro k hk hkt
      change tr.time k ≤ sp.ts ((sp.slot (sp.ts s + sp.Δ) : Int) - 1)
      rw [hsl]
      exact (selected_restart_le_before hrun calendar hawake
        (hrun.antitone (hkt.trans hsr) hy) (Compose.projAC_restartAt.mp hk)
        (hkt.trans hdb)).trans ((AC.ts_le_iff sp).mpr (by
          exact_mod_cast (show (sp.slot (AC.gbar g) : Int) + 1 ≤ (s : Int) - 1 by omega)))
    exact ⟨selected_update_participant hrun calendar hac hsync
      ((AC.le_gbar g).trans (Healing.gbar_le_of_cutZ_le sp hcut)) hX hu hrb hy
      (fun i hi => (hK.hGate _ hd0 y hyd i hi s).mpr hyK)
      (hawake y _ hyd hgt hdb) hj, hy⟩
  have hfW : (H (tr.time r))ᶜ ∩ W ⊆ K.committee s ∩ (H (tr.time r))ᶜ :=
    fun _ h => ⟨hWK h.2, h.1⟩
  have hcount := Set.ncard_le_ncard hsub
  have hcountF := Set.ncard_le_ncard hfW
  have hsplitK := Set.ncard_inter_add_ncard_sdiff_eq_ncard (K.committee s)
    (H (tr.time r)) (Set.toFinite _)
  have hsplitW := Set.ncard_inter_add_ncard_sdiff_eq_ncard W
    (H (tr.time r)) (Set.toFinite _)
  rw [Set.sdiff_eq_compl_inter] at hsplitK hsplitW
  rw [Set.inter_comm (H (tr.time r))ᶜ] at hsplitK
  rw [hK.hsize s] at hsplitK
  change 2 * ((H (tr.time r))ᶜ ∩ W).ncard < W.ncard
  omega

theorem selected_result_supporter
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (calendar : Compose.TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {g : Time}
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ horizon → tr.awake y t)
    (hsync : SyncACAt (AC.goldilocksAC sp (List (FG.Att sp.n))) H
      (tr.HonestBlocksAt H) g horizon tr.projAC)
    {K : AC.CommitteeDict sp.n} (hK : Compose.Growing.CommitteeFacts tr H K)
    {s : Nat} (hcut : Healing.cutZ sp.toParams g ≤ sp.ts s)
    {x : Fin sp.n} {r : Nat} (hx : x ∈ H (tr.time r)) (hrb : tr.time r ≤ horizon)
    (hf : 2 * (K.committee s ∩ (H (tr.time r))ᶜ).ncard < sp.committeeSize)
    {B C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hres : AC.ResultAt tr.projAC x r s C CV) (hBC : Anc (tr.HonestBlocksAt H) B C) :
    ∃ z q e, z ∈ H (tr.time q) ∧ tr.time q ≤ horizon ∧ AC.VoteAt tr.projAC z q e ∧
      e.msg.slot = s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  obtain ⟨ell, hu, hconf, hCV⟩ := hres
  have hparts := selected_update_participants hrun calendar hac hawake hsync hK hcut hx hu hrb hf
  have hres' := (AC.upTo_resultAt hrun.time_mono).mpr ⟨le_rfl, ell, hu, hconf, hCV⟩
  obtain ⟨z, hz, q, hqr, e, hv, _, hes, hVB⟩ := AC.result_honest_supporter_of_participants
    sp (hac.upTo (hrun.time_nonneg r)) hx hres' hBC (by
      rw [Trace.upTo_state tr.projAC x (fun _ h => hrun.time_mono h.le)]
      exact hparts.le)
  exact ⟨z, q, e, hrun.antitone (hrun.time_mono hqr.le) hz,
    (hrun.time_mono hqr.le).trans hrb, (AC.upTo_voteAt.mp hv).2, hes, hVB⟩

end Consensus.Goldilocks.Generic
end
