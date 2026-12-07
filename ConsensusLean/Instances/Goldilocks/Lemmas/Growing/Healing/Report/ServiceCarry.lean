module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Transport
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.OptimisticPrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Finite healing service carries historical votes

The receiver is read on its own honest prefix. A sender need only be honest
at its send or acceptance, not when the receiver later casts.
-/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload Vote gbar)
open Compose.Growing

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}
variable {hold : Time}

/-- Native AC writers retain the actual honest send and acceptance cuts of their votes. -/
theorem writer_votes_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {x : Fin sp.n} {i₀ s : Nat} (hx : x ∈ H (tr.time i₀))
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hw : AC.ResultAt tr.projAC x i₀ s C CV ∨ AC.OptimisticLockAt tr.projAC x i₀ s C CV) :
    ∀ v ∈ CV, v.slot = s ∧
      (∃ k, x ∈ H (tr.time k) ∧ tr.projAC.SendOrAdmit x k v ∧ sp.ts s ≤ tr.time k ∧
        tr.time k < sp.ts s + 2 * sp.Δ) ∧
      ∃ Hv ∈ tr.HonestBlocksAt H, Hv.root = v.head ∧ Anc (tr.HonestBlocksAt H) C Hv ∧
        (Hv.root = sp.genesisRoot ∨ ∃ k, x ∈ H (tr.time k) ∧ tr.projAC.AcceptAt x k Hv ∧
          tr.time k < sp.ts s + 2 * sp.Δ) := by
  have hr := hac.localRun
  have hp := hac.upTo (hr.time_nonneg i₀)
  intro v hv
  obtain ⟨hvs, ⟨k, hk, hk1, hk2⟩, Hv, hHv, hHvr, hCHv, hacc⟩ :=
    hw.elim
      (fun hR => Compose.result_writer hp.localRun hp.vstart hx
        ((AC.upTo_resultAt hr.time_mono).2 ⟨le_rfl, hR⟩) v hv)
      (fun hO => Compose.optimistic_writer_votes hp.localRun hp.vstart hx
        ((AC.upTo_optimisticLockAt hr.time_mono).2 ⟨le_rfl, hO⟩) v hv)
  obtain ⟨hkd, hk⟩ := (ACTrace.upTo_sendOrAdmit hr.time_mono).mp hk
  refine ⟨hvs, ⟨k, hr.antitone hkd hx, hk, hk1, hk2⟩, Hv, hHv, hHvr, hCHv,
    hacc.imp_right fun ⟨k', hk', hk't⟩ => ?_⟩
  obtain ⟨hk'd, hk'⟩ := (ACTrace.upTo_acceptAt (tr := _)).mp hk'
  exact ⟨k', hr.antitone hk'd hx, hk', hk't⟩

/-- The post-GST portion of finite service, projected to AC. -/
theorem service_syncACAt
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {g ΔF b lo hi : Time} (hsvc : ResetService tr H g ΔF b hold) (hg : g ≤ lo) :
    SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) lo hi tr.projAC :=
  hsvc.toAC.syncACAt hrun hg

/-- Catch transfers a historically honest acceptance to an independently honest reader. -/
theorem service_catch_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {g : Time} (hcatch : CatchRun tr H g (2 * sp.Δ)) {w : Fin sp.n} {kw : Nat}
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hw : w ∈ H (tr.time kw))
    (ha : tr.projAC.AcceptAt w kw B) (hkw : tr.time kw < gbar g) {y : Fin sp.n} {i : Nat}
    {ell : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time i))
    (hcy : tr.projAC.CallAt y i ell) (hi : gbar g + 2 * sp.Δ ≤ tr.time i)
    (hanc : Anc (tr.HonestBlocksAt H) ell.frame.F B) :
    ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < gbar g + 2 * sp.Δ := by
  exact Consensus.Goldilocks.Growing.LocalRun.acCatchAt hrun.toLocalRun
    hcatch hw ha hkw hy hcy hi hanc

/-- Historical sends after `ḡ` and historical accepted heads reach the next-slot cast. -/
theorem carry_of_service_senders_atWith
    {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {g : Time} {s : Nat}
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts s + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < gbar g + 2 * sp.Δ)
    (hts : gbar g ≤ sp.ts s)
    {y : Fin sp.n} {i : Nat} {ell : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hcast : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = s + 1) {CV : Set (Vote sp.n)}
    (hW : ∀ v ∈ CV, v.slot = s ∧
      (∃ w k, w ∈ H (tr.time k) ∧ tr.projAC.SendOrAdmit w k v ∧ sp.ts s ≤ tr.time k ∧
        tr.time k < sp.ts s + 2 * sp.Δ) ∧
      ∃ Hv : AC.Blk sp.n (List (FG.Att sp.n)), Hv.root = v.head ∧
        Anc (tr.HonestBlocksAt H) ell.frame.F Hv ∧
        (Hv.root = sp.genesisRoot ∨ ∃ w k, w ∈ H (tr.time k) ∧ tr.projAC.AcceptAt w k Hv ∧
          tr.time k < sp.ts s + 2 * sp.Δ)) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV := by
  have hm := hac.localRun.time_mono
  have hΔ := sp.toParams.hΔ
  have hd := hac.localRun.time_nonneg i
  change 0 ≤ tr.time i at hd
  have hr := (hac.upTo hd).localRun
  change ACLocalRun _ (H (tr.time i)) _ (tr.projAC.upTo (tr.time i)) _ at hr
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hcast⟩
  have hgg := AC.le_gbar g
  have hti : sp.ts s + 4 * sp.Δ ≤ tr.time i := by
    have hsl := (AC.castAt_specU hr.toU hy hc').2.1
    change e.msg.slot = sp.slot (tr.time i) at hsl
    have h := (AC.ts_le_iff_le_slot sp hd ((s + 1 : Nat) : Int)).2 (by rw [← hsl, hs])
    simp only [ACParams.ts] at h ⊢
    push_cast at h
    linarith only [h]
  have hcarry := carryAt_of_delivered hr hac.vstart hy hc' hs (CV := CV)
      fun v hv => by
    obtain ⟨hvs, ⟨w, k, hwk, hsend, hk1, hk2⟩, Hv, hHvr, hFHv, hacc⟩ := hW v hv
    refine ⟨hvs, ⟨tr.time k, hk1, hk2, fun hdl => ?_⟩, Hv, hHvr, ?_⟩
    · rw [ACTrace.upTo_deadline (tr := tr.projAC) (d := tr.time i) (i := i) hm le_rfl] at hdl
      exact (AC.upTo_messageServedBefore hm le_rfl).2
        ((AC.messageServedBefore_iff _ _ _ _).mpr (Or.inl
          (hsync.1 w k v hwk hsend (hgg.trans (hts.trans hk1)) hk2.le y i ell hy hcast.1 hdl)))
    rcases hacc with hg | ⟨w', kw, hwkw, hkw, hkwt⟩
    · exact Or.inr (Or.inl hg)
    by_cases hgk : g ≤ tr.time kw
    · refine Or.inl ⟨tr.time kw, hkwt, fun hdl => ?_⟩
      rw [ACTrace.upTo_deadline (tr := tr.projAC) (d := tr.time i) (i := i) hm le_rfl] at hdl
      obtain ⟨ky, hky, hacc', hkyt⟩ := hsync.2 w' kw Hv hwkw hkw hgk hkwt.le y i ell
        hy hcast.1 hdl hFHv
      have hkyd : tr.time ky ≤ tr.time i := hm hky
      exact ⟨ky, hky, (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hkyd, hacc'⟩,
        by
          rw [ACTrace.upTo_deadline (tr := tr.projAC) (d := tr.time i) (i := ky) hm hkyd]
          exact hkyt⟩
    · obtain ⟨ky, hky, hacc', hkyt⟩ := hcatch w' kw Hv hwkw hkw
        (lt_of_lt_of_le (not_le.mp hgk) hgg) y i ell hy hcast.1 (by linarith) hFHv
      exact Or.inr (Or.inr ⟨ky, (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hm hky, hacc'⟩,
        show tr.time ky < sp.ts s + 3 * sp.Δ by linarith⟩)
  refine ⟨hcarry.awake.1, hcarry.joined, fun v hv => ?_, hcarry.holds⟩
  obtain ⟨Hv, hHv, hHvr, hacc⟩ := hcarry.heads v hv
  refine ⟨Hv, hHv, hHvr, fun X hX => ?_⟩
  exact (hacc X hX).imp_right
    fun ⟨k, hk, hkt⟩ => ⟨k, ((ACTrace.upTo_acceptAt (tr := _)).mp hk).2, hkt⟩

/-- The stock service projects the native AC delivery contracts for historical carry. -/
theorem carry_of_service_senders
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time} (hsvc : ResetService tr H g ΔF b hold)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) {s : Nat} (hts : gbar g ≤ sp.ts s)
    {y : Fin sp.n} {i : Nat} {ell : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hcast : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = s + 1) {CV : Set (Vote sp.n)}
    (hW : ∀ v ∈ CV, v.slot = s ∧
      (∃ w k, w ∈ H (tr.time k) ∧ tr.projAC.SendOrAdmit w k v ∧ sp.ts s ≤ tr.time k ∧
        tr.time k < sp.ts s + 2 * sp.Δ) ∧
      ∃ Hv : AC.Blk sp.n (List (FG.Att sp.n)), Hv.root = v.head ∧
        Anc (tr.HonestBlocksAt H) ell.frame.F Hv ∧
        (Hv.root = sp.genesisRoot ∨ ∃ w k, w ∈ H (tr.time k) ∧ tr.projAC.AcceptAt w k Hv ∧
          tr.time k < sp.ts s + 2 * sp.Δ)) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV :=
  carry_of_service_senders_atWith (goldilocks_ac_projection_from hrun hnc)
    (service_syncACAt hrun hsvc le_rfl)
    (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
      service_catch_at hrun hcatch hw ha ht hy hc hi hanc) hts hy hcast hs hW

/-- Either native AC writer's counted votes reach the next cast after historical release. -/
theorem writer_carry_service_atWith
    {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {g : Time} {s : Nat}
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts s + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < gbar g + 2 * sp.Δ)
    (hts : gbar g ≤ sp.ts s)
    {x y : Fin sp.n} {c i : Nat} (hx : x ∈ H (tr.time c)) (hy : y ∈ H (tr.time i))
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hw : AC.ResultAt tr.projAC x c s C CV ∨ AC.OptimisticLockAt tr.projAC x c s C CV)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = s + 1)
    (hFC : Anc (tr.HonestBlocksAt H) ell.frame.F C) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV := by
  apply carry_of_service_senders_atWith hac hsync hcatch hts hy hc hes
  intro v hv
  obtain ⟨hvs, ⟨k, hk, hs, hlo, hhi⟩, Hv, -, hroot, hanc, hacc⟩ :=
    writer_votes_atWith hac hx hw v hv
  exact ⟨hvs, ⟨x, k, hk, hs, hlo, hhi⟩, Hv, hroot, hFC.trans hanc,
    hacc.imp_right fun ⟨k', hk', ha, ht⟩ => ⟨x, k', hk', ha, ht⟩⟩

/-- The stock service supplies native delivery and catch-up to the writer carry proof. -/
theorem writer_carry_service_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time} (hsvc : ResetService tr H g ΔF b hold)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) {s : Nat} (hts : gbar g ≤ sp.ts s)
    {x y : Fin sp.n} {c i : Nat} (hx : x ∈ H (tr.time c)) (hy : y ∈ H (tr.time i))
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hw : AC.ResultAt tr.projAC x c s C CV ∨ AC.OptimisticLockAt tr.projAC x c s C CV)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = s + 1)
    (hFC : Anc (tr.HonestBlocksAt H) ell.frame.F C) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV :=
  writer_carry_service_atWith (goldilocks_ac_projection_from hrun hnc)
    (service_syncACAt hrun hsvc le_rfl)
    (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
      service_catch_at hrun hcatch hw ha ht hy hc hi hanc) hts hx hy hw hc hes hFC

/-- A regular result's counted votes reach the next-slot cast even after its writer's compromise. -/
theorem result_carry_service_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time} (hsvc : ResetService tr H g ΔF b hold)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) {s : Nat} (hts : gbar g ≤ sp.ts s)
    {x y : Fin sp.n} {c i : Nat} (hx : x ∈ H (tr.time c)) (hy : y ∈ H (tr.time i))
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hres : AC.ResultAt tr.projAC x c s C CV)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = s + 1)
    (hFC : Anc (tr.HonestBlocksAt H) ell.frame.F C) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV :=
  writer_carry_service_at hrun hnc hsvc hcatch hts hx hy (Or.inl hres) hc hes hFC

/-- Native service reaches a viable prefix of an optimistic write at the next-slot cast. -/
theorem optimistic_prefix_before_atWith {K : AC.CommitteeDict sp.n}
    {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt K tr.projAC H) (hTK : AC.CommitteeTAt K tr.projAC H)
    (hsize : ∀ σ, (K.committee σ).ncard = sp.committeeSize)
    {g : Time} {s : Nat}
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts s + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < gbar g + 2 * sp.Δ)
    (hm : gbar g ≤ sp.ts s)
    {x y : Fin sp.n} {c i : Nat} (hx : x ∈ H (tr.time c)) (hy : y ∈ H (tr.time i))
    {D B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hopt : AC.OptimisticLockAt tr.projAC x c s D CV)
    (hBD : Anc (tr.HonestBlocksAt H) B D)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = s + 1)
    (hFD : Anc (tr.HonestBlocksAt H) ell.frame.F D)
    (hB : B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
    (haB : ell.frame.Anc (AC.getAnchor sp e.readPoint ell.frame (tr.time i)) B)
    (hf : 2 * (K.committee s ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize) :
    ell.frame.Anc B (AC.getHead sp e.readPoint ell.frame (tr.time i)
      (ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
      (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s) := by
  have hcarry := writer_carry_service_atWith hac hsync hcatch hm hx hy (Or.inr hopt) hc hes hFD
  rw [← AC.viableTree_voteDomain_eq_of_viable ⟨B, hB⟩]
  exact AC.Growing.optimistic_prefix_of_carry_at hac K hPK hTK hsize
    hx hopt hBD hf hy hc hes hcarry
    (AC.viableTree_voterBlockTree_subset_voteDomain hB) haB

/-- The stock service and committee bounds instantiate native optimistic prefix reachability. -/
theorem optimistic_prefix_before_at {K : AC.CommitteeDict sp.n}
    {g ΔF b : Time} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (_hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) {s : Nat} (hm : gbar g ≤ sp.ts s)
    {x y : Fin sp.n} {c i : Nat} (hx : x ∈ H (tr.time c)) (hy : y ∈ H (tr.time i))
    {D B : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hopt : AC.OptimisticLockAt tr.projAC x c s D CV)
    (hBD : Anc (tr.HonestBlocksAt H) B D)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) (hFD : Anc (tr.HonestBlocksAt H) ell.frame.F D)
    (hB : B ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
    (haB : ell.frame.Anc (AC.getAnchor sp e.readPoint ell.frame (tr.time i)) B)
    (hK : CommitteeHalfUpTo tr H K g b) :
    ell.frame.Anc B (AC.getHead sp e.readPoint ell.frame (tr.time i)
      (ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
      (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s) := by
  have hti := (Compose.Growing.cast_time_at hrun hnc hy hc).1
  rw [hes] at hti
  have hsb : sp.ts s ≤ b := by linarith only [hti, hib, AC.ts_succ (sp := sp) s, sp.toParams.hΔ]
  exact optimistic_prefix_before_atWith (goldilocks_ac_projection_from hrun hnc)
    hK.facts.hP (hK.facts.committeeTAt hrun hnc) hK.facts.hsize
    (service_syncACAt hrun hsvc le_rfl)
    (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
      service_catch_at hrun hcatch hw ha ht hy hc hi hanc) hm hx hy hopt hBD hc hes hFD hB haB
    (hK.cs2 s hm hsb _ (hrun.time_nonneg i) hib)

end Consensus.Goldilocks.Healing.Growing.KernelProof

end
