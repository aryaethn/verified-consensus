module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ServiceCarry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.RegularSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.LockWriter
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Writer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Arith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.EarlyWitness
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.WitnessFamily
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.OptimisticWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.UnanimousStep
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Spec.Run.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Model
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingEdges
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameWindowCore
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.WriterCompatible
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Instances.Goldilocks.Lemmas.FGChain.QuorumMargin
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run

public section

/-! # Regular lock transfer and later report heads -/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload Vote gbar)
open Compose.Growing

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
variable {hold : Time}

/-- Fast-lock carry does not require the writer to remain honest at the next cast. -/
private theorem fastLock_carry_service_atWith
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
    (hm : gbar g ≤ sp.ts s)
    {x y : Fin sp.n} {c i : Nat} (hx : x ∈ H (tr.time c)) (hy : y ∈ H (tr.time i))
    {D : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hfl : AC.FastLockAt tr.projAC x c s D CV)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = s + 1)
    (hFD : Anc (tr.HonestBlocksAt H) ell.frame.F D) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s CV := by
  apply carry_of_service_senders_atWith hac hsync hcatch hm hy hc hs
  intro v hv
  obtain ⟨hvs, ⟨k, hk, hsend, hlo, hhi⟩, Hv, -, hroot, hanc, hacc⟩ :=
    Healing.Growing.fastLock_writer_at hac.localRun hac.vstart hx hfl v hv
  refine ⟨hvs, ⟨x, k, hk, hsend, hlo, hhi⟩, Hv, hroot, hFD.trans hanc, ?_⟩
  exact hacc.imp_right fun ⟨k', hk', hacc', ht⟩ => ⟨x, k', hk', hacc', ht⟩

/-- Native service and receiving-cut committee budgets suffice for the first transfer. -/
theorem first_transfer_service_atWith
    {K : AC.CommitteeDict sp.n} {acini : Fin sp.n → AC.ACState sp.n}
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
    {B D : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hfl : AC.FastLockAt tr.projAC x c s D CV) (hBD : Anc (tr.HonestBlocksAt H) B D)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = s + 1)
    (hdelivery : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      (sp.ts s) (tr.time i) tr.projAC)
    (hFB : Anc (tr.HonestBlocksAt H) ell.frame.F B)
    (hfault : AC.FaultBoundK K s tr.projAC (H (tr.time i)) (tr.time i))
    (hf1 : 2 * (K.committee (s + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hviab : AC.ViableAtVote ell e (s + 1) B)
    (hearlier : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (s + 1) B) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg B :=
  AC.Growing.first_transfer_stored hac K
    (AC.CommitteePAt.upTo hac.localRun.time_mono hac.localRun.antitone hPK)
    (AC.CommitteeTAt.upTo hac.localRun.antitone hTK) hsize hx hfl hBD hy hc hs
    hdelivery
    (fastLock_carry_service_atWith hac hsync hcatch hm hx hy hfl hc hs (hFB.trans hBD))
    hfault hf1 hviab hearlier

/-- The regular fast transfer step with service and committee fault margins. -/
theorem first_transfer_service_at
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time} (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    {s : Nat} (hm : gbar g ≤ sp.ts s)
    {x y : Fin sp.n} {c i : Nat} (hx : x ∈ H (tr.time c)) (hy : y ∈ H (tr.time i))
    {B D : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hfl : AC.FastLockAt tr.projAC x c s D CV) (hBD : Anc (tr.HonestBlocksAt H) B D)
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) (hFB : Anc (tr.HonestBlocksAt H) ell.frame.F B)
    (hviab : AC.ViableAtVote ell e (s + 1) B)
    (hearlier : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (s + 1) B)
    (hK : CommitteeHalfUpTo tr H K g b) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  have hac := goldilocks_ac_projection_from hrun hnc
  have hr := (hac.upTo (hrun.time_nonneg i)).localRun
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hslot := (AC.castAt_specU hr.toU hy hc').2.1.symm.trans hs
  change sp.slot (tr.time i) = s + 1 at hslot
  have hprev : gbar g ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) := by
    rw [hslot, show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega]
    exact hm
  have hnext : sp.ts (s + 1 : Nat) ≤ tr.time i :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).2 (by rw [hslot])
  have hss : sp.ts s ≤ sp.ts (s + 1 : Nat) := (AC.ts_le_iff sp).2 (by omega)
  exact first_transfer_service_atWith hac hK.facts.hP
    (hK.facts.committeeTAt hrun hnc) hK.facts.hsize
    (service_syncACAt hrun hsvc le_rfl)
    (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
      service_catch_at hrun hcatch hw ha ht hy hc hi hanc) hm
    hx hy hfl hBD hc hs
    (service_syncACAt hrun hsvc ((AC.le_gbar g).trans hm))
    hFB
    (faultBoundK_of_service_at hK hrun hawake hnr hm (by linarith) (hrun.time_nonneg i) hprev hib)
    (hK.cs2 (s + 1) (hm.trans hss) (hnext.trans hib) _ (hrun.time_nonneg i) hib)
    hviab hearlier

/-- Finite service compares the receiver's merged votes with an independently honest writer. -/
theorem writer_merged_service_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time} (hsvc : ResetService tr H g ΔF b hold)
    {s : Nat} (hm : gbar g ≤ sp.ts s)
    {x y : Fin sp.n} {c i : Nat} (hx : x ∈ H (tr.time c)) (hy : y ∈ H (tr.time i))
    {ellx ell : ACLabel (goldilocksNode sp)}
    (hu : AC.UpdateAt tr.projAC x c s ellx) {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = s + 1) :
    ∀ v ∈ (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)).votes, v.slot = s →
      v ∈ (tr.projAC.state x c).pool s ∨
        v.val ∈ AC.equivocators {w | w ∈ (tr.projAC.state x c).pool s} :=
  AC.Growing.writer_merged (goldilocks_ac_projection_from hrun hnc) hx hu hy hc hs
    (service_syncACAt hrun hsvc ((AC.le_gbar g).trans hm))

end Consensus.Goldilocks.Healing.Growing.KernelProof

namespace Consensus.Goldilocks.Healing.PU

open AC (ACParams Payload gbar)
open Consensus.Goldilocks.Healing.Growing

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {hold : Time}

/-- Stored slow-window locks compare with the slow origin. -/
private theorem slow_live_locks_service_atWith
    {K : AC.CommitteeDict sp.n} {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt K tr.projAC H)
    (hsize : ∀ σ, (K.committee σ).ncard = sp.committeeSize)
    {g b : Time}
    (hservice : AC.Growing.ServiceWindowBefore H (tr.HonestBlocksAt H) g b tr.projAC)
    {x : Fin sp.n} {c s : Nat} (hx : x ∈ H (tr.time c))
    {D : AC.Blk sp.n (List (FG.Att sp.n))} (hsl : AC.SlowLockAt tr.projAC x c s D)
    (hcb : tr.time c ≤ b)
    (hm : gbar g ≤ sp.ts ((s : Int) - sp.k + 1))
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b)
    (hE : ∀ z k ev, k < i → z ∈ H (tr.time k) → AC.VoteAt tr.projAC z k ev →
      ev.msg.slot = s + 1 → AC.VoteExtends (tr.HonestBlocksAt H) ev.msg D)
    (hhalf : 2 * (K.committee (s + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize) :
    ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ell.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) L D := by
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hslot : sp.slot (tr.time i) = s + 1 :=
    ((AC.castAt_specU hr.localRun.toU hy hc').2.1).symm.trans hs
  apply AC.live_locks_of_stored_before hr K
    (AC.CommitteePAt.upTo hac.localRun.time_mono hac.localRun.antitone hPK _)
    hhalf hy hc' hs ?_ ?_
  · intro l hl hlive hle Y hY hYr
    change sp.slot (tr.time i) ≤ l.slot + sp.k at hlive
    rw [hslot] at hlive
    rw [Trace.upTo_state tr.projAC y (fun _ hk => hac.localRun.time_mono hk.le)] at hl
    have hri := (hac.upTo (hac.localRun.time_nonneg i)).localRun
    obtain ⟨L, hL, hLr, O, hLO, k, hki, CV, ho⟩ :=
      AC.lock_below_origin hri hac.vstart hy i l
        (by rwa [Trace.upTo_state tr.projAC y (fun _ hk => hac.localRun.time_mono hk.le)])
    obtain rfl : Y = L := hac.localRun.coherent.1 hY hL (hYr.trans hLr.symm)
    have hrx := (hac.upTo (hac.localRun.time_nonneg c)).localRun
    have hsl' : AC.SlowLockAt (tr.projAC.upTo (tr.time c)) x c s D := by
      obtain ⟨ellx, C, hu, hconf, hdeep⟩ := hsl
      refine ⟨ellx, C, (AC.upTo_updateAt hac.localRun.time_mono).mpr ⟨le_rfl, hu⟩, ?_, ?_⟩
      · rwa [Trace.upTo_state tr.projAC x (d := tr.time c) (i := c)
          (fun _ hk => hac.localRun.time_mono hk.le)]
      · simpa only [Trace.upTo_state tr.projAC x (d := tr.time c) (i := c)
          (fun _ hk => hac.localRun.time_mono hk.le),
          Trace.upTo_time] using hdeep
    obtain ⟨kx, R, CVx, hR, hDR⟩ := AC.slow_window_results hrx hac.vstart hx
      hsl' l.slot (by omega) hle
    obtain ⟨hkxc, hR⟩ := (AC.upTo_resultAt hac.localRun.time_mono).mp hR
    have hxk := hac.localRun.antitone hkxc hx
    have hj : g ≤ sp.ts l.slot := (AC.le_gbar g).trans
      (hm.trans ((AC.ts_le_iff sp).mpr (by omega)))
    have hreset : ∀ {z q j CV B}, z ∈ H (tr.time q) →
        AC.ResultAt tr.projAC z q j B CV →
        ∀ r ≤ q, tr.projAC.RestartAt z r → tr.time r ≤ sp.ts j := by
      rintro z q j CV B hz ⟨ell, hu, -, -⟩ r hr hrst
      exact Compose.update_restarts (hac.upTo (hac.localRun.time_nonneg q)).localRun hz
        ((AC.upTo_updateAt hac.localRun.time_mono).mpr ⟨le_rfl, hu⟩) r hr
        (ACTrace.upTo_restartAt.mpr ⟨hac.localRun.time_mono hr, hrst⟩)
    have hcomp : Compatible (tr.HonestBlocksAt H) O R := by
      rcases ho with ho | ho
      · obtain ⟨hkt, ho⟩ := (AC.upTo_resultAt hac.localRun.time_mono).mp ho
        exact AC.Growing.result_result_compatible_window_before_at hac
          hservice hj (hac.localRun.antitone hkt hy) hxk ho hR
          (hkt.trans hib) (hkxc.trans hcb)
          (hreset (hac.localRun.antitone hkt hy) ho) (hreset hxk hR)
      · obtain ⟨hkt, ho⟩ := (AC.upTo_optimisticLockAt hac.localRun.time_mono).mp ho
        obtain ⟨ellR, huR, hcR, hCVR⟩ := hR
        have hR : AC.ResultAt tr.projAC x kx l.slot R CVx := ⟨ellR, huR, hcR, hCVR⟩
        exact (AC.Growing.result_optimistic_compatible_window_before_at hac
          hservice hj hxk (hac.localRun.antitone hkt hy) hR ho
          (hkxc.trans hcb) (hkt.trans hib) (hreset hxk hR)
          (fun v hv => hPK.1 _ x hxk kx
            (fun _ hk => hac.localRun.time_mono hk.le) l.slot v hv) (hsize l.slot)).symm
    rcases hcomp with hcomp | hcomp
    · exact AC.anc_total hac.localRun.coherent (hLO.trans hcomp) hDR
    · exact AC.anc_total hac.localRun.coherent hLO (hDR.trans hcomp)
  · intro z hz k hki ev he hes
    obtain ⟨hkt, he⟩ := AC.upTo_voteAt.mp he
    exact hE z k ev hki (hac.localRun.antitone hkt hz) he hes

/-- The stock service and committee bounds instantiate native slow-lock comparison. -/
private theorem slow_live_locks_service_at
    {K : AC.CommitteeDict sp.n}
    (hrun : Growing.GoldilocksRun proposer dg H tr (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time}
    (hsvc : Healing.Growing.ResetService tr H g ΔF b hold)
    {x : Fin sp.n} {c s : Nat} (hx : x ∈ H (tr.time c))
    {D : AC.Blk sp.n (List (FG.Att sp.n))} (hsl : AC.SlowLockAt tr.projAC x c s D)
    (hm : gbar g ≤ sp.ts ((s : Int) - sp.k + 1))
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b)
    (hE : ∀ z k ev, k < i → z ∈ H (tr.time k) → AC.VoteAt tr.projAC z k ev →
      ev.msg.slot = s + 1 → AC.VoteExtends (tr.HonestBlocksAt H) ev.msg D)
    (hK : CommitteeHalfUpTo tr H K g b) :
    ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ell.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) L D := by
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  have hr := hac.upTo (hrun.time_nonneg i)
  have hslot : sp.slot (tr.time i) = s + 1 :=
    ((AC.castAt_specU hr.localRun.toU hy (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1).symm.trans hs
  have hgs : gbar g ≤ sp.ts (s + 1 : Nat) := hm.trans ((AC.ts_le_iff sp).mpr (by omega))
  have hsb : sp.ts (s + 1 : Nat) ≤ b :=
    ((AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).2 (by rw [hslot])).trans hib
  apply slow_live_locks_service_atWith hac hK.facts.hP hK.facts.hsize
    (b := max b (tr.time c)) ?_ hx hsl (le_max_right _ _) hm hy hc hs
    (hib.trans (le_max_left _ _)) hE
    (hK.cs2 (s + 1) hgs hsb _ (hrun.time_nonneg i) hib)
  constructor
  · intro x k v hx hv hk y j ell hy hj _ hdl
    exact (AC.messageServedBefore_iff _ _ _ _).mpr (Or.inl
      ((KernelProof.service_syncACAt hrun hsvc (lo := g) le_rfl).1
        x k v hx hv hk le_rfl y j ell hy hj hdl))
  · intro x k B hx hB hk y j ell hy hj _ hdl hanc
    exact (KernelProof.service_syncACAt hrun hsvc (lo := g) le_rfl).2
      x k B hx hB hk le_rfl y j ell hy hj hdl hanc

/-- Native regular writes propagate through first-slot votes. Slow writes compare
stored lock origins using service; fast writes use the first-transfer kernel. -/
theorem regular_next_votes_of_windowWitness_atWith
    {K : AC.CommitteeDict sp.n} {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt K tr.projAC H) (hTK : AC.CommitteeTAt K tr.projAC H)
    (hsize : ∀ s, (K.committee s).ncard = sp.committeeSize)
    {g b : Time} {s : Nat}
    (hsync : ∀ lo hi, g ≤ lo → hi ≤ b →
      SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) lo hi tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < gbar g + 2 * sp.Δ)
    (hg : gbar g ≤ sp.ts s)
    (hslow : gbar g ≤ sp.ts ((s : Int) - sp.k + 1))
    {D Q : AC.Blk sp.n (List (FG.Att sp.n))}
    {x : Fin sp.n} {c : Nat} (hx : x ∈ H (tr.time c))
    (horigin : (∃ CV, AC.FastUpdateAt tr.projAC x c s D CV) ∨
      AC.SlowLockAt tr.projAC x c s D)
    (hcb : tr.time c ≤ b)
    (hDQ : Anc (tr.HonestBlocksAt H) D Q)
    (hheld : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = s + 1 → tr.time i ≤ b →
      Q ∈ ell.frame.viableHeads ∧ Anc (tr.HonestBlocksAt H) ell.frame.F Q ∧
        e.readPoint.blockStamp Q.root < AC.ETime.of (AC.freeze sp (s + 1)))
    (hf : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = s + 1 → tr.time i ≤ b →
      AC.FaultBoundK K s tr.projAC (H (tr.time i)) (tr.time i) ∧
        2 * (K.committee (s + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize) :
    ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
      e.msg.slot = s + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg D := by
  have htransfer : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = s + 1 → tr.time i ≤ b →
      Anc (tr.HonestBlocksAt H) ell.frame.F D → AC.ViableAtVote ell e (s + 1) D →
      AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (s + 1) D →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D := by
    intro y i ell e hy hc hs hib hFD hv ih
    obtain ⟨hf0, hf1⟩ := hf y i ell e hy hc hs hib
    rcases horigin with ⟨CV, hfast⟩ | hsl
    · exact KernelProof.first_transfer_service_atWith hac hPK hTK hsize
        (hsync g _ le_rfl (by
          obtain ⟨ellx, C, hu, -, -, -⟩ := hfast
          have ht : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
          linarith [sp.toParams.hΔ])) hcatch hg hx hy (Or.inl hfast) .refl hc hs
        (hsync _ _ ((AC.le_gbar g).trans hg) hib) hFD hf0 hf1 hv ih
    · obtain ⟨ellx, C, hu, hconf, hsel⟩ := hsl
      have hres : AC.ResultAt tr.projAC x c s C _ := ⟨ellx, hu, hconf, rfl⟩
      have hPhi := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg c)).localRun
        hx ((Trace.upTo_callAt _).mpr ⟨le_rfl, hu.1⟩)
      have hDC := ((AC.deepest_mem hsel).1.1.2.2).mono hPhi.2
      have hdeadline (y : Fin sp.n) (j : Nat) (t : Time) :
          t ≤ tr.projAC.deadline y j t := by
        unfold ACTrace.deadline
        cases tr.projAC.lastWake y j with
        | bot => change t ≤ t + sp.Δ; linarith [sp.toParams.hΔ]
        | coe w =>
          change t ≤ max t w + sp.Δ
          linarith [le_max_left t w, sp.toParams.hΔ]
      have hservice :
          AC.Growing.ServiceWindowBefore H (tr.HonestBlocksAt H) g b tr.projAC := by
        constructor
        · intro z k v hz hv hk y j ell hy hj hdb hdl
          exact (AC.messageServedBefore_iff _ _ _ _).mpr
            (Or.inl ((hsync g (tr.time k) le_rfl ((hdeadline y j _).trans hdb)).1
              z k v hz hv hk le_rfl y j ell hy hj hdl))
        · intro z k B hz hB hk y j ell hy hj hdb hdl hanc
          exact (hsync g (tr.time k) le_rfl ((hdeadline y j _).trans hdb)).2
            z k B hz hB hk le_rfl y j ell hy hj hdl hanc
      exact AC.Growing.result_transfer_anc hac hx hres hDC hy hc hs
        (KernelProof.writer_carry_service_atWith hac (hsync g _ le_rfl (by
          have ht : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
          linarith [sp.toParams.hΔ])) hcatch hg
          hx hy (Or.inl hres) hc hs (hFD.trans hDC)) hv
        (slow_live_locks_service_atWith hac hPK hsize hservice hx
          ⟨ellx, C, hu, hconf, hsel⟩ hcb hslow hy hc hs hib
          (fun z k ev hki hz hv hs => ih z k hki hz ev hv hs) hf1)
        (AC.Growing.writer_merged hac hx hu hy hc hs
          (hsync _ _ ((AC.le_gbar g).trans hg) hib))
  apply Healing.Growing.UnanimousStep.next_votes_extend_of_viable_atWith hac
  · intro y i ell e hy hc hs hib _
    obtain ⟨hvQ, hFQ, hstamp⟩ := hheld y i ell e hy hc hs hib
    have hr := hac.upTo (hac.localRun.time_nonneg i)
    have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
    have hframe := (AC.frameIn_of_callAt hr.localRun hy hc'.1).1
    rcases Healing.witness_frame_of_held_atWith hac hy hc.1
      (hframe.viableHeads_subset hvQ) hvQ hFQ hDQ with hDF | ⟨hFD, -, hrootD, hQt, _, hDQf⟩
    · exact Or.inl hDF
    have hQdom : Q ∈ AC.voterBlockTree sp e.readPoint ell.frame (s + 1) :=
      ⟨hQt, Or.inl hstamp⟩
    have hdom := AC.voterBlockTree_ancU hr.localRun.toU hr.vstart hy hc'
    rw [hs] at hdom
    exact Or.inr ⟨hFD, Or.inl (Frame.mem_viableTree_iff.mpr
      ⟨hdom Q hQdom D hDQf, hrootD, Q, hQdom, hvQ, hDQf⟩)⟩
  · exact htransfer

/-- V-B8 over the fixed-maximum shadow window; the stock-window version remains open. -/
theorem regular_later_heads_at
    {g ΔF b : Time} {s₀ s N M : Nat} {isTop : Prop}
    {J D : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) (sp.ts N + sp.Δ) M isTop J)
    {K : AC.CommitteeDict sp.n}
    (hrun : Growing.GoldilocksRun proposer dg H tr (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) (hsvc : Healing.Growing.ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ sp.n - 1)
    (hcatch : Healing.Growing.CatchRun tr H g (2 * sp.Δ))
    (hnr : Healing.Growing.NoRestartAfter tr H (gbar g))
    (hwarm : s₀ + sp.k ≤ s) (hpos : 0 < s) (hs₀ : s₀ ≤ s - 1)
    (hm : gbar g + 4 * sp.Δ ≤ sp.ts s₀) (hsN : s + 2 ≤ N)
    (hmb : sp.ts N + sp.Δ ≤ b)
    {x : Fin sp.n} {c : Nat} (hx : x ∈ H (tr.time c))
    (horigin : (∃ CV, AC.FastUpdateAt tr.projAC x c s D CV) ∨
      AC.SlowLockAt tr.projAC x c s D) (hK : CommitteeHalfUpTo tr H K g b) :
    ∀ r, s + 1 ≤ r → r ≤ N →
      (∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → e.msg.slot = r →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg D) ∧
      (s + 2 ≤ r → ∀ y i ell, y ∈ H (tr.time i) → tr.projAC.CallAt y i ell →
        ell.call = .proposal → tr.time i = sp.ts r → ∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
          Anc (tr.HonestBlocksAt H) D d.head) := by
  have hΔ := sp.toParams.hΔ
  have hts {a b : Nat} (hab : a ≤ b) : sp.ts a ≤ sp.ts b :=
    (AC.ts_le_iff sp).mpr (by exact_mod_cast hab)
  have hstep (a : Nat) : sp.ts (a + 1 : Nat) = sp.ts a + 4 * sp.Δ := AC.ts_succ a
  have hsub {lo hi : Time} (hl : sp.ts s₀ ≤ lo) (hh : hi ≤ sp.ts N + sp.Δ) :
      Generic.FrameWindow tr H lo hi M isTop J := hframe.mono hl hh
  have h6 : sp.ts s + 6 * sp.Δ ≤ sp.ts N + sp.Δ := by
    have ht := hts hsN
    rw [show s + 2 = (s + 1) + 1 by omega, hstep, hstep] at ht
    linarith
  have hs₀s : s₀ ≤ s := by omega
  have hgs : gbar g ≤ sp.ts s := by have := hm.trans (hts hs₀s); linarith
  have hAC := Compose.Growing.goldilocks_ac_projection_from hrun hnc
  obtain ⟨C, CV, hres, hDC, htransfer⟩ : ∃ C CV, AC.ResultAt tr.projAC x c s C CV ∧
      Anc (tr.HonestBlocksAt H) D C ∧
      (∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
        e.msg.slot = s + 1 → tr.time i ≤ sp.ts s + 6 * sp.Δ →
        Anc (tr.HonestBlocksAt H) (Node.frame (tr.state y i)).F D →
        AC.ViableAtVote ell e (s + 1) D →
        (∀ z k ev, k < i → z ∈ H (tr.time k) → AC.VoteAt tr.projAC z k ev →
          ev.msg.slot = s + 1 → AC.VoteExtends (tr.HonestBlocksAt H) ev.msg D) →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg D) := by
    rcases horigin with ⟨CV, ell, C, hu, hconf, hsel, hCV⟩ | ⟨ell, C, hu, hconf, hsel⟩
    all_goals
      have hres : AC.ResultAt tr.projAC x c s C _ := ⟨ell, hu, hconf, rfl⟩
      have hDC := ((AC.deepest_mem hsel).1.1.2.2).mono
        (Compose.Growing.frameIn_at hrun hnc hx hu.1).2
      refine ⟨C, _, hres, hDC, fun y i ℓ e hy hc hs hib hFD hv ih => ?_⟩
      have hFD' : Anc (tr.HonestBlocksAt H) ℓ.frame.F D := by
        rwa [Compose.Growing.frame_of_projAC_at hrun hy hc.1]
    · exact KernelProof.first_transfer_service_at hrun hnc hsvc hawake hcatch hnr hgs
        hx hy (Or.inl ⟨ell, C, hu, hconf, hsel, hCV⟩) .refl hc hs
        (hib.trans (h6.trans hmb)) hFD' hv (fun z k hki hz e he hs => ih z k e hki hz he hs) hK
    · have hslow : gbar g ≤ sp.ts ((s : Int) - sp.k + 1) := by
        have hts := (AC.ts_le_iff sp).mpr (show (s₀ : Int) ≤ (s : Int) - sp.k + 1 by omega)
        linarith
      exact AC.Growing.result_transfer_anc hAC hx hres hDC hy hc hs
        (KernelProof.result_carry_service_at hrun hnc hsvc hcatch hgs hx hy hres hc hs
          (hFD'.trans hDC)) hv
        (slow_live_locks_service_at hrun hnc hsvc hx ⟨ell, C, hu, hconf, hsel⟩ hslow hy hc hs
          (hib.trans (h6.trans hmb)) ih hK)
        (KernelProof.writer_merged_service_at hrun hnc hsvc hgs hx hy hu hc hs)
  obtain ⟨z, q, hz, hqc, e, ⟨ell, hc, he⟩, -, hes, Q, hQU, hQr, hCQ⟩ :=
    Healing.Growing.KernelProof.result_honest_supporter_before_at hrun hnc hsvc hawake hf hcatch hnr
      (hm.trans (hts hs₀s)) hx hres (by
        obtain ⟨ell', hu, -, -⟩ := hres
        exact hu.2.2.1.trans_le (h6.trans hmb)) hK
  have hDQ := hDC.trans hCQ
  have hr := (hAC.upTo (hrun.time_nonneg q)).localRun
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc, he⟩
  have htq := AC.vote_time_leU hr.toU hz ⟨ell, hc'.1, he⟩
  have hslot := (AC.castAt_specU hr.toU hz hc').2.1.symm.trans hes
  change sp.slot (tr.time q) = s at hslot
  change tr.time q ≤ sp.ts (sp.slot (tr.time q)) + sp.Δ at htq
  rw [hslot] at htq
  have hqt : sp.ts s ≤ tr.time q :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg q) _).mpr (by rw [hslot])
  have hqhi : tr.time q ≤ sp.ts N + sp.Δ := by
    have := hts (show s ≤ N by omega)
    linarith
  obtain ⟨Hd, hHd, hHdr, hclass⟩ := vote_head_classification_of_service_at hframe
    hrun hnc hsvc hawake hf hcatch hnr hz ⟨hc, he⟩ hqhi (hqhi.trans hmb)
    (hes ▸ hwarm) (hes ▸ hpos) (hes ▸ hs₀) (by rw [hes]; exact hm.trans (hts hs₀))
    (by
      rw [hes]; simp only [AC.freeze]
      rw [show (s : Int) - 1 = ((s - 1 : Nat) : Int) by omega]
      have := hm.trans (hts hs₀)
      linarith) hK
  have hPhi := AC.frameIn_of_callU (hAC.upTo (hrun.time_nonneg q)).localRun.toU hz
    ((Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hc⟩)
  have hcoh := Compose.Growing.honestBlocksAt_coherent hrun hnc
  have hEQ : Hd = Q := hcoh.1 (hPhi.2 hHd) hQU (hHdr.trans hQr.symm)
  rw [hEQ] at hHd hclass
  rcases hclass with hv | ho
  · have hwindow := hsub (hts hs₀s) le_rfl
    have hQ := hHd
    rw [Compose.Growing.frame_of_projAC_at hrun hz hc, Node.frame_eq, Store.toFrame_tree] at hQ
    have hwit := Healing.Growing.early_witness_viable hrun hwindow hz hqt hqhi hc hv.2
    have hfin (y : Fin sp.n) (i : Nat) (hy : y ∈ H (tr.time i))
        (hlo : sp.ts s ≤ tr.time i) (hhi : tr.time i ≤ sp.ts N + sp.Δ) :=
      hwindow.finalized_below_descendant_at hrun hnc hy hz hz
        (sp.toParams.fg.faults_lt_quorum_margin
          (hf _ ((hrun.time_nonneg i).trans (le_max_left _ _))
            (max_le (hhi.trans hmb) (hqhi.trans hmb)))) hlo hhi hQ.1 hwit hQ.1 .refl
    have hw := Healing.windowWitness_of_frameWindow hrun hnc hwindow hz hQ.1 hwit
    have hnext : sp.ts (s + 1 : Nat) + sp.Δ ≤ sp.ts s + 6 * sp.Δ := by
      rw [hstep]
      linarith
    have hbase := Healing.Growing.next_votes_of_windowWitness_at hrun hnc hsvc hawake hf
      hcatch hgs hnext (h6.trans hmb) hz (by linarith) hc hHd
      (hw.mono le_rfl h6) (fun y i hy hlo hhi => hfin y i hy hlo (hhi.trans h6)) hDQ htransfer
    exact Shadow.PU.Growing.later_heads_of_windowWitness_at hrun hnc hsvc hawake hf
      hcatch hnr hgs hmb hz (by linarith) hc hHd hw hfin hDQ hbase hK
  · obtain ⟨hA, l, hl, hls, a, hai, D', CV', hza, hop, -, -, -, hQD⟩ := ho
    have hheads := Shadow.PU.Growing.optimistic_supporter_later_heads_at hframe hrun hnc
      hsvc hawake hf hcatch hnr hgs hs₀s (by omega) hmb
      hz hza ⟨hc, he⟩ hes hA (hes ▸ hop) (hQD.mono hPhi.2) hK
    intro r hrlo hrN
    constructor
    · intro y i ev hy hv hesv
      obtain ⟨W, hW, hWr, hQW⟩ := (hheads r hrlo hrN).1 y i ev hy hv hesv
      exact ⟨W, hW, hWr, hDQ.trans hQW⟩
    · intro _ y i ell' hy hc' hcall hti d pay hd
      exact hDQ.trans ((hheads r hrlo hrN).2 y i ell' hy hc' hcall hti d pay hd)

end Consensus.Goldilocks.Healing.PU

end
