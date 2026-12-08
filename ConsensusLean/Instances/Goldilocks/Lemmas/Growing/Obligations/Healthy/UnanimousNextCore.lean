module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Next
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Ancestry
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ServiceCarry
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.CarryServed
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Batch
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ETimeOrder
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Writer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.Frames
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.UnanimousStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.SeedCandidacy

public section

/-! # The slot after a unanimous slot, under growing faults: the cores

The cores of the growing unanimous next-slot helpers of `Healing/OperationalReports`. Each reads
the run, `ResetService`, `Catch(2Δ)` and `ḡ ≤ t_u`, with its remaining inputs explicit; none
reads a reset:

* `unanimous_next_vote_viable_core_at`: the unanimous proposal `P` is in the frozen viable tree of
  a slot-`(u+1)` cast, given the caster's own slot-`u` vote by `t_u + Δ`, its finalized tip
  below `P`, and viability of `P`;
* `unanimous_next_votes_extend_core_at`: every slot-`(u+1)` vote extends `P`, by strong induction
  on the vote's cut, with the batch counted at the voter's cut (every validator honest at
  `t_{u+1}` voted in slot `u` by `t_u + Δ`, and the fault bound at the cut).

The `ResetPremisesUpTo` forms are in `UnanimousNext`. Each node is honest at its own cut. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-! ### Prefix tools -/

/-- A block accepted before the freeze and above the voter’s finality is in the frozen tree. -/
theorem accepted_voter_tree_of_accept_at {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {k j s : Nat} (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y j ell e) (hs : e.msg.slot = s + 1) (hkj : k ≤ j)
    {P : AC.Blk sp.n (List (FG.Att sp.n))} (ha : tr.projAC.AcceptAt y k P)
    (ht : tr.time k < sp.ts s + 3 * sp.Δ) (hFP : Anc (tr.HonestBlocksAt H) ell.frame.F P) :
    P ∈ AC.voterBlockTree sp e.readPoint ell.frame (s + 1) := by
  have hd := hrun.time_nonneg j
  have hr := (Compose.goldilocks_ac_projection_from (hrun.upTo hd) (hnc.upTo _)).localRun
  have ha' : (tr.upTo (tr.time j)).projAC.AcceptAt y k P := by
    rw [RunTrace.upTo_projAC]
    exact (ACTrace.upTo_acceptAt (A := AC.goldilocksAC sp _)).mpr ⟨hrun.time_mono hkj, ha⟩
  have hP : P ∈ (tr.upTo (tr.time j)).HonestBlocks (H (tr.time j)) := by
    obtain ⟨ella, hca, _⟩ := id ha'
    exact (AC.frameIn_of_callAt hr hy hca).2 ((AC.accept_new sp hr hy ha').1 ella hca)
  exact Compose.accepted_voter_tree (hrun.upTo hd) (hnc.upTo _) hy
    (by rw [RunTrace.upTo_projAC]; exact AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)
    hs hP (Or.inr ⟨k, ha', ht⟩)
    (RunTrace.anc_upTo_of_right hrun.toLocalRun hnc hd hP hFP)

/-! ### Run-parametric cores

The AC run, AC synchrony over the slot, the catch-up transfer and the frame law
of honest calls replace the stock run, service and catch-up. -/

/-- **A later caller accepts the unanimous proposal before `t_u + 3Δ`**, from the
AC run, AC synchrony up to `t_u + 2Δ` and the catch-up transfer. -/
theorem unanimous_head_accepted_core_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {u : Nat}
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts u + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ tr.HonestBlocksAt H) (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hg : AC.gbar g ≤ sp.ts u)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ell : ACLabel (goldilocksNode sp)}
    (hcall : tr.projAC.CallAt y j ell) (hti : sp.ts u + 2 * sp.Δ ≤ tr.time j)
    (hjb : tr.time j ≤ b) (hnr : ∀ r ≤ j, tr.RestartAt y r → tr.time r ≤ AC.gbar g)
    (hvote : ∃ w q e', w ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC w q e' ∧ e'.msg.slot = u ∧
      tr.time q ≤ sp.ts u + sp.Δ)
    (hanc : Anc (tr.HonestBlocksAt H) ell.frame.F P) :
    ∃ k' ≤ j, tr.projAC.AcceptAt y k' P ∧ tr.time k' < sp.ts u + 3 * sp.Δ := by
  have hm := hac.localRun.time_mono
  have hΔ := sp.toParams.hΔ
  obtain ⟨w, q, e', hwq, ⟨ellv, hv⟩, hvs, hq⟩ := hvote
  have hqj : tr.time q ≤ tr.time j := by linarith
  have hrq := hac.upTo (hac.localRun.time_nonneg q)
  have hvq : AC.CastAt (tr.projAC.upTo (tr.time q)) w q ellv e' :=
    AC.upTo_castAt.mpr ⟨le_rfl, hv⟩
  obtain ⟨⟨Hd, hHd, he, _⟩, _⟩ := Compose.cast_head_fcRoot hrq.localRun hrq.vstart hwq hvq
  have hHdq := (AC.frameIn_of_callAt hrq.localRun hwq hvq.1).2 hHd
  obtain rfl : Hd = P := hac.localRun.coherent.1 hHdq hP
    (he.trans (hun w q e' hwq ⟨ellv, hv⟩ (hqj.trans hjb) hvs))
  obtain hz | ⟨k, hk, ha⟩ := AC.frame_genesis_or_acceptedU sp hrq.localRun.toU hwq hvq.1 Hd hHd
  · omega
  obtain ⟨hkq, ha⟩ := (ACTrace.upTo_acceptAt (A := AC.goldilocksAC sp _)).mp ha
  change tr.time k ≤ tr.time q at hkq
  have hwk := hac.localRun.antitone hkq hwq
  have hdl : ∀ c ≤ j, tr.projAC.deadline y c (tr.time k) ≤ max (tr.time k) (AC.gbar g) + sp.Δ :=
    fun c hcj => Compose.ac_deadline_le_of_restarts (T := tr.projAC) (c := c)
      (fun r hrc hrs => hnr r (hrc.trans hcj) (Compose.projAC_restartAt.mp hrs)) (tr.time k)
  by_cases hkg : AC.gbar g ≤ tr.time k
  · obtain ⟨k', hk'j, ha', hlt⟩ :=
      hsync.2 w k Hd hwk ha ((AC.le_gbar g).trans hkg)
        (by change tr.time k ≤ _; linarith) y j ell hy hcall
      ((hdl j le_rfl).trans (by
        change max (tr.time k) (AC.gbar g) + sp.Δ ≤ tr.time j
        rw [max_eq_left hkg]; linarith)) hanc
    change tr.time k' < tr.projAC.deadline y k' (tr.time k) at hlt
    have := hdl k' hk'j
    rw [max_eq_left hkg] at this
    exact ⟨k', hk'j, ha', by linarith⟩
  · obtain ⟨k', hk'j, ha', hlt⟩ := hcatch w k Hd hwk ha (not_le.mp hkg) y j ell hy
      hcall (by linarith) hanc
    exact ⟨k', hk'j, ha', by linarith⟩

/-- **The unanimous proposal is in the frozen viable tree of a later cast**: a slot-`(m+1)`
cast, `u ≤ m`, from the AC run, AC synchrony, catch-up and the frame law of honest calls. The
caster accepts `P` before `t_u + 3Δ`, before the freeze of slot `m + 1`. -/
theorem unanimous_later_vote_viable_core_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {u : Nat}
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts u + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    (hfr : ∀ y j ell, y ∈ H (tr.time j) → tr.projAC.CallAt y j ell →
      ell.frame = Node.frame (tr.state y j))
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ tr.HonestBlocksAt H) (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hg : AC.gbar g ≤ sp.ts u) {m : Nat} (hum : u ≤ m)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ell : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hcast : AC.CastAt tr.projAC y j ell e)
    (hs : e.msg.slot = m + 1) (hjb : tr.time j ≤ b)
    (hnr : ∀ r ≤ j, tr.RestartAt y r → tr.time r ≤ AC.gbar g)
    (hvote : ∃ w q e', w ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC w q e' ∧ e'.msg.slot = u ∧
      tr.time q ≤ sp.ts u + sp.Δ)
    (hroot : Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F P)
    (hviable : P ∈ (tr.state y j).fg.tree →
      (tr.state y j).fg.IsViable P) :
    Anc (tr.HonestBlocksAt H) ell.frame.F P ∧
      P ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (m + 1)) := by
  have hΔ := sp.toParams.hΔ
  have hrj := hac.upTo (hac.localRun.time_nonneg j)
  have hcj : AC.CastAt (tr.projAC.upTo (tr.time j)) y j ell e :=
    AC.upTo_castAt.mpr ⟨le_rfl, hcast⟩
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt hrj.localRun hy hcj.1
  have hfr' := hfr y j ell hy hcast.1
  have hanc : Anc (tr.HonestBlocksAt H) ell.frame.F P := by
    rw [hfr']
    exact hroot
  have hum' : sp.ts u ≤ sp.ts m := (AC.ts_le_iff sp).2 (by exact_mod_cast hum)
  have hti : sp.ts (m + 1 : Nat) ≤ tr.time j := by
    have h := (AC.castAt_specU hrj.localRun.toU hy hcj).2.1
    change e.msg.slot = sp.slot (tr.time j) at h
    have hnn : 0 ≤ tr.time j := hac.localRun.time_nonneg j
    exact (AC.ts_le_iff_le_slot sp hnn _).2 (by omega)
  obtain ⟨k', hk'j, ha', hk't⟩ := unanimous_head_accepted_core_atWith hac hsync hcatch hP
    hslot hu hun hg hy hcast.1 (by linarith [AC.ts_succ (sp := sp) m]) hjb hnr hvote hanc
  have hPt := Compose.Growing.SleepyKernel.accepted_voter_tree hrj.localRun hrj.vstart hy hcj
    hs hP (Or.inr ⟨k', (ACTrace.upTo_acceptAt (A := AC.goldilocksAC sp _)).mpr
      ⟨hac.localRun.time_mono hk'j, ha'⟩,
      lt_of_lt_of_le hk't (by linarith : sp.ts u + 3 * sp.Δ ≤ sp.ts m + 3 * sp.Δ)⟩) hanc
  have hroot' := ProtocolBlocks.Frame.anc_tree_of_anc_U hac.localRun.coherent
    hPhi hPhiU hPhi.rooted.1 hanc hPt.1
  refine ⟨hanc, Frame.mem_viableTree_iff.mpr ⟨hPt, hroot', P, hPt, ?_, .refl⟩⟩
  have hmem := hPt.1
  rw [hfr'] at hmem ⊢
  exact ⟨hmem.1, hmem.2, hviable hmem.1⟩

/-- **The unanimous proposal is in the frozen viable tree of a slot-`(u+1)` cast**,
from the AC run, AC synchrony, catch-up and the frame law of honest calls: the instance
`m = u` of `unanimous_later_vote_viable_core_atWith`. -/
theorem unanimous_next_vote_viable_core_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {u : Nat}
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts u + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    (hfr : ∀ y j ell, y ∈ H (tr.time j) → tr.projAC.CallAt y j ell →
      ell.frame = Node.frame (tr.state y j))
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ tr.HonestBlocksAt H) (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hg : AC.gbar g ≤ sp.ts u)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ell : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hcast : AC.CastAt tr.projAC y j ell e)
    (hs : e.msg.slot = u + 1) (hjb : tr.time j ≤ b)
    (hnr : ∀ r ≤ j, tr.RestartAt y r → tr.time r ≤ AC.gbar g)
    (hvote : ∃ w q e', w ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC w q e' ∧ e'.msg.slot = u ∧
      tr.time q ≤ sp.ts u + sp.Δ)
    (hroot : Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F P)
    (hviable : P ∈ (tr.state y j).fg.tree →
      (tr.state y j).fg.IsViable P) :
    Anc (tr.HonestBlocksAt H) ell.frame.F P ∧
      P ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (u + 1)) :=
  unanimous_later_vote_viable_core_atWith hac hsync hcatch hfr hP hslot hu hun hg le_rfl hy hcast
    hs hjb hnr hvote hroot hviable

/-! ### The frozen viable tree of the next slot -/

/-- **A later caller accepts the unanimous proposal before `t_u + 3Δ`**: a node honest at a call
from `t_u + 2Δ` on, with `P` above the call's `Σ.F`, accepted `P` before `t_u + 3Δ`, given a
slot-`u` vote by `t_u + Δ` of some node honest at it. The voter's acceptance of `P` reaches the
caller by relay from `g` on and by catch-up before `ḡ`. Only the caller's own restarts before the
call are bounded. -/
theorem unanimous_head_accepted_core_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hc : CatchRun tr H g (2 * sp.Δ)) {u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ tr.HonestBlocksAt H) (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hg : AC.gbar g ≤ sp.ts u)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ell : ACLabel (goldilocksNode sp)}
    (hcall : tr.projAC.CallAt y j ell) (hti : sp.ts u + 2 * sp.Δ ≤ tr.time j)
    (hjb : tr.time j ≤ b) (hnr : ∀ r ≤ j, tr.RestartAt y r → tr.time r ≤ AC.gbar g)
    (hvote : ∃ w q e', w ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC w q e' ∧ e'.msg.slot = u ∧
      tr.time q ≤ sp.ts u + sp.Δ)
    (hanc : Anc (tr.HonestBlocksAt H) ell.frame.F P) :
    ∃ k' ≤ j, tr.projAC.AcceptAt y k' P ∧ tr.time k' < sp.ts u + 3 * sp.Δ :=
  unanimous_head_accepted_core_atWith (Compose.Growing.goldilocks_ac_projection_from hrun hnc)
    (KernelProof.service_syncACAt hrun hsvc le_rfl)
    (fun _ _ _ hw ha ht _ _ _ hy' hc' hi' hanc' =>
      KernelProof.service_catch_at hrun hc hw ha ht hy' hc' hi' hanc')
    hP hslot hu hun hg hy hcall hti hjb hnr hvote hanc

/-- **The unanimous proposal is in the frozen viable tree of a slot-`(u+1)` cast** of a node
honest at it, given a slot-`u` vote by `t_u + Δ` of some node honest at it, the caster's
fork-choice root below `P`, and viability of `P` once `P` is held. The
caster accepts `P` before the freeze `t_u + 3Δ` (`unanimous_head_accepted_core_at`). Only the
caster's own restarts before the cast are bounded. -/
theorem unanimous_next_vote_viable_core_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hc : CatchRun tr H g (2 * sp.Δ)) {u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ tr.HonestBlocksAt H) (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hg : AC.gbar g ≤ sp.ts u)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) {ell : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hcast : AC.CastAt tr.projAC y j ell e)
    (hs : e.msg.slot = u + 1) (hjb : tr.time j ≤ b)
    (hnr : ∀ r ≤ j, tr.RestartAt y r → tr.time r ≤ AC.gbar g)
    (hvote : ∃ w q e', w ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC w q e' ∧ e'.msg.slot = u ∧
      tr.time q ≤ sp.ts u + sp.Δ)
    (hroot : Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F P)
    (hviable : P ∈ (tr.state y j).fg.tree →
      (tr.state y j).fg.IsViable P) :
    Anc (tr.HonestBlocksAt H) ell.frame.F P ∧
      P ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (u + 1)) :=
  unanimous_next_vote_viable_core_atWith (Compose.Growing.goldilocks_ac_projection_from hrun hnc)
    (KernelProof.service_syncACAt hrun hsvc le_rfl)
    (fun _ _ _ hw ha ht _ _ _ hy' hc' hi' hanc' =>
      KernelProof.service_catch_at hrun hc hw ha ht hy' hc' hi' hanc')
    (fun _ _ _ hy' hc' => Outcome.frame_of_call hrun hy' hc')
    hP hslot hu hun hg hy hcast hs hjb hnr hvote hroot hviable


/-! ### Every slot-`(u+1)` vote extends `P` -/

/-- Run-parametric form of `extend_next_votes_core_at`: the AC run, AC synchrony up to
`t_m + 2Δ` and catch-up replace the stock run, service and catch-up; a cast may also have `P`
at or below its finalized block. -/
theorem extend_next_votes_core_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini) {m : Nat}
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts m + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hext : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    (hg : AC.gbar g ≤ sp.ts m) {K : AC.CommitteeDict sp.n}
    (hPK : AC.CommitteePAt K tr.projAC H) (hTK : AC.CommitteeTAt K tr.projAC H)
    (hsize : ∀ σ, (K.committee σ).ncard = sp.committeeSize)
    (hvotes : ∀ x, x ∈ H (sp.ts (m + 1 : Nat)) → x ∈ K.committee m → ∃ q e,
      AC.VoteAt tr.projAC x q e ∧ e.msg.slot = m ∧ tr.time q ≤ sp.ts m + sp.Δ)
    (hfault : ∀ i, sp.ts (m + 1 : Nat) ≤ tr.time i → tr.time i ≤ b →
      AC.FaultBoundK K m tr.projAC (H (tr.time i)) (tr.time i))
    (hcs2 : ∀ i, sp.ts (m + 1 : Nat) ≤ tr.time i → tr.time i ≤ b →
      2 * (K.committee (m + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hcast : ∀ y j ell e, y ∈ H (tr.time j) → AC.CastAt tr.projAC y j ell e →
      e.msg.slot = m + 1 → tr.time j ≤ b →
      (∀ x q e', q < j → x ∈ H (tr.time q) → AC.VoteAt tr.projAC x q e' →
        e'.msg.slot = m + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg P) →
      Anc (tr.HonestBlocksAt H) P ell.frame.F ∨
        (Anc (tr.HonestBlocksAt H) ell.frame.F P ∧ AC.ViableAtVote ell e (m + 1) P)) :
    ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = m + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P := by
  apply UnanimousStep.next_votes_extend_of_viable_atWith hac
  · intro y j ell e hy hc' hs hjb ih
    exact hcast y j ell e hy hc' hs hjb fun x q e' hq hx hv hvs => ih x q hq hx e' hv hvs
  · intro y j ell e hy hc' hs hjb hFP hvi ih
    have htime : sp.ts (m + 1 : Nat) ≤ tr.time j := by
      have hrj := hac.upTo (hac.localRun.time_nonneg j)
      have h := (AC.castAt_specU hrj.localRun.toU hy
        (AC.upTo_castAt.mpr ⟨le_rfl, hc'⟩)).2.1
      change e.msg.slot = sp.slot (tr.time j) at h
      have hnn : 0 ≤ tr.time j := hac.localRun.time_nonneg j
      exact (AC.ts_le_iff_le_slot sp hnn _).2 (by omega)
    exact UnanimousStep.next_vote_of_batch_atWith hac hsync hcatch hext hg hPK hTK hsize hy hc'
      hs hjb (fun x hx => hvotes x (hac.localRun.antitone htime hx.2) hx.1)
      (hfault j htime hjb) (hcs2 j htime hjb) hFP hvi ih

/-- Extend an already established prefix through the next slot, using viability at each cast. -/
theorem extend_next_votes_core_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hc : CatchRun tr H g (2 * sp.Δ)) {m : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hext : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P)
    (hg : AC.gbar g ≤ sp.ts m) {K : AC.CommitteeDict sp.n}
    (hPK : AC.CommitteePAt K tr.projAC H) (hTK : AC.CommitteeTAt K tr.projAC H)
    (hsize : ∀ σ, (K.committee σ).ncard = sp.committeeSize)
    (hvotes : ∀ x, x ∈ H (sp.ts (m + 1 : Nat)) → x ∈ K.committee m → ∃ q e,
      AC.VoteAt tr.projAC x q e ∧ e.msg.slot = m ∧ tr.time q ≤ sp.ts m + sp.Δ)
    (hfault : ∀ i, sp.ts (m + 1 : Nat) ≤ tr.time i → tr.time i ≤ b →
      AC.FaultBoundK K m tr.projAC (H (tr.time i)) (tr.time i))
    (hcs2 : ∀ i, sp.ts (m + 1 : Nat) ≤ tr.time i → tr.time i ≤ b →
      2 * (K.committee (m + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hcast : ∀ y j ell e, y ∈ H (tr.time j) → AC.CastAt tr.projAC y j ell e →
      e.msg.slot = m + 1 → tr.time j ≤ b →
      (∀ x q e', q < j → x ∈ H (tr.time q) → AC.VoteAt tr.projAC x q e' →
        e'.msg.slot = m + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg P) →
      Anc (tr.HonestBlocksAt H) ell.frame.F P ∧ AC.ViableAtVote ell e (m + 1) P) :
    ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = m + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P :=
  extend_next_votes_core_atWith (Compose.Growing.goldilocks_ac_projection_from hrun hnc)
    (KernelProof.service_syncACAt hrun hsvc le_rfl)
    (fun _ _ _ hw ha ht _ _ _ hy' hc' hi' hanc' =>
      KernelProof.service_catch_at hrun hc hw ha ht hy' hc' hi' hanc')
    hext hg hPK hTK hsize hvotes hfault hcs2
    fun y j ell e hy hc' hs hjb hearlier => Or.inr (hcast y j ell e hy hc' hs hjb hearlier)


/-- Run-parametric form of `unanimous_next_votes_extend_core_at`: the AC run, AC
synchrony up to `t_u + 2Δ`, catch-up and the frame law of honest calls replace the
stock run, service and catch-up. -/
theorem unanimous_next_votes_extend_core_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {u : Nat}
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts u + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    (hfr : ∀ y j ell, y ∈ H (tr.time j) → tr.projAC.CallAt y j ell →
      ell.frame = Node.frame (tr.state y j))
    {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ tr.HonestBlocksAt H) (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hg : AC.gbar g ≤ sp.ts u) {K : AC.CommitteeDict sp.n}
    (hPK : AC.CommitteePAt K tr.projAC H) (hTK : AC.CommitteeTAt K tr.projAC H)
    (hsize : ∀ σ, (K.committee σ).ncard = sp.committeeSize)
    (hnr : ∀ y k, y ∈ H (tr.time k) → tr.RestartAt y k → tr.time k ≤ b →
      tr.time k ≤ AC.gbar g)
    (hwit : ∃ w q e', w ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC w q e' ∧ e'.msg.slot = u ∧
      tr.time q ≤ sp.ts u + sp.Δ)
    (hvotes : ∀ x, x ∈ H (sp.ts (u + 1 : Nat)) → x ∈ K.committee u → ∃ q e,
      AC.VoteAt tr.projAC x q e ∧ e.msg.slot = u ∧ tr.time q ≤ sp.ts u + sp.Δ)
    (hfault : ∀ i, sp.ts (u + 1 : Nat) ≤ tr.time i → tr.time i ≤ b →
      AC.FaultBoundK K u tr.projAC (H (tr.time i)) (tr.time i))
    (hcs2 : ∀ i, sp.ts (u + 1 : Nat) ≤ tr.time i → tr.time i ≤ b →
      2 * (K.committee (u + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hroot : ∀ y j ell e, y ∈ H (tr.time j) → AC.CastAt tr.projAC y j ell e →
      e.msg.slot = u + 1 → tr.time j ≤ b →
        Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F P)
    (hviable : ∀ y j ell e, y ∈ H (tr.time j) → AC.CastAt tr.projAC y j ell e →
      e.msg.slot = u + 1 → tr.time j ≤ b → P ∈ (tr.state y j).fg.tree →
      (tr.state y j).fg.IsViable P) :
    ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P := by
  apply UnanimousStep.next_votes_extend_of_viable_atWith hac
  · intro y j ell e hy hcast hs hjb _
    obtain ⟨hFP, hvi⟩ := unanimous_next_vote_viable_core_atWith hac hsync hcatch hfr hP hslot
      hu hun hg hy hcast hs hjb
      (fun r hrj hrs => hnr y r (hac.localRun.antitone (hac.localRun.time_mono hrj) hy) hrs
        ((hac.localRun.time_mono hrj).trans hjb)) hwit (hroot y j ell e hy hcast hs hjb)
      (hviable y j ell e hy hcast hs hjb)
    exact Or.inr ⟨hFP, Or.inl hvi⟩
  · intro y j ell e hy hcast hs hjb hFP hvi ih
    have htime : sp.ts (u + 1 : Nat) ≤ tr.time j := by
      have hrj := hac.upTo (hac.localRun.time_nonneg j)
      have h := (AC.castAt_specU hrj.localRun.toU hy
        (AC.upTo_castAt.mpr ⟨le_rfl, hcast⟩)).2.1
      change e.msg.slot = sp.slot (tr.time j) at h
      have hnn : 0 ≤ tr.time j := hac.localRun.time_nonneg j
      exact (AC.ts_le_iff_le_slot sp hnn _).2 (by omega)
    exact UnanimousStep.next_vote_of_batch_atWith hac hsync hcatch
      (fun x q e hx hv hqb hs' => ⟨P, hP, (hun x q e hx hv hqb hs').symm, .refl⟩)
      hg hPK hTK hsize hy hcast hs hjb
      (fun x hx => hvotes x (hac.localRun.antitone htime hx.2) hx.1)
      (hfault j htime hjb) (hcs2 j htime hjb) hFP hvi ih

/-- **Every slot-`(u+1)` vote of a node honest at it extends the unanimous proposal `P`**, by
strong induction on the vote's cut. The batch is counted at the voter's cut among the slot-`u`
committee: its members honest at `t_{u+1}` voted in slot `u` by `t_u + Δ` (`hvotes`), and CS at the
cut (`hfault`) leaves more than half of the committee honest then; CS2 bounds the slot-`(u+1)`
committee (`hcs2`). One slot-`u` vote by `t_u + Δ` (`hwit`) puts `P` in every caster's frame. The
finalized tip and proposal viability of each cast (`hroot`, `hviable`) are inputs. -/
theorem unanimous_next_votes_extend_core_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) (hsvc : ResetService tr H g ΔF b hold)
    (hc : CatchRun tr H g (2 * sp.Δ)) {u : Nat} {P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hP : P ∈ tr.HonestBlocksAt H) (hslot : P.slot = u) (hu : 0 < u)
    (hun : ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u → e.msg.head = P.root)
    (hg : AC.gbar g ≤ sp.ts u) {K : AC.CommitteeDict sp.n}
    (hPK : AC.CommitteePAt K tr.projAC H) (hTK : AC.CommitteeTAt K tr.projAC H)
    (hsize : ∀ σ, (K.committee σ).ncard = sp.committeeSize)
    (hnr : ∀ y k, y ∈ H (tr.time k) → tr.RestartAt y k → tr.time k ≤ b →
      tr.time k ≤ AC.gbar g)
    (hwit : ∃ w q e', w ∈ H (tr.time q) ∧ AC.VoteAt tr.projAC w q e' ∧ e'.msg.slot = u ∧
      tr.time q ≤ sp.ts u + sp.Δ)
    (hvotes : ∀ x, x ∈ H (sp.ts (u + 1 : Nat)) → x ∈ K.committee u → ∃ q e,
      AC.VoteAt tr.projAC x q e ∧ e.msg.slot = u ∧ tr.time q ≤ sp.ts u + sp.Δ)
    (hfault : ∀ i, sp.ts (u + 1 : Nat) ≤ tr.time i → tr.time i ≤ b →
      AC.FaultBoundK K u tr.projAC (H (tr.time i)) (tr.time i))
    (hcs2 : ∀ i, sp.ts (u + 1 : Nat) ≤ tr.time i → tr.time i ≤ b →
      2 * (K.committee (u + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hroot : ∀ y j ell e, y ∈ H (tr.time j) → AC.CastAt tr.projAC y j ell e →
      e.msg.slot = u + 1 → tr.time j ≤ b →
        Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F P)
    (hviable : ∀ y j ell e, y ∈ H (tr.time j) → AC.CastAt tr.projAC y j ell e →
      e.msg.slot = u + 1 → tr.time j ≤ b → P ∈ (tr.state y j).fg.tree →
      (tr.state y j).fg.IsViable P) :
    ∀ y j e, y ∈ H (tr.time j) → AC.VoteAt tr.projAC y j e → tr.time j ≤ b →
      e.msg.slot = u + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg P :=
  unanimous_next_votes_extend_core_atWith (Compose.Growing.goldilocks_ac_projection_from hrun hnc)
    (KernelProof.service_syncACAt hrun hsvc le_rfl)
    (fun _ _ _ hw ha ht _ _ _ hy' hc' hi' hanc' =>
      KernelProof.service_catch_at hrun hc hw ha ht hy' hc' hi' hanc')
    (fun _ _ _ hy' hc' => Outcome.frame_of_call hrun hy' hc')
    hP hslot hu hun hg hPK hTK hsize hnr hwit hvotes hfault hcs2 hroot hviable

end Consensus.Goldilocks.Healing.Growing

end
