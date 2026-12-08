module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeLockHistory
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalCut
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AnchorPrefixKernel
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Ready
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.ExpiryFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeHealthyPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewAgree
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.WitnessFamily
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.EarlyWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FullFrameWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesLocal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalPath
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.ParentStop
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeNextVotes
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Interface
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.FGProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativePriorVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeFinalizedHead
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeConfirmationHistory
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ReportFollow
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Lemmas.Tactic.Linarith

-- Warm unanimity, the next-slot producer and warm selection share the private
-- deadline-cast suppliers of this module, so they stay with them; the warm held-lock
-- compatibility composes those three results and stays beside them.
set_option linter.style.longFile 1900

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Separate the causal current-slot argument from the older-lock transport.
The latter is supplied by the selected frame window, not by vote unanimity. -/
private theorem vote_anchor_below_of_earlier_heads
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e)
    (hP : AC.CommitteeP (voteK S epochOf rho)
      ((projectedTrace S epochOf rho hn).projAC.upTo ((projectedTrace S epochOf rho hn).time i))
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)})
    (hf : 4 * ((voteK S epochOf rho).committee e.msg.slot ∩
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)}ᶜ).ncard <
        3 * (S.params (pubOf E) hn).committeeSize)
    {B : Blk (S.params (pubOf E) hn)} (hB : B ∈ ell.frame.viableHeads)
    (hIH : ∀ x j e', j < i →
      rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e' →
      e'.msg.slot = e.msg.slot → e'.msg.head = B.root)
    (holder : ∀ l ∈ e.readPoint.locks, e.msg.slot ≤ l.slot + (S.params (pubOf E) hn).k →
      l.slot < e.msg.slot → ∀ L ∈ ell.frame.tree, L.root = l.block →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) L B) :
    Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
      (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ell.frame
        ((projectedTrace S epochOf rho hn).time i)) B := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  let H := fun t => {x | rho.key x ∉ rho.faultyAt t}
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hPhi := AC.frameIn_of_callAt hr.localRun hy hc'.1
  have hBt := hPhi.1.viableHeads_subset hB
  have hBU := hPhi.2 hBt
  have hfB := (hPhi.1.rooted.2 B hBt).mono hPhi.2
  have hlk : ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ell.frame ((tr).time i),
      Anc ((tr).HonestBlocksAt H) L B := by
    intro L hL
    obtain ⟨l, hl, C, hC, hCr, hlive, rfl⟩ := AC.mem_liveLockBlocks_of_wf hPhi.1
      (AC.castAt_readPoint_locksWF hr.localRun hac.vstart hy hc') hL
    have hs := (AC.castAt_specU hr.localRun.toU hy hc').2.1
    have hrecent : e.msg.slot ≤ l.slot + (sp).k := by
      rw [hs]
      exact hlive
    have hcap : l.slot ≤ e.msg.slot := by
      have h := AC.readPoint_lock_slot_leU hr.localRun.toU hac.vstart hy hc' l hl
      simpa only [← hs] using h
    have hCB : Anc ((tr).HonestBlocksAt H) C B := by
      rcases lt_or_eq_of_le hcap with hold | heq
      · exact holder l hl hrecent hold C hC hCr
      · exact projectedTrace_current_read_lock_below_of_earlier_heads S epochOf rho hn
          hv hcol hy hc hl heq hP hf hBU hIH (hPhi.2 hC) hCr
    exact ((AC.viableAncestor_anc hPhi.1 hC).2.mono hPhi.2).trans hCB
  rcases AC.getAnchor_mem_union (Φ := ell.frame) e.readPoint ((tr).time i) with h | h
  · exact hlk _ h
  · exact (Set.mem_singleton_iff.mp h) ▸ hfB

private theorem proposal_unique_before_hold
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {u : Nat} (hu : 0 < u) {B : Blk (S.params (pubOf E) hn)}
    {z : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) z q a B)
    (hta : (projectedTrace S epochOf rho hn).time a = (S.params (pubOf E) hn).ts u)
    (hBs : B.slot = u)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ))
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn u)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y i ell)
    (hti : (projectedTrace S epochOf rho hn).time i ≤
      (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ)
    {C : Blk (S.params (pubOf E) hn)} (hC : C ∈ ell.frame.tree) (hCs : C.slot = u) :
    C = B := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  let H := fun t => {x | rho.key x ∉ rho.faultyAt t}
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hat : (tr).time a = (sp).ts B.slot := by simpa only [hBs] using hta
  have hhon := ownProposalAt_honestProposal S epochOf rho hn ho hat
  obtain ⟨ip, lp, d, pay, hcp, hcall, hpay, htime, hparent, hslot, hprop,
    hpayload, j, hqj, hacc, hjt⟩ := hhon
  obtain ⟨ellB, hj, hb⟩ := hacc
  change (tr).time j = (sp).ts B.slot at hjt
  have hzt : z ∈ H ((tr).time j) := by
    rw [hjt, hBs]
    exact hac.localRun.antitone (le_add_of_nonneg_right (sp).toParams.hΔ.le) hz
  have hr := hac.upTo (hac.localRun.time_nonneg j)
  have hj' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hj⟩
  have hBj := (AC.accept_new sp hr.localRun hzt ⟨ellB, hj', hb⟩).1 ellB hj'
  have hCg : C.root ≠ (sp).genesisRoot := by
    intro hg
    have hPhi := AC.frameIn_of_callAt
      (hac.upTo (hac.localRun.time_nonneg i)).localRun hy
      ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩)
    have hgen : (sp).toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈
        ((tr).HonestBlocksAt H) := by
      refine ⟨y, i, (tr).time i, hac.localRun.time_nonneg i,
        fun k hk => hac.localRun.time_mono hk.le, hy, ?_⟩
      rw [projectedTrace_state, project_eq]
      exact genesis_held (nativeTrace_store_reachable S epochOf rho hn y i)
    have he := hac.localRun.coherent.1 (hPhi.2 hC) hgen hg
    have hzero := congrArg Block.slot he
    simp only [Params.genesisBlock] at hzero
    omega
  have hCp := hac.honest.proposer C ⟨y, i, ell, hy, hc, hC⟩ hCg
  have hmax : max ((tr).time i) ((tr).time j) ≤ (sp).ts u + (sp).Δ := by
    apply max_le hti
    rw [hjt, hBs]
    exact le_add_of_nonneg_right (sp).toParams.hΔ.le
  exact hac.honest.one_block y i ell C z j ellB B hy hc hC hzt hj hBj
    (by rw [hCp, hCs, ← hdes]; exact hac.localRun.antitone hmax hz)
    (by rw [hCp, hCs, hprop, hdes]) (hCs.trans hBs.symm)

/-- Before the vote deadline `ts u + Δ`, every honest slot-`u` vote heads the
actual proposal `B` of the designated proposer, honest through `ts u + Δ`. -/
theorem projectedTrace_early_vote_head_eq
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {u : Nat} (hu : 0 < u) {B : Blk (S.params (pubOf E) hn)}
    {z : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) z q a B)
    (hta : (projectedTrace S epochOf rho hn).time a = (S.params (pubOf E) hn).ts u)
    (hBs : B.slot = u)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ))
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn u)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hvot : AC.VoteAt (projectedTrace S epochOf rho hn).projAC y i e)
    (hes : e.msg.slot = u)
    (hearly : (projectedTrace S epochOf rho hn).time i <
      (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ) :
    e.msg.head = B.root := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  obtain ⟨ell, hc⟩ := hvot
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  obtain ⟨C, hC, hCs, hhead⟩ := AC.cast_proposalU hr.localRun.toU hy hc' (hes ▸ hearly)
  have heq := proposal_unique_before_hold S epochOf rho hn hv hcol hu ho hta hBs hz hdes
    hy hc.1 hearly.le hC (hCs.trans hes)
  exact heq ▸ hhead

private theorem frame_relay
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) {g : Time}
    (hsync : SyncACAt (goldilocksNode (S.params (pubOf E) hn))
      (fun t => {x | rho.key x ∉ rho.faultyAt t})
      ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) g rho.horizon
      (projectedTrace S epochOf rho hn).projAC)
    (hcatch : ∀ w kw B, rho.key w ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time kw) →
      (projectedTrace S epochOf rho hn).projAC.AcceptAt w kw B →
      (projectedTrace S epochOf rho hn).time kw < AC.gbar g → ∀ y i ell,
      rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell →
      AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time i →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) ell.frame.F B →
      ∃ k ≤ i, (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B ∧
        (projectedTrace S epochOf rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ)
    {x y : Fin (Fintype.card V)} {a i : Nat}
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a))
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ella ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (ha : (projectedTrace S epochOf rho hn).projAC.CallAt x a ella)
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y i ell)
    {B : Blk (S.params (pubOf E) hn)} (hB : B ∈ ella.frame.tree)
    (hg : AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time i)
    (hai : (projectedTrace S epochOf rho hn).time a + (S.params (pubOf E) hn).Δ ≤
      (projectedTrace S epochOf rho hn).time i)
    (hah : (projectedTrace S epochOf rho hn).time a ≤ rho.horizon)
    (hrs : ∀ k ≤ i, (projectedTrace S epochOf rho hn).projAC.RestartAt y k →
      (projectedTrace S epochOf rho hn).time k ≤ AC.gbar g)
    (hFB : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t})) ell.frame.F B) : B ∈ ell.frame.tree := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hra := hac.upTo (hac.localRun.time_nonneg a)
  have hri := hac.upTo (hac.localRun.time_nonneg i)
  have ha' := (Trace.upTo_callAt _).mpr ⟨le_rfl, ha⟩
  have hc' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  have hPhi := AC.frameIn_of_callAt hri.localRun hy hc'
  have hPa := AC.frameIn_of_callAt hra.localRun hx ha'
  by_cases hBg : B.root = (sp).genesisRoot
  · obtain ⟨G, hG, hGr, hGp⟩ := AC.genesis_mem_of_callU sp hri.localRun.toU hy i ell hc'
    have he := hac.localRun.coherent.1 (hPa.2 hB) hG (hBg.trans hGr.symm)
    subst B
    rcases Relation.ReflTransGen.cases_tail hFB with heq | ⟨C, _, hpar⟩
    · exact heq ▸ hPhi.1.rooted.1
    · exact (Option.some_ne_none _ (hpar.2.2.symm.trans hGp)).elim
  · have hheld : B ∈ ((nativeTrace S epochOf rho hn).state x a).fg.tree := by
      have h := hB
      rw [nativeACTrace_frame_eq S epochOf rho hn
        (by rwa [← projectedTrace_projAC])] at h
      exact h.1
    obtain ⟨k, hka, hk⟩ := nativeTrace_held_origin S epochOf rho hn x a hheld hBg
    have hk' : (tr).CallAt x k (.fg (.block B true)) :=
      (projectedTrace_callAt S epochOf rho hn _ _ _).mpr hk
    obtain ⟨hacc, htime⟩ := projected_accept_ac_next S epochOf rho hn hk'
    have hkt : (tr).time (k + 1) ≤ (tr).time a := hac.localRun.time_mono hka
    have hxk := hac.localRun.antitone hkt hx
    have accepted : ∃ q ≤ i, (tr).projAC.AcceptAt y q B := by
      by_cases hkg : AC.gbar g ≤ (tr).time (k + 1)
      · have hdl : (tr).projAC.deadline y i ((tr).time (k + 1)) ≤
            (tr).time (k + 1) + (sp).Δ := by
          have h := Compose.ac_deadline_le_of_restarts (T := (tr).projAC)
            (fun r hr hrs' => hrs r hr hrs') ((tr).time (k + 1))
          change _ ≤ max ((tr).time (k + 1)) (AC.gbar g) + (sp).Δ at h
          simpa only [max_eq_left hkg] using h
        have htΔ : (tr).time (k + 1) + (sp).Δ ≤ (tr).time a + (sp).Δ := by
          simpa only [add_comm] using add_le_add_right hkt (sp).Δ
        obtain ⟨q, hqi, hq, _⟩ := hsync.2 x (k + 1) B hxk hacc
          ((AC.le_gbar g).trans hkg) (hkt.trans hah) y i ell hy hc
          (hdl.trans (htΔ.trans hai)) hFB
        exact ⟨q, hqi, hq⟩
      · obtain ⟨q, hqi, hq, _⟩ := hcatch x (k + 1) B hxk hacc (lt_of_not_ge hkg)
          y i ell hy hc hg hFB
        exact ⟨q, hqi, hq⟩
    obtain ⟨q, hqi, hq⟩ := accepted
    exact AC.mem_tree_of_acceptAtU sp hri.localRun.toU hy
      (ACTrace.upTo_acceptAt.mpr ⟨hac.localRun.time_mono hqi, hq⟩) hqi hc' hFB

private theorem proposal_frozen_viable
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y i ell)
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    {B : Blk (S.params (pubOf E) hn)} (hB : B ∈ ell.frame.viableHeads)
    (hBs : B.slot = e.msg.slot) :
    B ∈ ell.frame.viableTree
      (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame e.msg.slot) := by
  let sp := S.params (pubOf E) hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  have hPhi := (AC.frameIn_of_callAt hr.localRun hy
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩)).1
  have hBt := hPhi.viableHeads_subset hB
  have hdom : B ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot :=
    ⟨hBt, Or.inr ⟨B, hBt, hBs, .refl⟩⟩
  exact Frame.mem_viableTree_iff.mpr
    ⟨hdom, hPhi.rooted.2 B hBt, B, hdom, hB, .refl⟩

private theorem proposal_views_agree
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) {g : Time}
    (hsync : SyncACAt (goldilocksNode (S.params (pubOf E) hn))
      (fun t => {x | rho.key x ∉ rho.faultyAt t})
      ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) g rho.horizon
      (projectedTrace S epochOf rho hn).projAC)
    (hcatch : ∀ w kw B, rho.key w ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time kw) →
      (projectedTrace S epochOf rho hn).projAC.AcceptAt w kw B →
      (projectedTrace S epochOf rho hn).time kw < AC.gbar g → ∀ y i ell,
      rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell →
      AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time i →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) ell.frame.F B →
      ∃ k ≤ i, (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B ∧
        (projectedTrace S epochOf rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ)
    {z y : Fin (Fintype.card V)} {ip i : Nat}
    (hnr : ∀ y k, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y k →
      (projectedTrace S epochOf rho hn).time k ≤ (projectedTrace S epochOf rho hn).time i →
      (projectedTrace S epochOf rho hn).time k ≤ AC.gbar g)
    {s : Nat} (hm : AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s)
    {ellp ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {pay : AC.Payload (Fintype.card V)}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hp : AC.ProposalAt (projectedTrace S epochOf rho hn).projAC z ip ellp pay)
    (htp : (projectedTrace S epochOf rho hn).time ip = (S.params (pubOf E) hn).ts (s + 1 : Nat))
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn (s + 1))
    (hc : AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e) (hes : e.msg.slot = s + 1)
    (hdeadline : (projectedTrace S epochOf rho hn).time i =
      (S.params (pubOf E) hn).ts (s + 1 : Nat) + (S.params (pubOf E) hn).Δ)
    {B : Blk (S.params (pubOf E) hn)} (hB : B ∈ ell.frame.tree) (hBs : B.slot = s + 1)
    (hpay : B.acPayload = pay) (hih : (projectedTrace S epochOf rho hn).time i ≤ rho.horizon)
    (hS : AC.HealthyBaseUpTo (voteK S epochOf rho)
      ((projectedTrace S epochOf rho hn).projAC.upTo ((projectedTrace S epochOf rho hn).time i))
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)}
      (((projectedTrace S epochOf rho hn).upTo
          ((projectedTrace S epochOf rho hn).time i)).HonestBlocks
        {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)})
      (NodeAsChainShape.CanonicalTrace.runProposer rho hn) g ((projectedTrace S epochOf rho hn).time
          i)) :
    AC.equivocators (AC.View.ofLists pay).votes =
        AC.equivocators
          (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)).votes ∧
      AC.voters (AC.View.ofLists pay).votes =
        AC.voters (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)).votes ∧
      ∀ X ∈ ellp.frame.tree, X ∈ ell.frame.tree →
        AC.supporters ellp.frame (AC.View.ofLists pay) s X =
          AC.supporters ell.frame
            (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s X := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  let H := fun t => {x | rho.key x ∉ rho.faultyAt t}
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hΔ := (sp).toParams.hΔ
  have hts : (sp).ts (s + 1 : Nat) = (sp).ts s + 4 * (sp).Δ := by
    simp only [AC.ACParams.ts]; push_cast; ring
  have hpi : (tr).time ip ≤ (tr).time i := by rw [htp, hdeadline]; linarith
  have hzip := hac.localRun.antitone hpi hz
  have hp' : AC.ProposalAt ((tr).projAC.upTo ((tr).time i)) z ip ellp pay := by
    obtain ⟨hcp, hcall, d, hresult⟩ := hp
    refine ⟨(Trace.upTo_callAt _).mpr ⟨hpi, hcp⟩, hcall, d, ?_⟩
    have hs := Trace.upTo_state (tr).projAC z (d := (tr).time i) (i := ip)
      (fun q hq => (hac.localRun.time_mono hq.le).trans hpi)
    simpa only [hs, Trace.upTo_time] using hresult
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hU : ((tr).upTo ((tr).time i)).HonestBlocks (H ((tr).time i)) ⊆
      (tr).HonestBlocksAt H := RunTrace.honestBlocks_upTo_subset («tr» := tr) («H» := H)
        hac.localRun.time_mono (hac.localRun.time_nonneg i)
  have hPhiP := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg ip)).localRun
    hzip ((Trace.upTo_callAt _).mpr ⟨le_rfl, hp.1⟩)
  apply AC.view_agree_window_before hS.run hS.run.vstart hz hy hdes hp'
    htp hc' hes ⟨B, hB, hBs, hpay⟩ (AC.serviceWindowBefore_of_sync hS.sync)
    hdeadline (by linarith) hpi le_rfl
  · intro C hC _ hstamp hFC
    rw [AC.readPoint_blockStamp_eqU hS.run.localRun.toU hy hc'] at hstamp
    rcases Healing.stamp_origin hS.run.localRun hy i ell hc'.1 C hC with
      hgen | ⟨q, hqi, ellq, hq, hCq, htq⟩
    · obtain ⟨G, hG, hGr, hGp⟩ := AC.genesis_mem_of_callU sp
        (hac.upTo (hac.localRun.time_nonneg ip)).localRun.toU hzip ip ellp
        ((Trace.upTo_callAt _).mpr ⟨le_rfl, hp.1⟩)
      have he := hac.localRun.coherent.1 (hU ((AC.frameIn_of_callAt
        hS.run.localRun hy hc'.1).2 hC)) hG (hgen.trans hGr.symm)
      subst C
      rcases Relation.ReflTransGen.cases_tail hFC with he | ⟨D, _, hpar⟩
      · exact he ▸ hPhiP.1.rooted.1
      · exact (Option.some_ne_none _ (hpar.2.2.symm.trans hGp)).elim
    have hqt : (tr).time q < (sp).ts s + 3 * (sp).Δ := by
      rw [htq] at hstamp
      have ht := WithTop.coe_lt_coe.1 (WithBot.coe_lt_coe.1 hstamp)
      change (tr).time q < AC.freeze sp (s + 1) at ht
      simpa only [AC.freeze, show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega] using ht
    exact frame_relay S epochOf rho hn hv hcol hsync hcatch
      (hac.localRun.antitone (hac.localRun.time_mono hqi) hy) hzip
      ((Trace.upTo_callAt _).mp hq).2 hp.1 hCq
      (by rw [htp, hts]; linarith) (by rw [htp, hts]; linarith)
      ((hac.localRun.time_mono hqi).trans hih)
      (fun k hkp hk => hnr z k (hac.localRun.antitone
        (hac.localRun.time_mono hkp) hzip) hk ((hac.localRun.time_mono hkp).trans hpi))
      (hFC.mono hU)
  · intro v hvote C hC hCr hFC
    exact frame_relay S epochOf rho hn hv hcol hsync hcatch hzip hy hp.1 hc.1 hC
      (by rw [hdeadline, hts]; linarith) (by rw [htp, hdeadline]) (hpi.trans hih)
      (fun k hki hk => hnr y k (hac.localRun.antitone
        (hac.localRun.time_mono hki) hy) hk (hac.localRun.time_mono hki)) (hFC.mono hU)

set_option backward.isDefEq.respectTransparency false in
private theorem viable_head_transfer
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {lo hi : Time} {M : Nat} {isTop : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}) lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      lo ≤ (projectedTrace S epochOf rho hn).time j → (projectedTrace S epochOf rho
          hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k →
        facts.LiveBudget cfg ((projectedTrace S epochOf rho hn).time j))
    {x w : Fin (Fintype.card V)} {j q : Nat}
    {ellx ellw : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {W : Blk (S.params (pubOf E) hn)}
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j))
    (hw : rho.key w ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time q))
    (hjl : lo ≤ (projectedTrace S epochOf rho hn).time j)
    (hjh : (projectedTrace S epochOf rho hn).time j ≤ hi)
    (hql : lo ≤ (projectedTrace S epochOf rho hn).time q)
    (hqh : (projectedTrace S epochOf rho hn).time q ≤ hi)
    (hcx : (projectedTrace S epochOf rho hn).projAC.CallAt x j ellx)
    (hcw : (projectedTrace S epochOf rho hn).projAC.CallAt w q ellw)
    (hWv : W ∈ ellw.frame.viableHeads) (hWx : W ∈ ellx.frame.tree) :
    W ∈ ellx.frame.viableHeads := by
  let tr := projectedTrace S epochOf rho hn
  have hr := projectedTrace_goldilocksRun S epochOf rho hn hv hcol
  have hfrw := (hr.cutLaw w q _ (Compose.projAC_callAt.mp hcw) hw).1
  have hfrx := (hr.cutLaw x j _ (Compose.projAC_callAt.mp hcx) hx).1
  have hWw : W ∈ (tr.state w q).fg.tree := by
    have h := hWv
    rw [hfrw, Node.frame_eq, Store.toFrame_viableHeads] at h
    exact h.1
  have hwit := Healing.Growing.early_witness_viable_atWith hr.time_mono hr.time_nonneg
    hframe hw hql hqh hfrw hWv
  have input : ∀ v i src a, rho.key v ∉ rho.faultyAt (tr.time i) →
      tr.CallAt v i (.fg (.attest src (some a))) →
      let σ := (tr.state v i).fg.σ ((tr.state v i).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h := by
    intro v i src a _ _
    have inv := store_chain_invariant (nativeTrace_store_reachable S epochOf rho hn v i)
      (((tr.state v i).fg.σ src.root).Th)
    dsimp only [tr] at inv ⊢
    rw [projectedTrace_state, project_eq] at inv
    rw [projectedTrace_state, project_eq]
    exact ⟨inv.one_le_h, inv.hj_lt_h,
      fun p hp => (inv.mem_pending p hp).2.trans_lt inv.hj_lt_h⟩
  have hheld := Healing.windowWitness_of_frameWindowWith
    (sp := S.params (pubOf E) hn) (ι := ι) (K := K) facts crossing hr input
    (projectedTrace_honest_blocks_coherent S epochOf rho hn hv hcol) hframe hhorizon hbudget
    (by intro y i hy hlo hhi
        obtain ⟨hF, _, hFJ, _, _, _, hcarrier⟩ := geometry.cache y i (tr.time i)
          (hr.time_nonneg i) hhi (fun k hk => hr.time_mono hk.le) hy
        exact ⟨hF, hFJ, geometry.hj_lt_hmax y i (tr.time i) (hr.time_nonneg i)
          hhi (fun k hk => hr.time_mono hk.le) hy, hcarrier⟩)
    (by intro y i hy
        exact ((heldStoreGeometry S epochOf rho hn (tr.time i) hv hcol).genesis
          y i (tr.time i) (hr.time_nonneg i) le_rfl
          (fun k hk => hr.time_mono hk.le) hy).2.2.2.2)
    (by intro y i hy B C hBC
        exact ((heldStoreGeometry S epochOf rho hn (tr.time i) hv hcol).height
          y i (tr.time i) (hr.time_nonneg i) le_rfl
          (fun k hk => hr.time_mono hk.le) hy B C hBC).1)
    (by intro y i hy hWy
        exact (heldStoreGeometry S epochOf rho hn (max (tr.time q) (tr.time i)) hv
            hcol).shared_state
          w q (tr.time q) y i (tr.time i)
          (hr.time_nonneg q) (le_max_left _ _) (fun k hk => hr.time_mono hk.le) hw
          (hr.time_nonneg i) (le_max_right _ _) (fun k hk => hr.time_mono hk.le) hy W hWw hWy)
    hwit
  rw [hfrx, Node.frame_eq, Store.toFrame_tree] at hWx
  rw [hfrx, Node.frame_eq, Store.toFrame_viableHeads]
  exact ⟨hWx.1, hWx.2, (hheld x j hx hjl hjh hWx.1).2⟩

set_option backward.isDefEq.respectTransparency false in
private theorem proposal_parent_viable
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {y : Fin (Fintype.card V)} {i u : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon,
      (projectedTrace S epochOf rho hn).time i ≤ horizon)
    (hbudget : ∀ cfg Q root k, facts.Counted y i cfg Q root k →
      facts.LiveBudget cfg ((projectedTrace S epochOf rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y i ell)
    (hcall : ell.call = .proposal)
    (hti : (projectedTrace S epochOf rho hn).time i = (S.params (pubOf E) hn).toParams.slotTime u)
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hp : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state y i) ell.frame
      ((projectedTrace S epochOf rho hn).time i)).2 = some (d, pay)) :
    d.head ∈ ell.frame.viableHeads := by
  let tr := projectedTrace S epochOf rho hn
  have hr := projectedTrace_goldilocksRun S epochOf rho hn hv hcol
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have geo := heldStoreGeometry S epochOf rho hn (tr.time i) hv hcol
  have input : ∀ v j src a, rho.key v ∉ rho.faultyAt (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h := by
    intro v j src a _ _
    have inv := store_chain_invariant (nativeTrace_store_reachable S epochOf rho hn v j)
      (((tr.state v j).fg.σ src.root).Th)
    dsimp only [tr] at inv ⊢
    rw [projectedTrace_state, project_eq] at inv
    rw [projectedTrace_state, project_eq]
    exact ⟨inv.one_le_h, inv.hj_lt_h,
      fun p hp => (inv.mem_pending p hp).2.trans_lt inv.hj_lt_h⟩
  obtain ⟨hF, _, _, _, _, hmax, hcarrier⟩ := geo.cache y i (tr.time i)
    (hr.time_nonneg i) le_rfl (fun k hk => hr.time_mono hk.le) hy
  have hfull := Healing.Growing.full_frame_viable_witness_atWith
    (sp := S.params (pubOf E) hn) (ι := ι) (K := K) facts crossing hr input
    (projectedTrace_honest_blocks_coherent S epochOf rho hn hv hcol) hy hhorizon hbudget
    hF hcarrier (geo.hj_lt_hmax y i (tr.time i) (hr.time_nonneg i) le_rfl
      (fun k hk => hr.time_mono hk.le) hy) hmax
  exact Healing.Growing.proposal_parent_viable_full_frame_atWith hac hy hc
    (hr.cutLaw y i _ (Compose.projAC_callAt.mp hc) hy).1 hcall hti hp hfull

set_option backward.isDefEq.respectTransparency false in
private theorem frozen_competitor_reflect
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {lo hi : Time} {M : Nat} {isTop : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}) lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      lo ≤ (projectedTrace S epochOf rho hn).time j → (projectedTrace S epochOf rho
          hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k →
        facts.LiveBudget cfg ((projectedTrace S epochOf rho hn).time j))
    {s : Nat} {z y : Fin (Fintype.card V)} {q a ip i : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) z q a B)
    (hta : (projectedTrace S epochOf rho hn).time a = (S.params (pubOf E) hn).ts (s + 1 : Nat))
    (hBs : B.slot = s + 1)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts (s + 1 : Nat) + (S.params (pubOf E) hn).Δ))
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn (s + 1))
    {ellp ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcp : (projectedTrace S epochOf rho hn).projAC.CallAt z ip ellp)
    (hcall : ellp.call = .proposal)
    (htp : (projectedTrace S epochOf rho hn).time ip = (S.params (pubOf E) hn).ts (s + 1 : Nat))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hp : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state z ip) ellp.frame
      ((projectedTrace S epochOf rho hn).time ip)).2 = some (d, pay))
    (hparent : B.parent = some d.head.root)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e)
    (hhigh : (projectedTrace S epochOf rho hn).time i ≤
      (S.params (pubOf E) hn).ts (s + 1 : Nat) + (S.params (pubOf E) hn).Δ)
    (hpl : lo ≤ (projectedTrace S epochOf rho hn).time ip)
    (hph : (projectedTrace S epochOf rho hn).time ip ≤ hi)
    (hil : lo ≤ (projectedTrace S epochOf rho hn).time i)
    (hih : (projectedTrace S epochOf rho hn).time i ≤ hi)
    (hrelay : ∀ W ∈ ell.frame.tree,
      ((projectedTrace S epochOf rho hn).projAC.post i).blockStamp W.root <
        (AC.freeze (S.params (pubOf E) hn) (s + 1) : WithBot (WithTop Time)) →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) ellp.frame.F W → W ∈ ellp.frame.tree)
    {X C : Blk (S.params (pubOf E) hn)}
    (hX : X ∈ ellp.frame.tree) (hFX : ellp.frame.Anc ellp.frame.F X)
    (hCX : C.parent = some X.root) (hne : C ≠ B)
    (hC : C ∈ ell.frame.viableTree
      (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1))) :
    C ∈ ellp.frame.viableTree ellp.frame.tree := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hz' := hac.localRun.antitone (show tr.time ip ≤ sp.ts (s + 1 : Nat) + sp.Δ by
    rw [htp]; linarith [sp.toParams.hΔ]) hz
  have hri := hac.upTo (hac.localRun.time_nonneg i)
  have hci := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc.1⟩
  have hPhi := AC.frameIn_of_callAt hri.localRun hy hci
  have hPhip := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg ip)).localRun
    hz' ((Trace.upTo_callAt _).mpr ⟨le_rfl, hcp⟩)
  have hvQ := proposal_parent_viable S epochOf rho hn hv hcol facts crossing hz'
    (fun horizon hh => hph.trans (hhorizon horizon hh)) (hbudget z ip hz' hpl hph)
    hcp hcall (by simpa only [sp.slotTime_eq, AC.ACParams.ts] using htp) hp
  have hQt := hPhip.1.viableHeads_subset hvQ
  obtain ⟨⟨hCt, _⟩, _, W, hWV, hvW, hCW⟩ := hC
  have hFC : Anc (tr.HonestBlocksAt (fun t => {x | rho.key x ∉ rho.faultyAt t}))
      ellp.frame.F C := ((hPhip.1.rooted.2 X hX).mono hPhip.2).trans
        (.single ⟨hPhip.2 hX, hPhi.2 hCt, hCX⟩)
  obtain ⟨W', hW't, hW'v, hCW'⟩ : ∃ W' ∈ ellp.frame.tree,
      W' ∈ ellp.frame.viableHeads ∧
      Anc (tr.HonestBlocksAt (fun t => {x | rho.key x ∉ rho.faultyAt t})) C W' := by
    rcases hWV.2 with hstamp | ⟨B', hB', hB's, hWB'⟩
    · have hWp : W ∈ ellp.frame.tree := by
        rw [AC.readPoint_blockStamp_eqU hri.localRun.toU hy ⟨hci, hc.2⟩,
          Trace.upTo_post] at hstamp
        exact hrelay W hWV.1 hstamp (hFC.trans (hCW.mono hPhi.2))
      exact ⟨W, hWp, viable_head_transfer S epochOf rho hn hv hcol facts crossing hframe
        geometry hhorizon hbudget hz' hy hpl hph hil hih hcp hc.1 hvW hWp,
        hCW.mono hPhi.2⟩
    · obtain rfl := proposal_unique_before_hold S epochOf rho hn hv hcol (by omega) ho hta
        hBs hz hdes hy hc.1 hhigh hB' hB's
      rcases Relation.ReflTransGen.cases_tail (hCW.trans hWB') with he | ⟨Y, hCY, hYB⟩
      · exact (hne he.symm).elim
      · obtain rfl : Y = d.head := hac.localRun.coherent.1 (hPhi.2 hYB.1) (hPhip.2 hQt)
          (Option.some.inj (hYB.2.2.symm.trans hparent))
        exact ⟨d.head, hQt, hvQ, Anc.mono hPhi.2 hCY⟩
  have hCp := AC.frame_mem_of_between sp hac.localRun.coherent hPhip.1 hPhip.2 hW't hCW' hFC
  exact Frame.mem_viableTree_iff.mpr ⟨hCp, hFX.tail ⟨hX, hCp, hCX⟩, W', hW't, hW'v,
    ProtocolBlocks.Frame.anc_tree_of_anc_U hac.localRun.coherent hPhip.1 hPhip.2 hCp hCW' hW't⟩

private theorem frozen_stamp_relay
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) {g : Time}
    (hsync : SyncACAt (goldilocksNode (S.params (pubOf E) hn))
      (fun t => {x | rho.key x ∉ rho.faultyAt t})
      ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) g rho.horizon
      (projectedTrace S epochOf rho hn).projAC)
    (hcatch : ∀ w kw B, rho.key w ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time kw) →
      (projectedTrace S epochOf rho hn).projAC.AcceptAt w kw B →
      (projectedTrace S epochOf rho hn).time kw < AC.gbar g → ∀ y i ell,
      rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).projAC.CallAt y i ell →
      AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S epochOf rho hn).time i →
      Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) ell.frame.F B →
      ∃ k ≤ i, (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B ∧
        (projectedTrace S epochOf rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ)
    {s : Nat} {y z : Fin (Fintype.card V)} {i ip : Nat}
    {ell ellp : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time ip))
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y i ell)
    (hcp : (projectedTrace S epochOf rho hn).projAC.CallAt z ip ellp)
    (htp : (projectedTrace S epochOf rho hn).time ip = (S.params (pubOf E) hn).ts (s + 1 : Nat))
    (hm : AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s)
    (hih : (projectedTrace S epochOf rho hn).time i ≤ rho.horizon)
    (hnr : ∀ k ≤ ip, (projectedTrace S epochOf rho hn).projAC.RestartAt z k →
      (projectedTrace S epochOf rho hn).time k ≤ AC.gbar g)
    {W : Blk (S.params (pubOf E) hn)} (hW : W ∈ ell.frame.tree)
    (hstamp : ((projectedTrace S epochOf rho hn).projAC.post i).blockStamp W.root <
      (AC.freeze (S.params (pubOf E) hn) (s + 1) : WithBot (WithTop Time)))
    (hFW : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t})) ellp.frame.F W) :
    W ∈ ellp.frame.tree := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hri := hac.upTo (hac.localRun.time_nonneg i)
  have hc' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  have hPhi := AC.frameIn_of_callAt hri.localRun hy hc'
  rcases Healing.stamp_origin hri.localRun hy i ell hc' W hW with
    hgen | ⟨q, hqi, ellq, hq, hWq, htq⟩
  · have hrp := hac.upTo (hac.localRun.time_nonneg ip)
    have hcp' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hcp⟩
    have hPhip := AC.frameIn_of_callAt hrp.localRun hz hcp'
    obtain ⟨G, hG, hGr, hGp⟩ := AC.genesis_mem_of_callU sp hrp.localRun.toU hz ip ellp hcp'
    have he := hac.localRun.coherent.1 (hPhi.2 hW) hG (hgen.trans hGr.symm)
    subst W
    rcases Relation.ReflTransGen.cases_tail hFW with he | ⟨D, _, hpar⟩
    · exact he ▸ hPhip.1.rooted.1
    · exact (Option.some_ne_none _ (hpar.2.2.symm.trans hGp)).elim
  rw [Trace.upTo_post] at htq
  rw [htq] at hstamp
  have hqt : tr.time q < sp.ts s + 3 * sp.Δ := by
    have ht := WithTop.coe_lt_coe.1 (WithBot.coe_lt_coe.1 hstamp)
    change tr.time q < AC.freeze sp (s + 1) at ht
    simpa only [AC.freeze, show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega] using ht
  have hts : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := by
    simp only [AC.ACParams.ts]; push_cast; ring
  exact frame_relay S epochOf rho hn hv hcol hsync hcatch
    (hac.localRun.antitone (hac.localRun.time_mono hqi) hy) hz
    ((Trace.upTo_callAt _).mp hq).2 hcp hWq
    (by rw [htp, hts]; linarith [sp.toParams.hΔ])
    (by rw [htp, hts]; linarith [sp.toParams.hΔ])
    ((hac.localRun.time_mono hqi).trans hih) hnr hFW

private theorem proposal_suffix_best
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {s : Nat} {z y : Fin (Fintype.card V)} {ip i : Nat}
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time ip))
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ellp ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcp : (projectedTrace S epochOf rho hn).projAC.CallAt z ip ellp)
    (htp : (projectedTrace S epochOf rho hn).time ip = (S.params (pubOf E) hn).ts (s + 1 : Nat))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hp : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state z ip) ellp.frame
      ((projectedTrace S epochOf rho hn).time ip)).2 = some (d, pay))
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e)
    {B : Blk (S.params (pubOf E) hn)} (hBs : B.slot = s + 1)
    (hparent : B.parent = some d.head.root)
    (hBv : B ∈ ell.frame.viableTree
      (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)))
    (hviews : AC.equivocators (AC.View.ofLists pay).votes =
        AC.equivocators
          (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)).votes ∧
      AC.voters (AC.View.ofLists pay).votes =
        AC.voters (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)).votes ∧
      ∀ X ∈ ellp.frame.tree, X ∈ ell.frame.tree →
        AC.supporters ellp.frame (AC.View.ofLists pay) s X =
          AC.supporters ell.frame
            (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s X)
    (hreflect : ∀ X C, X ∈ ellp.frame.tree → ellp.frame.Anc ellp.frame.F X →
      C.parent = some X.root → C ≠ B →
      C ∈ ell.frame.viableTree
        (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) →
      C ∈ ellp.frame.viableTree ellp.frame.tree)
    (hviable : ∀ X ∈ ellp.frame.tree, X ∈ ell.frame.viableHeads → X ∈ ellp.frame.viableHeads)
    {X C : Blk (S.params (pubOf E) hn)}
    (hstartX : ellp.frame.Anc d.start X) (hXQ : ellp.frame.Anc X d.head)
    (hne : X ≠ d.head)
    (hanchorX : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
      (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ell.frame
        ((projectedTrace S epochOf rho hn).time i)) X)
    (hC : AC.IsBest (S.params (pubOf E) hn)
      (AC.headScore (S.params (pubOf E) hn) ellp.frame (AC.View.ofLists pay) s)
      {C | C ∈ ellp.frame.viableTree ellp.frame.tree ∧ C.parent = some X.root ∧
        AC.headEligible (S.params (pubOf E) hn) ellp.frame
          ((projectedTrace S epochOf rho hn).time ip) (AC.View.ofLists pay) s C} C) :
    AC.IsBest (S.params (pubOf E) hn)
      (AC.headScore (S.params (pubOf E) hn) ell.frame
        (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s)
      {C | C ∈ ell.frame.viableTree
        (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) ∧
        C.parent = some X.root ∧ AC.headEligible (S.params (pubOf E) hn) ell.frame
          ((projectedTrace S epochOf rho hn).time i)
          (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s C} C := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hPhi := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg i)).localRun hy
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc.1⟩)
  have hPhip := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg ip)).localRun hz
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hcp⟩)
  exact Healing.suffix_best_of_proposal_walk hac.localRun.coherent hPhip.1 hPhip.2
    hPhi.1 hPhi.2 (AC.proposal_slot (tr := (projectedTrace S epochOf rho hn).projAC) htp)
    (Healing.Growing.proposal_walk_end_atWith hac hz hcp hp) hBs hparent hBv hviews
    hreflect hviable hstartX hXQ hne hanchorX hC

private theorem proposal_parent_stop
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {s : Nat} {z y : Fin (Fintype.card V)} {ip i : Nat}
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time ip))
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ellp ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcp : (projectedTrace S epochOf rho hn).projAC.CallAt z ip ellp)
    (htp : (projectedTrace S epochOf rho hn).time ip = (S.params (pubOf E) hn).ts (s + 1 : Nat))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hp : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state z ip) ellp.frame
      ((projectedTrace S epochOf rho hn).time ip)).2 = some (d, pay))
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e)
    (hes : e.msg.slot = s + 1)
    {B : Blk (S.params (pubOf E) hn)} (hBs : B.slot = s + 1)
    (hparent : B.parent = some d.head.root)
    (hpH : B.proposer ∈ {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)})
    (hBv : B ∈ ell.frame.viableTree
      (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)))
    (hvQy : d.head ∈ ell.frame.viableHeads)
    (hviews : AC.equivocators (AC.View.ofLists pay).votes =
        AC.equivocators
          (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)).votes ∧
      AC.voters (AC.View.ofLists pay).votes =
        AC.voters (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)).votes ∧
      ∀ X ∈ ellp.frame.tree, X ∈ ell.frame.tree →
        AC.supporters ellp.frame (AC.View.ofLists pay) s X =
          AC.supporters ell.frame
            (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s X)
    (hreflect : ∀ C, C ∈ ell.frame.viableTree
        (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) →
      C.parent = some d.head.root → C.slot ≤ s →
      C ∈ ellp.frame.viableTree ellp.frame.tree) :
    (B ∈ {C | C ∈ ell.frame.viableTree
        (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) ∧
      C.parent = some d.head.root ∧ AC.headEligible (S.params (pubOf E) hn) ell.frame
        ((projectedTrace S epochOf rho hn).time i)
        (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s C} ∧
      ∀ C ∈ {C | C ∈ ell.frame.viableTree
          (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) ∧
        C.parent = some d.head.root ∧ AC.headEligible (S.params (pubOf E) hn) ell.frame
          ((projectedTrace S epochOf rho hn).time i)
          (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s C}, C = B) ∧
    ¬ ∃ C, AC.IsBest (S.params (pubOf E) hn)
      (AC.headScore (S.params (pubOf E) hn) ell.frame
        (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s)
      {C | C ∈ ell.frame.viableTree
        (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) ∧
        C.parent = some B.root ∧ AC.headEligible (S.params (pubOf E) hn) ell.frame
          ((projectedTrace S epochOf rho hn).time i)
          (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s C} C := by
  let sp := S.params (pubOf E) hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hri := hac.upTo (hac.localRun.time_nonneg i)
  have hci := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc.1⟩
  have hPhi := AC.frameIn_of_callAt hri.localRun hy hci
  have hPhip := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg ip)).localRun hz
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hcp⟩)
  have hng : ∀ C ∈ ell.frame.tree, C.parent ≠ none → C.root ≠ sp.genesisRoot := by
    intro C hC hpar hg
    obtain ⟨G, hG, hGr, hGp⟩ := AC.genesis_mem_of_callU sp hri.localRun.toU hy i ell hci
    have he := hac.localRun.coherent.1 (hPhi.2 hC) hG (hg.trans hGr.symm)
    exact hpar (he ▸ hGp)
  have hcore := AC.stop_core hri hy ⟨hci, hc.2⟩ hes hBs hparent hpH hng hBv
  change _ at hcore
  simp only [show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega] at hcore
  apply hcore
  intro C hC hCQ hCs
  have hsi := (AC.castAt_specU hri.localRun.toU hy ⟨hci, hc.2⟩).2.1.symm.trans hes
  change sp.slot ((projectedTrace S epochOf rho hn).time i) = s + 1 at hsi
  exact Healing.old_child_ineligible_of_views hPhip.1 hp
    (AC.proposal_slot (tr := (projectedTrace S epochOf rho hn).projAC) htp)
    hviews.1 hviews.2.1 hviews.2.2 hsi hvQy (hreflect C hC hCQ (by omega)) hC.1.1 hCQ hCs

private theorem proposal_path_head_eq
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {s : Nat} {z y : Fin (Fintype.card V)} {ip i : Nat}
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time ip))
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i))
    {ellp ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcp : (projectedTrace S epochOf rho hn).projAC.CallAt z ip ellp)
    (htp : (projectedTrace S epochOf rho hn).time ip = (S.params (pubOf E) hn).ts (s + 1 : Nat))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hp : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state z ip) ellp.frame
      ((projectedTrace S epochOf rho hn).time ip)).2 = some (d, pay))
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S epochOf rho hn).projAC y i ell e)
    (hes : e.msg.slot = s + 1)
    {B : Blk (S.params (pubOf E) hn)} (hBs : B.slot = s + 1)
    (hparent : B.parent = some d.head.root)
    (hpH : B.proposer ∈ {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)})
    (hBv : B ∈ ell.frame.viableTree
      (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)))
    (hvQy : d.head ∈ ell.frame.viableHeads)
    (hviews : AC.equivocators (AC.View.ofLists pay).votes =
        AC.equivocators
          (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)).votes ∧
      AC.voters (AC.View.ofLists pay).votes =
        AC.voters (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)).votes ∧
      ∀ X ∈ ellp.frame.tree, X ∈ ell.frame.tree →
        AC.supporters ellp.frame (AC.View.ofLists pay) s X =
          AC.supporters ell.frame
            (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s X)
    (hreflect : ∀ X C, X ∈ ellp.frame.tree → ellp.frame.Anc ellp.frame.F X →
      C.parent = some X.root → C ≠ B →
      C ∈ ell.frame.viableTree
        (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) →
      C ∈ ellp.frame.viableTree ellp.frame.tree)
    (hviable : ∀ X ∈ ellp.frame.tree, X ∈ ell.frame.viableHeads → X ∈ ellp.frame.viableHeads)
    (haB : Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
      (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ell.frame
        ((projectedTrace S epochOf rho hn).time i)) B)
    (hprefix : ell.frame.Anc (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ell.frame
        ((projectedTrace S epochOf rho hn).time i)) d.start →
      ell.frame.Anc d.start (AC.getHead (S.params (pubOf E) hn) e.readPoint ell.frame
        ((projectedTrace S epochOf rho hn).time i)
        (ell.frame.viableTree
          (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)))
        (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s)) :
    e.msg.head = B.root := by
  let sp := S.params (pubOf E) hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hri := hac.upTo (hac.localRun.time_nonneg i)
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hPhi := AC.frameIn_of_callAt hri.localRun hy hc'.1
  have hPhip := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg ip)).localRun hz
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hcp⟩)
  have hwalk := Healing.Growing.proposal_walk_end_atWith hac hz hcp hp
  have hst := hwalk.1
  have hSQ := hwalk.2.2.anc (fun _ h => h.1) hst
  have hQtree : d.head ∈ ellp.frame.tree := by
    rcases eq_or_ne d.start d.head with he | he
    · exact he ▸ hst
    · exact (Anc.mem hSQ he).2
  obtain ⟨hstep, hstop⟩ := proposal_parent_stop S epochOf rho hn hv hcol hz hy hcp htp hp
    hc hes hBs hparent hpH hBv hvQy hviews (fun C hC hCQ hCs =>
      hreflect d.head C hQtree (hwalk.2.1.trans hSQ) hCQ (by
        intro heq; subst C; omega) hC)
  have hhead := AC.castAt_head_of_viableU hri.localRun.toU hy hc'
    (hes ▸ ⟨B, hBv⟩)
  simp only [Trace.upTo_time, hes,
    show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega] at hhead
  change e.msg.head = (AC.getHead sp e.readPoint ell.frame
    ((projectedTrace S epochOf rho hn).time i)
    (ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
    (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s).root at hhead
  rcases Healing.anchor_on_proposal_path hac.localRun.coherent hPhip.1 hPhip.2
      hPhi.1 hPhi.2 hwalk hBv.1.1 hparent haB hprefix with
    he | ⟨X, hSX, hXQ, haX, hXE⟩
  · rw [AC.getHead_eq_ghost, he] at hhead
    have hstable := AC.ghost_fuel_stable (sp := sp) (f := 0) (Nat.zero_le ell.frame.tree.ncard)
      (by simpa only [AC.ghost] using hstop)
    simpa only [AC.ghost] using hhead.trans (congrArg Block.root hstable)
  · have heq := Healing.getHead_eq_of_proposal_path hPhip.1 hPhip.2 hPhi.1 hPhi.2
      (AC.proposal_slot (tr := (projectedTrace S epochOf rho hn).projAC) htp) hwalk
      (fun X C hSX hXQ hne haX hC => proposal_suffix_best S epochOf rho hn hv hcol hz hy
        hcp htp hp hc hBs hparent hBv hviews hreflect hviable hSX hXQ hne haX hC)
      hstep hstop hSX hXQ haX hXE
    exact hhead.trans (congrArg Block.root heq)

/-- Proposal-start provenance is retained in the actual consuming prefix.
The proposer is honest through that prefix, not merely at proposal time. -/
theorem projectedTrace_proposal_start_live_origin
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {s₀ s ip : Nat} {b : Time}
    (hb : 0 ≤ b)
    (hPK : AC.CommitteeP (voteK S epochOf rho) ((projectedTrace S epochOf rho hn).projAC.upTo b)
      {x | rho.key x ∉ rho.faultyAt b})
    (hs : 0 < s)
    (hf : 2 * ((voteK S epochOf rho).committee s ∩ {x | rho.key x ∉ rho.faultyAt b}ᶜ).ncard <
      (S.params (pubOf E) hn).committeeSize)
    (hmargin : s₀ + (S.params (pubOf E) hn).k ≤ s)
    (hz : rho.key (NodeAsChainShape.CanonicalTrace.runProposer rho hn s) ∉ rho.faultyAt b)
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).projAC.CallAt
      (NodeAsChainShape.CanonicalTrace.runProposer rho hn s) ip ell)
    (hcall : ell.call = .proposal)
    (hti : (projectedTrace S epochOf rho hn).time ip = (S.params (pubOf E) hn).ts s)
    (hip : (projectedTrace S epochOf rho hn).time ip ≤ b)
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hd : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S epochOf rho hn).projAC.state
        (NodeAsChainShape.CanonicalTrace.runProposer rho hn s) ip)
      ell.frame ((projectedTrace S epochOf rho hn).time ip)).2 = some (d, pay)) :
    d.start = ell.frame.F ∨
      ∃ l ∈ AC.liveLocks (S.params (pubOf E) hn)
        ((projectedTrace S epochOf rho hn).projAC.state
          (NodeAsChainShape.CanonicalTrace.runProposer rho hn s) ip).locks
        ell.frame ((projectedTrace S epochOf rho hn).time ip),
        s₀ ≤ l.slot ∧ l.slot < s ∧ ∃ B ∈ ell.frame.tree,
          B.root = l.block ∧ ell.frame.Anc d.start B := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hr := hac.upTo hb
  have hstate := Trace.upTo_state (projectedTrace S epochOf rho hn).projAC
    (NodeAsChainShape.CanonicalTrace.runProposer rho hn s)
    (fun k (hk : k < ip) => (hac.localRun.time_mono hk.le).trans hip)
  have hd' := hd
  rw [← hstate] at hd'
  rw [← hstate]
  apply Healing.actual_proposal_start_live_origin_of_cut hr hPK hf hmargin hz
    ((Trace.upTo_callAt _).mpr ⟨hip, hc⟩) hti hd'
  intro y k ellv e hy hvote hslot
  obtain ⟨hkb, hvote⟩ := AC.upTo_castAt.mp hvote
  exact projectedTrace_proposal_cut_lt S epochOf rho hn hv hcol hc hcall hti hs
    (hac.localRun.antitone hkb hy) (hac.localRun.antitone hkb hz) hvote hslot

set_option backward.isDefEq.respectTransparency false in
/-- Warm unanimity: in a selected frame window from `ts s₀` to `ts u + Δ`, with
`s₀ + 2k ≤ u`, the actual honest proposal `B` of slot `u` by its designated
proposer (honest through `ts u + Δ`) is the head of every honest slot-`u` vote.
Restart, awake, fault and committee premises are scoped to the cutoff `b`. -/
theorem projectedTrace_warm_vote_heads_eq
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {g b : Time} {s₀ u M : Nat} {isTop : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t})
      ((S.params (pubOf E) hn).ts s₀)
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ) M isTop J)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon,
      (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤
        (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k →
        facts.LiveBudget cfg ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ))
    (hnet : rho.log.PSync rho.point g) (hb : b ≤ rho.horizon)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ b →
      (projectedTrace S epochOf rho hn).awake y t)
    (hf : ∀ d, 0 ≤ d → d ≤ b →
      3 * ({x | rho.key x ∉ rho.faultyAt d}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ d, 0 ≤ d → d ≤ b → ∀ s : Nat,
      AC.gbar g ≤ (S.params (pubOf E) hn).ts s → (S.params (pubOf E) hn).ts s ≤ d →
      2 * ((voteK S epochOf rho).committee s ∩ {x | rho.key x ∉ rho.faultyAt d}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ b →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s₀)
    (hwarm : s₀ + 2 * (S.params (pubOf E) hn).k ≤ u)
    (hub : (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ ≤ b)
    {B : Blk (S.params (pubOf E) hn)} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) z q a B)
    (hta : (projectedTrace S epochOf rho hn).time a = (S.params (pubOf E) hn).ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn u)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ)) :
    ∀ x i e, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x i e → e.msg.slot = u →
      e.msg.head = B.root := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  let H := fun t => {x | rho.key x ∉ rho.faultyAt t}
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hrun := projectedTrace_goldilocksRun S epochOf rho hn hv hcol
  have hΔ := sp.toParams.hΔ
  have hk := sp.two_le_k
  change s₀ + 2 * sp.k ≤ u at hwarm
  have hu : 0 < u := by omega
  obtain ⟨s, rfl⟩ : ∃ s, u = s + 1 := ⟨u - 1, by omega⟩
  have hts {p q : Nat} (hpq : p ≤ q) : sp.ts p ≤ sp.ts q :=
    (AC.ts_le_iff sp).mpr (by exact_mod_cast hpq)
  have hnext := AC.ts_succ s (sp := sp)
  have hs₀s : sp.ts s₀ ≤ sp.ts s := hts (by omega)
  have hihor : sp.ts (s + 1 : Nat) + sp.Δ ≤ rho.horizon := hub.trans hb
  -- the regime restricted to the window top
  have hawake' : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t →
      t ≤ sp.ts (s + 1 : Nat) + sp.Δ → tr.awake y t :=
    fun y t hy hg ht => hawake y t hy hg (ht.trans hub)
  have hf' : ∀ d, 0 ≤ d → d ≤ sp.ts (s + 1 : Nat) + sp.Δ →
      3 * ({x | rho.key x ∉ rho.faultyAt d}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1 := fun d h0 hd => hf d h0 (hd.trans hub)
  have hcs' : ∀ d, 0 ≤ d → d ≤ sp.ts (s + 1 : Nat) + sp.Δ → ∀ r : Nat,
      AC.gbar g ≤ sp.ts r → sp.ts r ≤ d →
      2 * ((voteK S epochOf rho).committee r ∩ {x | rho.key x ∉ rho.faultyAt d}ᶜ).ncard <
        sp.committeeSize := fun d h0 hd => hcs d h0 (hd.trans hub)
  have hnr' : ∀ y j, rho.key y ∉ rho.faultyAt (tr.time j) → tr.projAC.RestartAt y j →
      tr.time j ≤ sp.ts (s + 1 : Nat) + sp.Δ → tr.time j ≤ AC.gbar g :=
    fun y j hy hr hj => hnr y j hy hr (hj.trans hub)
  have hbudget' : ∀ y j, rho.key y ∉ rho.faultyAt (tr.time j) → sp.ts s₀ ≤ tr.time j →
      tr.time j ≤ sp.ts (s + 1 : Nat) + sp.Δ →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg (tr.time j) :=
    fun y j hy hlo hhi cfg Q root k hcount =>
      facts.live_mono cfg _ _ (hbudget y j hy hlo hhi cfg Q root k hcount) hhi
  have hsn := nativeACTrace_syncACAt S epochOf rho hn hv hcol hnet
  rw [← projectedTrace_projAC] at hsn
  have hcatch := fun {w kw} {B : Blk sp} => fun hw hacc ht y i ell hy hc hti hF =>
    projectedTrace_historical_ac_catch S epochOf rho hn hv hcol hnet hboot (x := w) (i :=
        kw) (B := B)
      hw hacc ht (y := y) (j := i) (ell := ell) hy hc hti hF
  have hvt : ∀ x j ev, rho.key x ∉ rho.faultyAt (tr.time j) → AC.VoteAt tr.projAC x j ev →
      tr.time j ≤ sp.ts ev.msg.slot + sp.Δ := by
    intro x j ev hx hvote
    have hrj := (hac.upTo (hac.localRun.time_nonneg j)).localRun
    obtain ⟨ellx, hcx, hex⟩ := hvote
    have hcx' : AC.CastAt (tr.projAC.upTo (tr.time j)) x j ellx ev :=
      ⟨(Trace.upTo_callAt _).mpr ⟨le_rfl, hcx⟩, hex⟩
    have ht := AC.vote_time_leU hrj.toU hx ⟨ellx, hcx'⟩
    have hsl := (AC.castAt_specU hrj.toU hx hcx').2.1
    change tr.time j ≤ sp.ts (sp.slot (tr.time j)) + sp.Δ at ht
    change ev.msg.slot = sp.slot (tr.time j) at hsl
    rw [hsl]
    exact ht
  -- the actual proposal
  obtain ⟨ip, ellp, d, pay, hcp, hcall, hpay, htip, hparent, -, hprop, hpayload, -⟩ :=
    ownProposalAt_honestProposal S epochOf rho hn ho (by rw [hBs]; exact hta)
  have hip : tr.time ip = sp.ts (s + 1 : Nat) := by
    change tr.time ip = sp.ts B.slot at htip
    rw [htip, hBs]
  have hzip : rho.key z ∉ rho.faultyAt (tr.time ip) :=
    hac.localRun.antitone (by rw [hip]; linarith) hz
  have hza : rho.key z ∉ rho.faultyAt (tr.time a) :=
    hac.localRun.antitone (by rw [hta]; linarith) hz
  have hPhip := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg ip)).localRun hzip
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hcp⟩)
  have hQp : d.head ∈ ellp.frame.viableHeads :=
    proposal_parent_viable S epochOf rho hn hv hcol facts crossing hzip
      (fun horizon hh => (show tr.time ip ≤ sp.ts (s + 1 : Nat) + sp.Δ by rw [hip]; linarith).trans
        (hhorizon horizon hh))
      (fun cfg Q root k hcount => hbudget' z ip hzip (by rw [hip]; linarith)
        (by rw [hip]; linarith) cfg Q root k hcount)
      hcp hcall (by rw [hip, sp.slotTime_eq]; rfl) hpay
  have hdU : d.head ∈ tr.HonestBlocksAt H := hPhip.2 (hPhip.1.viableHeads_subset hQp)
  suffices hall : ∀ i, ∀ y e, rho.key y ∉ rho.faultyAt (tr.time i) →
      AC.VoteAt tr.projAC y i e → e.msg.slot = s + 1 → e.msg.head = B.root from
    fun y i e hy hvote hes => hall i y e hy hvote hes
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro y e hy hvote hes
  by_cases hearly : tr.time i < sp.ts (s + 1 : Nat) + sp.Δ
  · exact projectedTrace_early_vote_head_eq S epochOf rho hn hv hcol hu ho hta hBs hz hdes hy hvote
      hes hearly
  have hdeadline : tr.time i = sp.ts (s + 1 : Nat) + sp.Δ :=
    le_antisymm (hes ▸ hvt y i e hy hvote) (not_lt.mp hearly)
  obtain ⟨ell, hc0, hemit⟩ := hvote
  have hc : AC.CastAt tr.projAC y i ell e := ⟨hc0, hemit⟩
  have ht0 : 0 ≤ tr.time i := hac.localRun.time_nonneg i
  have hri := hac.upTo ht0
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hPhi := AC.frameIn_of_callAt hri.localRun hy hc'.1
  have hihi : tr.time i ≤ sp.ts (s + 1 : Nat) + sp.Δ := hdeadline.le
  have hilo : sp.ts s₀ ≤ tr.time i := by rw [hdeadline]; linarith
  have hplo : sp.ts s₀ ≤ tr.time ip := by rw [hip]; linarith
  have hphi : tr.time ip ≤ sp.ts (s + 1 : Nat) + sp.Δ := by rw [hip]; linarith
  have hzi : rho.key z ∉ rho.faultyAt (tr.time i) := by rw [hdeadline]; exact hz
  -- `B` is a viable, frozen head at the deadline cast
  have hBvh : B ∈ ell.frame.viableHeads :=
    (projectedTrace_proposal_viable_at_call S epochOf rho hn hv hcol facts crossing
      (hframe.mono (hts (show s₀ ≤ s + 1 by omega)) le_rfl) hhorizon
      (fun y j hy hlo hhi => hbudget y j hy ((hts (show s₀ ≤ s + 1 by omega)).trans hlo) hhi)
      (projectedTrace_relay S epochOf rho hn hv hcol hnet)
      (fun y j hy hr hj => hnr' y j hy (Compose.projAC_restartAt.mpr hr) hj)
      ho hza hta hBs (by linarith) hy hihi hc0 hdeadline.ge).2.2.1
  have hBt : B ∈ ell.frame.tree := hPhi.1.viableHeads_subset hBvh
  have hBU : B ∈ tr.HonestBlocksAt H := hPhi.2 hBt
  have hBv : B ∈ ell.frame.viableTree
      (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)) := by
    have h := proposal_frozen_viable S epochOf rho hn hv hcol hy hc0 hBvh (hBs.trans hes.symm)
    rwa [hes] at h
  -- the proposal head is viable at the cast
  have hFd : Anc (tr.HonestBlocksAt H) ell.frame.F d.head := by
    have hFF := Shadow.PU.Growing.F_anc_proposal_head_atWith facts crossing hrun hac
      (projectedTrace_attest_input S epochOf rho hn) hac.localRun.coherent hframe
      (heldStoreGeometry S epochOf rho hn _ hv hcol) hhorizon
      (fun y j hy hl hh cfg Q root k hk => hbudget y j hy hl hh cfg Q root k hk)
      hy hzip hilo hihi hplo hphi hcp hcall hip hpay
    have hfr := (hrun.cutLaw y i _ (Compose.projAC_callAt.mp hc0) hy).1
    rwa [hfr, Node.frame_eq, Store.toFrame_F]
  have hdt : d.head ∈ ell.frame.tree :=
    AC.frame_mem_of_between sp hac.localRun.coherent hPhi.1 hPhi.2 hBt
      (.single ⟨hdU, hBU, hparent⟩) hFd
  have hvQy : d.head ∈ ell.frame.viableHeads :=
    viable_head_transfer S epochOf rho hn hv hcol facts crossing hframe
      (heldStoreGeometry S epochOf rho hn _ hv hcol) hhorizon hbudget' hy hzip hilo hihi hplo hphi
      hc0 hcp hQp hdt
  -- views of the proposal payload agree with the deadline voter's merged view
  have hS := projectedTrace_healthyBaseUpTo S epochOf rho hn hv hcol hnet ht0
    (hihi.trans hihor) hboot
    (fun y hy t hgt htc => hawake' y t (hac.localRun.antitone htc hy) hgt (htc.trans hihi))
    (hf' _ ht0 hihi) (hcs' _ ht0 hihi)
  have hviews := proposal_views_agree S epochOf rho hn hv hcol (g := g) hsn
    (fun w kw B hw hacc ht y i ell hy hc hti hF => hcatch hw hacc ht y i ell hy hc hti hF)
    (fun y k hy hr hk => hnr' y k hy hr (hk.trans hihi)) (s := s) (by linarith)
    ⟨hcp, hcall, d, hpay⟩ hip hzi hy (hdes ▸ rfl) hc hes hdeadline hBt hBs hpayload
    (hihi.trans hihor) hS
  -- competitors and viable heads reflect into the proposer's frame
  have hrelay : ∀ W ∈ ell.frame.tree, (tr.projAC.post i).blockStamp W.root <
      (AC.freeze sp (s + 1) : WithBot (WithTop Time)) →
      Anc (tr.HonestBlocksAt H) ellp.frame.F W → W ∈ ellp.frame.tree :=
    fun W hW hstamp hFW => frozen_stamp_relay S epochOf rho hn hv hcol hsn
      (fun w kw B hw hacc ht y i ell hy hc hti hF => hcatch hw hacc ht y i ell hy hc hti hF)
      hy hzip hc0 hcp hip (by linarith) (hihi.trans hihor)
      (fun k hk hr => hnr' z k (hac.localRun.antitone (hac.localRun.time_mono hk) hzip) hr
        ((hac.localRun.time_mono hk).trans hphi)) hW hstamp hFW
  have hreflect : ∀ X C, X ∈ ellp.frame.tree → ellp.frame.Anc ellp.frame.F X →
      C.parent = some X.root → C ≠ B →
      C ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)) →
      C ∈ ellp.frame.viableTree ellp.frame.tree :=
    fun X C hX hFX hCX hne hC => frozen_competitor_reflect S epochOf rho hn hv hcol facts crossing
      hframe (heldStoreGeometry S epochOf rho hn _ hv hcol) hhorizon hbudget' ho hta hBs hz hdes
      hcp hcall hip hpay hparent hy hc hihi hplo hphi hilo hihi hrelay hX hFX hCX hne hC
  have hviable : ∀ X ∈ ellp.frame.tree, X ∈ ell.frame.viableHeads →
      X ∈ ellp.frame.viableHeads :=
    fun X hX hXv => viable_head_transfer S epochOf rho hn hv hcol facts crossing hframe
      (heldStoreGeometry S epochOf rho hn _ hv hcol) hhorizon hbudget' hzip hy hplo hphi hilo hihi
      hcp hc0 hXv hX
  -- older read locks of the voter lie below the proposal
  have hgs1 : AC.gbar g ≤ sp.ts (s + 1 : Nat) := by linarith
  have hhalfi := hcs' _ ht0 hihi (s + 1) hgs1 (by rw [hdeadline]; linarith)
  have holder : ∀ l ∈ e.readPoint.locks, e.msg.slot ≤ l.slot + sp.k →
      l.slot < e.msg.slot → ∀ L ∈ ell.frame.tree, L.root = l.block →
      Anc (tr.HonestBlocksAt H) L B := by
    intro l hl hlive hold L hL hLr
    rw [hes] at hlive hold
    obtain ⟨a', hai', ellw, D, hya', hca', hD, horig, hLA⟩ :=
      projectedTrace_older_read_lock_origin S epochOf rho hn hv hcol hy hc (by omega) hl
        (by rw [hes]; exact hold) hL hLr
    have hta' : tr.time a' ≤ tr.time i := hac.localRun.time_mono hai'.le
    have hjw : s₀ + sp.k ≤ l.slot := by omega
    have hW := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg a')).localRun hya'
      ((Trace.upTo_callAt _).mpr ⟨le_rfl, hca'⟩)
    have hAD : Anc (tr.HonestBlocksAt H) (ellw.frame.viableAncestor D) D :=
      (AC.viableAncestor_anc hW.1 hD).2.mono hW.2
    have hat' : tr.time a' < sp.ts (s + 1 : Nat) := by
      rcases horig with hreg | ⟨CV, hopt⟩
      · have hwrite : tr.time a' = sp.ts l.slot + 6 * sp.Δ := by
          rcases hreg with ⟨_, _, _, hu, _, _, _⟩ | ⟨_, _, hu, _, _⟩
          all_goals exact hu.2.2.1
        rcases Nat.lt_or_ge (l.slot + 1) (s + 1) with hlt | hge
        · have := hts (show l.slot + 1 ≤ s by omega)
          have := AC.ts_succ l.slot (sp := sp)
          linarith
        · have hls : l.slot = s := by omega
          rw [hls] at hwrite
          linarith
      · have hlt := (AC.optimisticLockAt_spec (hac.upTo (hac.localRun.time_nonneg a')) hya'
          ((AC.upTo_optimisticLockAt hac.localRun.time_mono).mpr ⟨le_rfl, hopt⟩)
          (AC.CommitteeDict.full sp.n) (fun _ _ _ => AC.mem_full _ _)).1
        have hlt' : tr.time a' < sp.ts l.slot + 2 * sp.Δ := hlt
        have := hts (show l.slot ≤ s by omega)
        linarith
    have hLd := projectedTrace_later_proposal_head_of_lock_origin S epochOf rho hn hv hcol hnet
      hihor hboot hawake' hf' hcs' hnr' facts crossing hframe hhorizon hbudget hm le_rfl
      hya' (hta'.trans hihi) hat' le_rfl
      (by
        rcases horig with hreg | ⟨CV, hopt⟩
        · exact Or.inl ⟨hreg, hjw, hLA.trans hAD⟩
        · exact Or.inr (Or.inl ⟨ellw, CV, hca', hD, hopt, hjw, hLA⟩))
      hzip hcp hcall hip hpay
    exact hLd.tail ⟨hdU, hBU, hparent⟩
  have hf4 : 4 * ((voteK S epochOf rho).committee e.msg.slot ∩
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)}ᶜ).ncard <
      3 * (S.params (pubOf E) hn).committeeSize := by
    rw [hes]
    change 2 * ((voteK S epochOf rho).committee (s + 1) ∩
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i)}ᶜ).ncard <
      (S.params (pubOf E) hn).committeeSize at hhalfi
    omega
  have haB := vote_anchor_below_of_earlier_heads S epochOf rho hn hv hcol hy hc hS.hP hf4 hBvh
    (fun x j e' hj hx hvx hs' => ih j hj x e' hx hvx (hs'.trans hes)) holder
  -- the proposal's start lies on the voter's head path
  have hprefix : ell.frame.Anc (AC.getAnchor sp e.readPoint ell.frame (tr.time i)) d.start →
      ell.frame.Anc d.start (AC.getHead sp e.readPoint ell.frame (tr.time i)
        (ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
        (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s) := by
    intro haS
    have hwalk := Healing.Growing.proposal_walk_end_atWith hac hzip hcp hpay
    have hSQ := hwalk.2.2.anc (fun _ h => h.1) hwalk.1
    have hSP : Anc (tr.HonestBlocksAt H) d.start B :=
      (Anc.mono hPhip.2 hSQ).tail ⟨hdU, hBU, hparent⟩
    have hSv := Healing.Growing.frozen_viable_of_anchor_path_atWith hac hy hc
      (by rw [hes]; exact hBv) (Anc.mono hPhi.2 haS) hSP
    rw [hes] at hSv
    have hroot (hSr : Anc (tr.HonestBlocksAt H) d.start ellp.frame.F) :
        ell.frame.Anc d.start (AC.getHead sp e.readPoint ell.frame (tr.time i)
          (ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
          (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s) := by
      have hfrp := (hrun.cutLaw z ip _ (Compose.projAC_callAt.mp hcp) hzip).1
      rw [hfrp, Node.frame_eq, Store.toFrame_F] at hSr
      have hrootE := projectedTrace_finalized_anc_head_at_cast S epochOf rho hn hv hcol facts
        crossing hframe hhorizon hbudget hzip hy hplo hphi hilo hihi hc
        (by rw [hes]; exact hBv.1) hBvh ((Anc.mono hPhi.2 haS).trans hSr)
      have hSE := hSr.trans hrootE
      rw [hes, show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega] at hSE
      exact ProtocolBlocks.Frame.anc_tree_of_anc_U hac.localRun.coherent hPhi.1 hPhi.2
        hSv.1.1 hSE (AC.getHead_mem hPhi.1 (fun X hX => hX.1.1) _ _ _ _)
    have hip0 := hac.localRun.time_nonneg ip
    have hS' := projectedTrace_healthyBaseUpTo S epochOf rho hn hv hcol hnet hip0
      (hphi.trans hihor) hboot
      (fun y hy t hgt htc => hawake' y t (hac.localRun.antitone htc hy) hgt (htc.trans hphi))
      (hf' _ hip0 hphi) (hcs' _ hip0 hphi)
    have hf1 := hcs' _ hip0 hphi (s + 1) hgs1 hip.ge
    have hprior (X : Blk sp) (hheads : ∀ x j ev, rho.key x ∉ rho.faultyAt (tr.time j) →
        AC.VoteAt tr.projAC x j ev → tr.time j ≤ sp.ts (s + 1 : Nat) + sp.Δ →
        ev.msg.slot = s → AC.VoteExtends (tr.HonestBlocksAt H) ev.msg X) (hXS :
        Anc (tr.HonestBlocksAt H) d.start X) :
        ell.frame.Anc d.start (AC.getHead sp e.readPoint ell.frame (tr.time i)
          (ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame (s + 1)))
          (AC.mergedVoteView sp e.readPoint ell.frame (s + 1)) s) :=
      projectedTrace_honest_prefix_of_prior_votes S epochOf rho hn hv hcol hnet hihor hboot hawake'
        hf' hcs' hnr' (by linarith) le_rfl
        (fun x j ev hx hvx hs' => by
          have hjt := hvt x j ev hx hvx
          rw [hs'] at hjt
          obtain ⟨R, hR, hRr, hXR⟩ := hheads x j ev hx hvx (by linarith) hs'
          exact ⟨R, hR, hRr, hXS.trans hXR⟩) hy hc hes hSv haS
    subst hdes
    rcases projectedTrace_proposal_start_live_origin S epochOf rho hn hv hcol (s₀ := s₀ + sp.k)
      hip0 hS'.hP (by omega) hf1 (by change s₀ + sp.k + sp.k ≤ s + 1; omega) hzip hcp hcall hip
      le_rfl hpay with
      he | ⟨l, hl, hls₀, hold, B', hB', hB'r, hSB'⟩
    · exact hroot (he ▸ .refl)
    rcases projectedTrace_proposal_lock_origin_cases S epochOf rho hn hv hcol hzip hcp hip hl hold
      hB' hB'r hSB' with hbelow | ⟨a', hai', D, hza', hgap, hXD, hreg⟩ |
      ⟨a', hai', D, CV, hza', hopt, hXD⟩ |
      ⟨a', hai', D, CV, ellw, Q, hza', hlt, hopt, hcw, hlo', hat', -, hvQ, hXD, hXQ⟩
    · exact hroot hbelow
    · exact hprior D (projectedTrace_regular_later_heads_of_lock_origin S epochOf rho hn hv hcol
        hnet hihor hboot hawake' hf' hcs' hnr' facts crossing hframe hhorizon hbudget hm
        (N := s) (by linarith) hza' ((hac.localRun.time_mono hai'.le).trans hphi) hreg hls₀
        (by omega) s (by omega) le_rfl).1 hXD
    · have hFD : Anc (tr.HonestBlocksAt H) ell.frame.F D :=
        (Anc.mono hPhi.2 (hPhi.1.rooted.2 d.start (Frame.viableTree_subset hSv).1)).trans hXD
      exact projectedTrace_optimistic_prefix_before S epochOf rho hn hv hcol hnet hboot
        (by linarith) (by linarith) hza' hy hopt hXD hc hes hFD hSv haS
        (hcs' _ ht0 hihi s (by linarith) (by rw [hdeadline]; linarith))
    · have halo' : sp.ts s₀ ≤ tr.time a' := (hts (show s₀ ≤ l.slot by omega)).trans hlo'
      exact hprior d.start (fun x j ev hx hvx hj hs' =>
        (projectedTrace_optimistic_later_heads_of_lock_origin S epochOf rho hn hv hcol hnet hihor
          hboot hawake' hf' hcs' hnr' facts crossing hframe hhorizon hbudget hm (N := s)
          (by linarith) hza' hopt hXD hXQ (by omega) (by omega) hza' halo'
          ((hac.localRun.time_mono hai'.le).trans hphi) hcw hat' hvQ s (by omega) le_rfl).1
          x j ev hx hvx hj hs') .refl
  exact proposal_path_head_eq S epochOf rho hn hv hcol hzip hy hcp hip hpay hc hes hBs hparent
    (by rw [hprop]; exact hzi) hBv hvQy hviews hreflect hviable haB hprefix


/-- The bounded next-slot producer: under the warm regime of
`projectedTrace_warm_vote_heads_eq`, with the selected window and its budgets
extended to `ts (u + 1) + Δ ≤ b`, every honest slot-`(u + 1)` vote up to `b`
extends the warm proposal `B`. No next-slot proposer is assumed honest. -/
theorem projectedTrace_warm_next_votes_extend
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {g b : Time} {s₀ u M : Nat} {isTop : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t})
      ((S.params (pubOf E) hn).ts s₀)
      ((S.params (pubOf E) hn).ts (u + 1 : Nat) + (S.params (pubOf E) hn).Δ) M isTop J)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon,
      (S.params (pubOf E) hn).ts (u + 1 : Nat) + (S.params (pubOf E) hn).Δ ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤
        (S.params (pubOf E) hn).ts (u + 1 : Nat) + (S.params (pubOf E) hn).Δ →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k →
        facts.LiveBudget cfg
          ((S.params (pubOf E) hn).ts (u + 1 : Nat) + (S.params (pubOf E) hn).Δ))
    (hnet : rho.log.PSync rho.point g) (hb : b ≤ rho.horizon)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ b →
      (projectedTrace S epochOf rho hn).awake y t)
    (hf : ∀ d, 0 ≤ d → d ≤ b →
      3 * ({x | rho.key x ∉ rho.faultyAt d}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ d, 0 ≤ d → d ≤ b → ∀ s : Nat,
      AC.gbar g ≤ (S.params (pubOf E) hn).ts s → (S.params (pubOf E) hn).ts s ≤ d →
      2 * ((voteK S epochOf rho).committee s ∩ {x | rho.key x ∉ rho.faultyAt d}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ b →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s₀)
    (hwarm : s₀ + 2 * (S.params (pubOf E) hn).k ≤ u)
    (hub : (S.params (pubOf E) hn).ts (u + 1 : Nat) + (S.params (pubOf E) hn).Δ ≤ b)
    {B : Blk (S.params (pubOf E) hn)} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) z q a B)
    (hta : (projectedTrace S epochOf rho hn).time a = (S.params (pubOf E) hn).ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn u)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ)) :
    ∀ x i e, rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x i e →
      (projectedTrace S epochOf rho hn).time i ≤ b → e.msg.slot = u + 1 →
      AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) e.msg B := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hΔ := sp.toParams.hΔ
  have hk := sp.two_le_k
  change s₀ + 2 * sp.k ≤ u at hwarm
  have hts {p q : Nat} (hpq : p ≤ q) : sp.ts p ≤ sp.ts q :=
    (AC.ts_le_iff sp).mpr (by exact_mod_cast hpq)
  have hnext := AC.ts_succ u (sp := sp)
  have hs₀u : sp.ts s₀ ≤ sp.ts u := hts (by omega)
  have hlow : sp.ts u + sp.Δ ≤ sp.ts (u + 1 : Nat) + sp.Δ := by linarith
  have hheads := projectedTrace_warm_vote_heads_eq S epochOf rho hn hv hcol facts crossing
    (hframe.mono le_rfl hlow) (fun horizon hh => hlow.trans (hhorizon horizon hh))
    (fun y j hy hlo hhi cfg Q root k hcount => facts.live_mono cfg _ _
      (hbudget y j hy hlo (hhi.trans hlow) cfg Q root k hcount) hlow)
    hnet hb hboot hawake hf hcs hnr hm hwarm ((hlow.trans hub)) hBs ho hta hdes hz
  obtain ⟨w, c, ellw, Q, hw, hcl, hch, hct, hcw, hvQ, hBQ⟩ :=
    projectedTrace_warm_early_viable_call S epochOf rho hn hv hcol facts crossing
      (hframe.mono le_rfl hlow) (fun horizon hh => hlow.trans (hhorizon horizon hh))
      (fun y j hy hlo hhi cfg Q root k hcount => facts.live_mono cfg _ _
        (hbudget y j hy hlo (hhi.trans hlow) cfg Q root k hcount) hlow)
      hnet (fun y j hy hr hj => hnr y j hy (Compose.projAC_restartAt.mpr hr)
        (hj.trans (hlow.trans hub)))
      (by linarith) (by omega) hBs ho hta hz
      (hawake z _ hz (by linarith) (hlow.trans hub))
  have hBU : B ∈ tr.HonestBlocksAt (fun t => {x | rho.key x ∉ rho.faultyAt t}) := by
    rcases eq_or_ne B Q with rfl | hne
    · have hW := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg c)).localRun hw
        ((Trace.upTo_callAt _).mpr ⟨le_rfl, hcw⟩)
      exact hW.2 (hW.1.viableHeads_subset hvQ)
    · exact (Anc.mem hBQ hne).1
  have hnv := projectedTrace_next_votes_of_early_call S epochOf rho hn hv hcol hnet (hub.trans hb)
    hboot (fun y t hy hg ht => hawake y t hy hg (ht.trans hub))
    (fun d h0 hd => hf d h0 (hd.trans hub)) (fun d h0 hd => hcs d h0 (hd.trans hub))
    (fun y j hy hr hj => hnr y j hy hr (hj.trans hub)) facts crossing hframe hhorizon hbudget
    (by linarith) (by linarith) (by linarith) hBQ hw (hs₀u.trans hcl)
    (hch.trans hlow) hcw hct hvQ
    (fun y i e hy hvote _ hes => ⟨B, hBU, (hheads y i e hy hvote hes).symm, .refl⟩)
  intro x i e hx hvote _ hes
  have hrj := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  obtain ⟨ellx, hcx, hex⟩ := hvote
  have hcx' : AC.CastAt (tr.projAC.upTo (tr.time i)) x i ellx e :=
    ⟨(Trace.upTo_callAt _).mpr ⟨le_rfl, hcx⟩, hex⟩
  have ht := AC.vote_time_leU hrj.toU hx ⟨ellx, hcx'⟩
  have hsl := (AC.castAt_specU hrj.toU hx hcx').2.1
  change tr.time i ≤ sp.ts (sp.slot (tr.time i)) + sp.Δ at ht
  change e.msg.slot = sp.slot (tr.time i) at hsl
  rw [← hsl, hes] at ht
  exact hnv x i e hx ⟨ellx, hcx, hex⟩ ht hes

/-- Fixed-reader warm selection: under the regime of
`projectedTrace_warm_vote_heads_eq`, at every actual honest update of slot `u`
up to `b` whose frame holds `B`, the raw confirmation and the fast selection
both return `B`. Joining at the vote deadline is derived from the scoped
restart bound. -/
theorem projectedTrace_warm_update_selection
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {g b : Time} {s₀ u M : Nat} {isTop : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t})
      ((S.params (pubOf E) hn).ts s₀)
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ) M isTop J)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon,
      (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤
        (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k →
        facts.LiveBudget cfg ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ))
    (hnet : rho.log.PSync rho.point g) (hb : b ≤ rho.horizon)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ b →
      (projectedTrace S epochOf rho hn).awake y t)
    (hf : ∀ d, 0 ≤ d → d ≤ b →
      3 * ({x | rho.key x ∉ rho.faultyAt d}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ d, 0 ≤ d → d ≤ b → ∀ s : Nat,
      AC.gbar g ≤ (S.params (pubOf E) hn).ts s → (S.params (pubOf E) hn).ts s ≤ d →
      2 * ((voteK S epochOf rho).committee s ∩ {x | rho.key x ∉ rho.faultyAt d}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ b →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s₀)
    (hwarm : s₀ + 2 * (S.params (pubOf E) hn).k ≤ u)
    (hub : (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ ≤ b)
    {B : Blk (S.params (pubOf E) hn)} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) z q a B)
    (hta : (projectedTrace S epochOf rho hn).time a = (S.params (pubOf E) hn).ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn u)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ))
    {y : Fin (Fintype.card V)} {k : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hu : AC.UpdateAt (projectedTrace S epochOf rho hn).projAC y k u ell)
    (hkb : (projectedTrace S epochOf rho hn).time k ≤ b) (hB : B ∈ ell.frame.tree) :
    AC.getConfirmation (S.params (pubOf E) hn)
        ((projectedTrace S epochOf rho hn).projAC.state y k) ell.frame u = some B ∧
      AC.fastSelect (S.params (pubOf E) hn)
        ((projectedTrace S epochOf rho hn).projAC.state y k) ell.frame u B = some B := by
  let sp := S.params (pubOf E) hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hΔ := sp.toParams.hΔ
  have hk := sp.two_le_k
  change s₀ + 2 * sp.k ≤ u at hwarm
  have hprev : sp.ts s₀ ≤ sp.ts ((u : Int) - 1) :=
    (AC.ts_le_iff sp).mpr (by omega)
  have hsu : sp.ts s₀ ≤ sp.ts u := (AC.ts_le_iff sp).mpr (by omega)
  have hm' : AC.gbar g + 4 * sp.Δ ≤ sp.ts s₀ := hm
  have hslot : sp.slot (sp.ts u + sp.Δ) = u :=
    AC.slot_of_mem sp u (by linarith) (by rw [AC.ts_succ]; linarith)
  have hun := projectedTrace_warm_vote_heads_eq S epochOf rho hn hv hcol facts crossing hframe
    hhorizon hbudget hnet hb hboot hawake hf hcs hnr hm hwarm hub hBs ho hta hdes hz
  have hza : rho.key z ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a) := by
    rw [hta]
    exact fun h => hz (rho.faultyAt_mono (le_add_of_nonneg_right hΔ.le) h)
  refine projectedTrace_update_selection_of_unanimous_votes S epochOf rho hn hv hcol hnet hb hboot
    hawake hf hcs (u := u) (by linarith) hnr ?_ hBs ho hza hta hun hy hu hkb hB
  intro x hx j hj hjt
  have h := hnr x j (hac.localRun.antitone hjt hx) hj (hjt.trans hub)
  change (projectedTrace S epochOf rho hn).time j ≤ sp.ts ((sp.slot (sp.ts u + sp.Δ) : Int) - 1)
  rw [hslot]
  linarith

/-- An honest optimistic lock has an honest supporter: a slot-`j` vote, cast no
later than the write, whose head is above the locked block. -/
private theorem optimistic_honest_supporter
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {x : Fin (Fintype.card V)} {a j : Nat} {D : Blk (S.params (pubOf E) hn)}
    {CV : Set (AC.Vote (Fintype.card V))}
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a))
    (hopt : AC.OptimisticLockAt (projectedTrace S epochOf rho hn).projAC x a j D CV)
    (hf : 2 * ((voteK S epochOf rho).committee j ∩
      {y | rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a)}ᶜ).ncard <
      (S.params (pubOf E) hn).committeeSize) :
    (projectedTrace S epochOf rho hn).time a <
        (S.params (pubOf E) hn).ts j + 2 * (S.params (pubOf E) hn).Δ ∧
      ∃ w a' e R, a' ≤ a ∧
        rho.key w ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a') ∧
        AC.VoteAt (projectedTrace S epochOf rho hn).projAC w a' e ∧ e.msg.slot = j ∧
        R ∈ (projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t}) ∧ R.root = e.msg.head ∧
        Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {y | rho.key y ∉ rho.faultyAt t})) D R := by
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hm := hac.localRun.time_mono
  have hr := hac.upTo (hac.localRun.time_nonneg a)
  have hPK := projectedTrace_committeePAt S epochOf rho hn hv hcol
  have hopt' := (AC.upTo_optimisticLockAt hm).mpr ⟨le_rfl, hopt⟩
  have hle : ∀ q < a + 1, tr.projAC.time q ≤ tr.projAC.time a :=
    fun q hq => hm (Nat.lt_succ_iff.mp hq)
  obtain ⟨hta, hcount, ell, A, hpt, -, hCV, hvote, hvK⟩ :=
    AC.optimisticLockAt_spec hr hx hopt' (voteK S epochOf rho) (fun σ v hv' => by
      rw [Trace.upTo_state tr.projAC x (d := tr.projAC.time a) hle] at hv'
      exact hPK.1 (tr.time a) x hx (a + 1) hle σ v hv')
  have hPhi := AC.frameIn_of_callAt hr.localRun hx hpt.1
  obtain ⟨w, ⟨v, hvCV, rfl⟩, hwH⟩ :=
    Set.exists_mem_notMem_of_ncard_lt_ncard
      (s := (voteK S epochOf rho).committee j ∩
        {y | rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a)}ᶜ)
      (t := AC.voters CV) (by omega)
  have hvH : rho.key v.val ∉ rho.faultyAt (tr.time a) := by
    intro h
    exact hwH ⟨hvK ⟨v, hvCV, rfl⟩, fun h' => h' h⟩
  obtain ⟨-, hvs, R, hR, hRr, hDR⟩ := hCV v hvCV
  obtain ⟨a', ha', e, he, hev⟩ := hvote v hvCV hvH
  obtain ⟨hta', he⟩ := AC.upTo_voteAt.mp he
  subst hev
  exact ⟨hta, e.msg.val, a', e, R, ha', hac.localRun.antitone hta' hvH, he, hvs, hPhi.2 hR,
    hRr, Anc.mono hPhi.2 hDR⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Warm held locks are compatible with the warm proposal, up to a window top `hi`.**
Under the regime of `projectedTrace_warm_vote_heads_eq` with the window up to
`hi ≤ b`, `t_u + Δ ≤ hi`, given that every honest vote of a later slot up to `hi`
extends `B` (`hlater`), every lock live at slot `u + 1` that an honest node holds at a
cut up to `hi` names a block compatible with the actual honest proposal `B` of slot
`u`. An origin before `t_u` is below `B`'s parent; a later regular origin of label `j` is
extended by the honest slot-`(j + 1)` votes, and a later optimistic one by an honest
supporter of its slot: votes of slot `u` name `B`, and later ones extend it. -/
theorem projectedTrace_warm_lock_compatible_of_later
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {g b hi : Time} {s₀ u M : Nat} {isTop : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t})
      ((S.params (pubOf E) hn).ts s₀) hi M isTop J)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hnet : rho.log.PSync rho.point g) (hb : b ≤ rho.horizon)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ b →
      (projectedTrace S epochOf rho hn).awake y t)
    (hf : ∀ d, 0 ≤ d → d ≤ b →
      3 * ({x | rho.key x ∉ rho.faultyAt d}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ d, 0 ≤ d → d ≤ b → ∀ s : Nat,
      AC.gbar g ≤ (S.params (pubOf E) hn).ts s → (S.params (pubOf E) hn).ts s ≤ d →
      2 * ((voteK S epochOf rho).committee s ∩ {x | rho.key x ∉ rho.faultyAt d}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ b →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s₀)
    (hwarm : s₀ + 2 * (S.params (pubOf E) hn).k ≤ u)
    (hlow : (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ ≤ hi) (hub : hi ≤ b)
    {B : Blk (S.params (pubOf E) hn)} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) z q a B)
    (hta : (projectedTrace S epochOf rho hn).time a = (S.params (pubOf E) hn).ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn u)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ))
    (hlater : ∀ r, u + 1 ≤ r → ∀ x j e,
      rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      AC.VoteAt (projectedTrace S epochOf rho hn).projAC x j e →
      (projectedTrace S epochOf rho hn).time j ≤ hi → e.msg.slot = r →
      AC.VoteExtends ((projectedTrace S epochOf rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) e.msg B) :
    ∀ y i, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).time i ≤ hi →
      ∀ l ∈ ((projectedTrace S epochOf rho hn).state y i).ac.locks,
        u + 1 ≤ l.slot + (S.params (pubOf E) hn).k →
      ∀ L ∈ ((projectedTrace S epochOf rho hn).state y i).fg.tree, L.root = l.block →
        Compatible ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {x | rho.key x ∉ rho.faultyAt t})) B L := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  let H := fun t => {x | rho.key x ∉ rho.faultyAt t}
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hU := hac.localRun.coherent
  have hΔ := sp.toParams.hΔ
  have hk := sp.two_le_k
  change s₀ + 2 * sp.k ≤ u at hwarm
  have hts {p q : Nat} (hpq : p ≤ q) : sp.ts p ≤ sp.ts q :=
    (AC.ts_le_iff sp).mpr (by exact_mod_cast hpq)
  have hnext := AC.ts_succ u (sp := sp)
  have hgap : ∀ p q c : Nat, p + c ≤ q → sp.ts p + 4 * sp.Δ * c ≤ sp.ts q := by
    intro p q c h
    have h' : ((p : Int) + c) ≤ q := by exact_mod_cast h
    simp only [AC.ACParams.ts]
    nlinarith [mul_le_mul_of_nonneg_left h' (show (0 : Time) ≤ 4 * sp.Δ by linarith)]
  have hlt_gap : ∀ p q c : Nat, q + c ≤ p → sp.ts p < sp.ts q + 4 * sp.Δ * c →
      False := fun p q c h hlt => by
    have := hgap q p c h
    linarith
  have hs₀u : sp.ts s₀ ≤ sp.ts u := hts (by omega)
  have hhib : hi ≤ rho.horizon := hub.trans hb
  -- the regime restricted to the window top
  have hawake' : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ hi →
      tr.awake y t := fun y t hy hg ht => hawake y t hy hg (ht.trans hub)
  have hf' : ∀ d, 0 ≤ d → d ≤ hi →
      3 * ({x | rho.key x ∉ rho.faultyAt d}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1 := fun d h0 hd => hf d h0 (hd.trans hub)
  have hcs' : ∀ d, 0 ≤ d → d ≤ hi → ∀ r : Nat,
      AC.gbar g ≤ sp.ts r → sp.ts r ≤ d →
      2 * ((voteK S epochOf rho).committee r ∩ {x | rho.key x ∉ rho.faultyAt d}ᶜ).ncard <
        sp.committeeSize := fun d h0 hd => hcs d h0 (hd.trans hub)
  have hnr' : ∀ y j, rho.key y ∉ rho.faultyAt (tr.time j) → tr.projAC.RestartAt y j →
      tr.time j ≤ hi → tr.time j ≤ AC.gbar g :=
    fun y j hy hr hj => hnr y j hy hr (hj.trans hub)
  -- the slot-`u` heads
  have hheads := projectedTrace_warm_vote_heads_eq S epochOf rho hn hv hcol facts crossing
    (hframe.mono le_rfl hlow) (fun horizon hh => hlow.trans (hhorizon horizon hh))
    (fun y j hy hlo hhi cfg Q root k hcount => facts.live_mono cfg _ _
      (hbudget y j hy hlo (hhi.trans hlow) cfg Q root k hcount) hlow)
    hnet hb hboot hawake hf hcs hnr hm hwarm (hlow.trans hub) hBs ho hta hdes hz
  -- the actual proposal of slot `u`
  obtain ⟨ip, ellp, d, pay, hcp, hcall, hpay, htip, hparent, -, -, -, jB, -, hacc, hjB⟩ :=
    ownProposalAt_honestProposal S epochOf rho hn ho (by rw [hBs]; exact hta)
  rw [hBs] at htip hjB
  have hzip : rho.key z ∉ rho.faultyAt (tr.time ip) :=
    hac.localRun.antitone (by rw [show tr.time ip = sp.ts u from htip]; linarith) hz
  have hzjB : rho.key z ∉ rho.faultyAt (tr.time jB) :=
    hac.localRun.antitone (by rw [show tr.time jB = sp.ts u from hjB]; linarith) hz
  have hPhip := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg ip)).localRun hzip
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hcp⟩)
  have hdU : d.head ∈ tr.HonestBlocksAt H := by
    obtain ⟨hst, hsQ⟩ := AC.acProposal_ancestry hPhip.1 hpay
    by_cases h : d.start = d.head
    · exact hPhip.2 (h ▸ hst)
    · exact hPhip.2 (Anc.mem hsQ h).2
  have hBU : B ∈ tr.HonestBlocksAt H := by
    have hrB := (hac.upTo (hac.localRun.time_nonneg jB)).localRun
    obtain ⟨ℓB, hcB, hcallB⟩ := hacc
    have hcB' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hcB⟩
    exact (AC.frameIn_of_callAt hrB hzjB hcB').2
      ((AC.accept_new sp hrB hzjB ⟨ℓB, hcB', hcallB⟩).1 ℓB hcB')
  have hdB : Anc (tr.HonestBlocksAt H) d.head B := .single ⟨hdU, hBU, hparent⟩
  -- an honest committee member at a cut
  have hmember : ∀ (m c : Nat), AC.gbar g ≤ sp.ts m → sp.ts m ≤ tr.time c →
      tr.time c ≤ hi → ∃ w, w ∈ (voteK S epochOf rho).committee m ∩
        {x | rho.key x ∉ rho.faultyAt (tr.time c)} := by
    intro m c hgm hmc hchi
    have h : 2 * ((voteK S epochOf rho).committee m ∩
        {x | rho.key x ∉ rho.faultyAt (tr.time c)}ᶜ).ncard < sp.committeeSize :=
      hcs' _ (hac.localRun.time_nonneg c) hchi m hgm hmc
    have hK : ((voteK S epochOf rho).committee m).ncard = sp.committeeSize :=
      voteK_ncard S epochOf rho hn hv m
    obtain ⟨w, hw, hwn⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (s := (voteK S epochOf rho).committee m ∩ {x | rho.key x ∉ rho.faultyAt (tr.time c)}ᶜ)
      (t := (voteK S epochOf rho).committee m) (by rw [hK]; omega)
    exact ⟨w, hw, fun h => hwn ⟨hw, fun h' => h' h⟩⟩
  intro y i hy hih l hl hlive L hL hLr
  change u + 1 ≤ l.slot + sp.k at hlive
  have hstate : tr.projAC.state y i = (tr.state y i).ac := by
    rw [projectedTrace_projAC, nativeACTrace_state, projectedTrace_state, project_eq]
  rw [← hstate] at hl
  obtain ⟨a, hai, ellw, D, hya, hca, hD, horig, A, hA, hAr, hAD⟩ :=
    projectedTrace_stored_lock_origin S epochOf rho hn hv hcol hy hl
  have hLU : L ∈ tr.HonestBlocksAt H :=
    ⟨y, i, tr.time i, hac.localRun.time_nonneg i, fun _ hq => hac.localRun.time_mono hq.le,
      hy, hL⟩
  obtain rfl : A = L := hU.1 hA hLU (hAr.trans hLr.symm)
  have hW := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg a)).localRun hya
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hca⟩)
  have hLD : Anc (tr.HonestBlocksAt H) A D :=
    hAD.trans ((AC.viableAncestor_anc hW.1 hD).2.mono hW.2)
  have hahi : tr.time a ≤ hi := (hac.localRun.time_mono hai.le).trans hih
  have hjw : s₀ + sp.k ≤ l.slot := by omega
  have ha0 := hac.localRun.time_nonneg a
  -- `D` and `B` below one block give compatibility
  have hjoin : ∀ R, Anc (tr.HonestBlocksAt H) D R → Anc (tr.HonestBlocksAt H) B R →
      Compatible (tr.HonestBlocksAt H) B A := by
    intro R hDR hBR
    rcases Anc.total hU hDR hBR with h | h
    · exact Or.inr (hLD.trans h)
    · exact Anc.total hU (hLD.trans hDR) hBR |>.symm
  -- origins before `t_u` are below the proposal's parent
  have hearly : tr.time a < sp.ts u → Compatible (tr.HonestBlocksAt H) B A := by
    intro hat
    have hLd := projectedTrace_later_proposal_head_of_lock_origin S epochOf rho hn hv hcol hnet
      hhib hboot hawake' hf' hcs' hnr' facts crossing hframe hhorizon hbudget hm
      (N := u) hlow hya hahi hat le_rfl
      (by
        rcases horig with hreg | ⟨CV, hopt⟩
        · exact Or.inl ⟨hreg, hjw, hLD⟩
        · exact Or.inr (Or.inl ⟨ellw, CV, hca, hD, hopt, hjw, hAD⟩))
      hzip hcp hcall htip hpay
    exact Or.inr (hLd.trans hdB)
  rcases horig with hreg | ⟨CV, hopt⟩
  · -- a regular origin of label `j`, written at `t_j + 6Δ`
    have hwrite : tr.time a = sp.ts l.slot + 6 * sp.Δ := by
      rcases hreg with ⟨_, _, _, hu, _, _, _⟩ | ⟨_, _, hu, _, _⟩
      all_goals exact hu.2.2.1
    rcases Nat.lt_or_ge (l.slot + 1) u with hlt | hge
    · apply hearly
      have := hgap l.slot u 2 (by omega)
      push_cast at this
      linarith
    have hsucc := AC.ts_succ l.slot (sp := sp)
    have hN : sp.ts (l.slot + 1 : Nat) + sp.Δ ≤ hi := by linarith
    -- the honest votes of slot `j + 1` up to `hi` extend `D`
    have hext := (projectedTrace_regular_later_heads_of_lock_origin S epochOf rho hn hv hcol hnet
      hhib hboot hawake' hf' hcs' hnr' facts crossing hframe hhorizon hbudget hm
      (N := l.slot + 1) hN hya hahi hreg hjw le_rfl (l.slot + 1) le_rfl le_rfl).1
    -- a witness vote of slot `j + 1` from an honest committee member at the writing cut
    obtain ⟨w, hw⟩ := hmember (l.slot + 1) a
      (by have := hts (show s₀ ≤ l.slot + 1 by omega); linarith) (by linarith) hahi
    obtain ⟨j, e, hvote, hes, hjt⟩ := projectedTrace_warm_vote_batch S epochOf rho hn hv hcol hnet
      hb hboot hawake hf hcs hnr (m := l.slot + 1) (c := a)
      (by have := hts (show s₀ ≤ l.slot + 1 by omega); linarith) (by linarith)
      (hahi.trans hub) w hw
    have hjm : tr.time j ≤ tr.time a := hjt.trans (by linarith)
    have hwj : rho.key w ∉ rho.faultyAt (tr.time j) := hac.localRun.antitone hjm hw.2
    obtain ⟨R, hR, hRr, hDR⟩ := hext w j e hwj hvote (hjm.trans hahi) hes
    rcases Nat.lt_or_ge (l.slot + 1) (u + 1) with hlu | hlu
    · -- label `u − 1`: the slot-`u` votes name `B`
      have hes' : e.msg.slot = u := by omega
      obtain rfl : R = B := hU.1 hR hBU (hRr.trans (hheads w j e hwj hvote hes'))
      exact Or.inr (hLD.trans hDR)
    · -- label at least `u`: the later votes extend both
      obtain ⟨R', hR', hR'r, hBR'⟩ :=
        hlater (l.slot + 1) hlu w j e hwj hvote (hjm.trans hahi) hes
      obtain rfl : R' = R := hU.1 hR' hR (hR'r.trans hRr.symm)
      exact hjoin R' hDR hBR'
  · -- an optimistic origin of slot `j`, written at a time of slot `j`
    have hgj : ∀ j : Nat, u ≤ j → AC.gbar g ≤ sp.ts j := fun j h => by
      have := hts (show s₀ ≤ j by omega)
      linarith
    obtain ⟨-, -, -, hslot, -⟩ := id hopt
    have hlo : sp.ts l.slot ≤ tr.time a :=
      (AC.ts_le_iff_le_slot sp ha0 l.slot).2 (by rw [hslot])
    rcases Nat.lt_or_ge l.slot u with hlu | hlu
    · apply hearly
      by_contra h
      have := (AC.ts_le_iff_le_slot sp ha0 u).1 (not_lt.mp h)
      rw [hslot] at this
      omega
    obtain ⟨-, w, a', e, R, ha', hw, hvote, hes, hR, hRr, hDR⟩ :=
      optimistic_honest_supporter S epochOf rho hn hv hcol hya hopt
        (hcs' _ ha0 hahi l.slot (hgj l.slot hlu) hlo)
    have ha'hi : tr.time a' ≤ hi := (hac.localRun.time_mono ha').trans hahi
    rcases Nat.lt_or_ge u l.slot with hul | hul
    · -- a later slot: the supporter's head extends `B`
      obtain ⟨R', hR', hR'r, hBR'⟩ := hlater l.slot hul w a' e hw hvote ha'hi hes
      obtain rfl : R' = R := hU.1 hR' hR (hR'r.trans hRr.symm)
      exact hjoin R' hDR hBR'
    · -- slot `u`: the supporter's head is `B`
      obtain rfl : l.slot = u := le_antisymm hul hlu
      obtain rfl : R = B := hU.1 hR hBU (hRr.trans (hheads w a' e hw hvote hes))
      exact Or.inr (hLD.trans hDR)

set_option backward.isDefEq.respectTransparency false in
/-- **Warm held locks are compatible with the warm proposal.** Under the regime of
`projectedTrace_warm_next_votes_extend` with the window extended to
`t_{u+1} + 2Δ ≤ b`, every lock live at slot `u + 1` that an honest node holds at a
cut up to `t_{u+1} + 2Δ` names a block compatible with the actual honest proposal
`B` of slot `u`. -/
theorem projectedTrace_warm_update_lock_compatible
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {g b : Time} {s₀ u M : Nat} {isTop : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S epochOf rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t})
      ((S.params (pubOf E) hn).ts s₀)
      ((S.params (pubOf E) hn).ts (u + 1 : Nat) + 2 * (S.params (pubOf E) hn).Δ) M isTop J)
    (hhorizon : ∀ horizon ∈ (projectedTrace S epochOf rho hn).observationHorizon,
      (S.params (pubOf E) hn).ts (u + 1 : Nat) + 2 * (S.params (pubOf E) hn).Δ ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (S.params (pubOf E) hn).ts s₀ ≤ (projectedTrace S epochOf rho hn).time j →
      (projectedTrace S epochOf rho hn).time j ≤
        (S.params (pubOf E) hn).ts (u + 1 : Nat) + 2 * (S.params (pubOf E) hn).Δ →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k →
        facts.LiveBudget cfg
          ((S.params (pubOf E) hn).ts (u + 1 : Nat) + 2 * (S.params (pubOf E) hn).Δ))
    (hnet : rho.log.PSync rho.point g) (hb : b ≤ rho.horizon)
    (hboot : ∀ v t, max g 0 ≤ t → t ≤ rho.horizon →
      t ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt t → E.awake v t = true)
    (hawake : ∀ y t, rho.key y ∉ rho.faultyAt t → AC.gbar g ≤ t → t ≤ b →
      (projectedTrace S epochOf rho hn).awake y t)
    (hf : ∀ d, 0 ≤ d → d ≤ b →
      3 * ({x | rho.key x ∉ rho.faultyAt d}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
        Fintype.card V - 1)
    (hcs : ∀ d, 0 ≤ d → d ≤ b → ∀ s : Nat,
      AC.gbar g ≤ (S.params (pubOf E) hn).ts s → (S.params (pubOf E) hn).ts s ≤ d →
      2 * ((voteK S epochOf rho).committee s ∩ {x | rho.key x ∉ rho.faultyAt d}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize)
    (hnr : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time j) →
      (projectedTrace S epochOf rho hn).projAC.RestartAt y j →
      (projectedTrace S epochOf rho hn).time j ≤ b →
      (projectedTrace S epochOf rho hn).time j ≤ AC.gbar g)
    (hm : AC.gbar g + 4 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s₀)
    (hwarm : s₀ + 2 * (S.params (pubOf E) hn).k ≤ u)
    (hub : (S.params (pubOf E) hn).ts (u + 1 : Nat) + 2 * (S.params (pubOf E) hn).Δ ≤ b)
    {B : Blk (S.params (pubOf E) hn)} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S epochOf rho hn) z q a B)
    (hta : (projectedTrace S epochOf rho hn).time a = (S.params (pubOf E) hn).ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn u)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ)) :
    ∀ y i, rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time i) →
      (projectedTrace S epochOf rho hn).time i ≤
        (S.params (pubOf E) hn).ts (u + 1 : Nat) + 2 * (S.params (pubOf E) hn).Δ →
      ∀ l ∈ ((projectedTrace S epochOf rho hn).state y i).ac.locks,
        u + 1 ≤ l.slot + (S.params (pubOf E) hn).k →
      ∀ L ∈ ((projectedTrace S epochOf rho hn).state y i).fg.tree, L.root = l.block →
        Compatible ((projectedTrace S epochOf rho hn).HonestBlocksAt
          (fun t => {x | rho.key x ∉ rho.faultyAt t})) B L := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hΔ := sp.toParams.hΔ
  have hnext := AC.ts_succ u (sp := sp)
  have hmid : sp.ts (u + 1 : Nat) + sp.Δ ≤ sp.ts (u + 1 : Nat) + 2 * sp.Δ := by linarith
  have hnextv := projectedTrace_warm_next_votes_extend S epochOf rho hn hv hcol facts crossing
    (hframe.mono le_rfl hmid) (fun horizon hh => hmid.trans (hhorizon horizon hh))
    (fun y j hy hlo hhi cfg Q root k hcount => facts.live_mono cfg _ _
      (hbudget y j hy hlo (hhi.trans hmid) cfg Q root k hcount) hmid)
    hnet hb hboot hawake hf hcs hnr hm hwarm (hmid.trans hub) hBs ho hta hdes hz
  refine projectedTrace_warm_lock_compatible_of_later S epochOf rho hn hv hcol facts crossing hframe
    hhorizon hbudget hnet hb hboot hawake hf hcs hnr hm hwarm (by linarith) hub hBs ho hta hdes hz
    (fun r hr x j e hx hvote hjhi hes => ?_)
  rcases Nat.lt_or_ge r (u + 2) with hr2 | hr2
  · exact hnextv x j e hx hvote (hjhi.trans hub) (by omega)
  · exfalso
    obtain ⟨ell, hc⟩ := hvote
    have hslot := (AC.castAt_specU (hac.upTo (hac.localRun.time_nonneg j)).localRun.toU hx
      (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1.symm.trans hes
    change sp.slot (tr.time j) = r at hslot
    have hle := (AC.ts_le_iff_le_slot sp (hac.localRun.time_nonneg j) r).mpr
      (by change (r : Int) ≤ (sp.slot (tr.time j) : Int); rw [hslot])
    have h2 : sp.ts (u + 1 : Nat) + 4 * sp.Δ ≤ sp.ts r := by
      have hr' : ((u : Int) + 2) ≤ r := by exact_mod_cast hr2
      simp only [AC.ACParams.ts]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hr' (show (0 : Time) ≤ 4 * sp.Δ by linarith)]
    change tr.time j ≤ sp.ts (u + 1 : Nat) + 2 * sp.Δ at hjhi
    change sp.ts r ≤ tr.time j at hle
    have hΔ2 : (0 : Time) < sp.Δ := hΔ
    linarith

end Consensus.Goldilocks.Dynasty.Simulation

end
