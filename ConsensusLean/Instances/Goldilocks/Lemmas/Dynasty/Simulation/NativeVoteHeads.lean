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
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Separate the causal current-slot argument from the older-lock transport.
The latter is supplied by the selected frame window, not by vote unanimity. -/
private theorem vote_anchor_below_of_earlier_heads
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S P rho hn).projAC y i ell e)
    (hP : AC.CommitteeP (voteK S P rho)
      ((projectedTrace S P rho hn).projAC.upTo ((projectedTrace S P rho hn).time i))
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time i)})
    (hf : 4 * ((voteK S P rho).committee e.msg.slot ∩
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time i)}ᶜ).ncard <
        3 * (S.params (pubOf E) hn).committeeSize)
    {B : Blk (S.params (pubOf E) hn)} (hB : B ∈ ell.frame.viableHeads)
    (hIH : ∀ x j e', j < i →
      rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time j) →
      AC.VoteAt (projectedTrace S P rho hn).projAC x j e' →
      e'.msg.slot = e.msg.slot → e'.msg.head = B.root)
    (holder : ∀ l ∈ e.readPoint.locks, e.msg.slot ≤ l.slot + (S.params (pubOf E) hn).k →
      l.slot < e.msg.slot → ∀ L ∈ ell.frame.tree, L.root = l.block →
      Anc ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) L B) :
    Anc ((projectedTrace S P rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
      (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ell.frame
        ((projectedTrace S P rho hn).time i)) B := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S P rho hn
  let H := fun t => {x | rho.key x ∉ rho.faultyAt t}
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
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
      · exact projectedTrace_current_read_lock_below_of_earlier_heads S P rho hn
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
      (projectedTrace S P rho hn) z q a B)
    (hta : (projectedTrace S P rho hn).time a = (S.params (pubOf E) hn).ts u)
    (hBs : B.slot = u)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ))
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn u)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S P rho hn).projAC.CallAt y i ell)
    (hti : (projectedTrace S P rho hn).time i ≤
      (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ)
    {C : Blk (S.params (pubOf E) hn)} (hC : C ∈ ell.frame.tree) (hCs : C.slot = u) :
    C = B := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S P rho hn
  let H := fun t => {x | rho.key x ∉ rho.faultyAt t}
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
  have hat : (tr).time a = (sp).ts B.slot := by simpa only [hBs] using hta
  have hhon := ownProposalAt_honestProposal S P rho hn ho hat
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
      exact genesis_held (nativeTrace_store_reachable S P rho hn y i)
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

private theorem early_vote_head_eq
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {u : Nat} (hu : 0 < u) {B : Blk (S.params (pubOf E) hn)}
    {z : Fin (Fintype.card V)} {q a : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S P rho hn) z q a B)
    (hta : (projectedTrace S P rho hn).time a = (S.params (pubOf E) hn).ts u)
    (hBs : B.slot = u)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ))
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn u)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hvot : AC.VoteAt (projectedTrace S P rho hn).projAC y i e)
    (hes : e.msg.slot = u)
    (hearly : (projectedTrace S P rho hn).time i <
      (S.params (pubOf E) hn).ts u + (S.params (pubOf E) hn).Δ) :
    e.msg.head = B.root := by
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  obtain ⟨ell, hc⟩ := hvot
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  obtain ⟨C, hC, hCs, hhead⟩ := AC.cast_proposalU hr.localRun.toU hy hc' (hes ▸ hearly)
  have heq := proposal_unique_before_hold S P rho hn hv hcol hu ho hta hBs hz hdes
    hy hc.1 hearly.le hC (hCs.trans hes)
  exact heq ▸ hhead

private theorem frame_relay
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) {g : Time}
    (hsync : SyncACAt (goldilocksNode (S.params (pubOf E) hn))
      (fun t => {x | rho.key x ∉ rho.faultyAt t})
      ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) g rho.horizon
      (projectedTrace S P rho hn).projAC)
    (hcatch : ∀ w kw B, rho.key w ∉ rho.faultyAt ((projectedTrace S P rho hn).time kw) →
      (projectedTrace S P rho hn).projAC.AcceptAt w kw B →
      (projectedTrace S P rho hn).time kw < AC.gbar g → ∀ y i ell,
      rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i) →
      (projectedTrace S P rho hn).projAC.CallAt y i ell →
      AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S P rho hn).time i →
      Anc ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) ell.frame.F B →
      ∃ k ≤ i, (projectedTrace S P rho hn).projAC.AcceptAt y k B ∧
        (projectedTrace S P rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ)
    {x y : Fin (Fintype.card V)} {a i : Nat}
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time a))
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    {ella ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (ha : (projectedTrace S P rho hn).projAC.CallAt x a ella)
    (hc : (projectedTrace S P rho hn).projAC.CallAt y i ell)
    {B : Blk (S.params (pubOf E) hn)} (hB : B ∈ ella.frame.tree)
    (hg : AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S P rho hn).time i)
    (hai : (projectedTrace S P rho hn).time a + (S.params (pubOf E) hn).Δ ≤
      (projectedTrace S P rho hn).time i)
    (hah : (projectedTrace S P rho hn).time a ≤ rho.horizon)
    (hrs : ∀ k ≤ i, (projectedTrace S P rho hn).projAC.RestartAt y k →
      (projectedTrace S P rho hn).time k ≤ AC.gbar g)
    (hFB : Anc ((projectedTrace S P rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t})) ell.frame.F B) : B ∈ ell.frame.tree := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S P rho hn
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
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
  · have hheld : B ∈ ((nativeTrace S P rho hn).state x a).fg.tree := by
      have h := hB
      rw [nativeACTrace_frame_eq S P rho hn
        (by rwa [← projectedTrace_projAC])] at h
      exact h.1
    obtain ⟨k, hka, hk⟩ := nativeTrace_held_origin S P rho hn x a hheld hBg
    have hk' : (tr).CallAt x k (.fg (.block B true)) :=
      (projectedTrace_callAt S P rho hn _ _ _).mpr hk
    obtain ⟨hacc, htime⟩ := projected_accept_ac_next S P rho hn hk'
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
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S P rho hn).projAC.CallAt y i ell)
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    {B : Blk (S.params (pubOf E) hn)} (hB : B ∈ ell.frame.viableHeads)
    (hBs : B.slot = e.msg.slot) :
    B ∈ ell.frame.viableTree
      (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame e.msg.slot) := by
  let sp := S.params (pubOf E) hn
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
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
      ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) g rho.horizon
      (projectedTrace S P rho hn).projAC)
    (hcatch : ∀ w kw B, rho.key w ∉ rho.faultyAt ((projectedTrace S P rho hn).time kw) →
      (projectedTrace S P rho hn).projAC.AcceptAt w kw B →
      (projectedTrace S P rho hn).time kw < AC.gbar g → ∀ y i ell,
      rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i) →
      (projectedTrace S P rho hn).projAC.CallAt y i ell →
      AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S P rho hn).time i →
      Anc ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) ell.frame.F B →
      ∃ k ≤ i, (projectedTrace S P rho hn).projAC.AcceptAt y k B ∧
        (projectedTrace S P rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ)
    (hnr : ∀ y k, rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time k) →
      (projectedTrace S P rho hn).projAC.RestartAt y k →
      (projectedTrace S P rho hn).time k ≤ AC.gbar g)
    {s : Nat} (hm : AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s)
    {z y : Fin (Fintype.card V)} {ip i : Nat}
    {ellp ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {pay : AC.Payload (Fintype.card V)}
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hp : AC.ProposalAt (projectedTrace S P rho hn).projAC z ip ellp pay)
    (htp : (projectedTrace S P rho hn).time ip = (S.params (pubOf E) hn).ts (s + 1 : Nat))
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn (s + 1))
    (hc : AC.CastAt (projectedTrace S P rho hn).projAC y i ell e) (hes : e.msg.slot = s + 1)
    (hdeadline : (projectedTrace S P rho hn).time i =
      (S.params (pubOf E) hn).ts (s + 1 : Nat) + (S.params (pubOf E) hn).Δ)
    {B : Blk (S.params (pubOf E) hn)} (hB : B ∈ ell.frame.tree) (hBs : B.slot = s + 1)
    (hpay : B.acPayload = pay) (hih : (projectedTrace S P rho hn).time i ≤ rho.horizon)
    (hS : AC.HealthyBaseUpTo (voteK S P rho)
      ((projectedTrace S P rho hn).projAC.upTo ((projectedTrace S P rho hn).time i))
      {x | rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time i)}
      (((projectedTrace S P rho hn).upTo ((projectedTrace S P rho hn).time i)).HonestBlocks
        {x | rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time i)})
      (NodeAsChainShape.CanonicalTrace.runProposer rho hn) g ((projectedTrace S P rho hn).time i)) :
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
  let tr := projectedTrace S P rho hn
  let H := fun t => {x | rho.key x ∉ rho.faultyAt t}
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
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
    exact frame_relay S P rho hn hv hcol hsync hcatch
      (hac.localRun.antitone (hac.localRun.time_mono hqi) hy) hzip
      ((Trace.upTo_callAt _).mp hq).2 hp.1 hCq
      (by rw [htp, hts]; linarith) (by rw [htp, hts]; linarith)
      ((hac.localRun.time_mono hqi).trans hih)
      (fun k hkp hk => hnr z k (hac.localRun.antitone
        (hac.localRun.time_mono hkp) hzip) hk) (hFC.mono hU)
  · intro v hvote C hC hCr hFC
    exact frame_relay S P rho hn hv hcol hsync hcatch hzip hy hp.1 hc.1 hC
      (by rw [hdeadline, hts]; linarith) (by rw [htp, hdeadline]) (hpi.trans hih)
      (fun k hki hk => hnr y k (hac.localRun.antitone
        (hac.localRun.time_mono hki) hy) hk) (hFC.mono hU)

set_option backward.isDefEq.respectTransparency false in
private theorem viable_head_transfer
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S P rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {lo hi : Time} {M : Nat} {isTop : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S P rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}) lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi (projectedTrace S P rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (hhorizon : ∀ horizon ∈ (projectedTrace S P rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time j) →
      lo ≤ (projectedTrace S P rho hn).time j → (projectedTrace S P rho hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k →
        facts.LiveBudget cfg ((projectedTrace S P rho hn).time j))
    {x w : Fin (Fintype.card V)} {j q : Nat}
    {ellx ellw : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    {W : Blk (S.params (pubOf E) hn)}
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time j))
    (hw : rho.key w ∉ rho.faultyAt ((projectedTrace S P rho hn).time q))
    (hjl : lo ≤ (projectedTrace S P rho hn).time j)
    (hjh : (projectedTrace S P rho hn).time j ≤ hi)
    (hql : lo ≤ (projectedTrace S P rho hn).time q)
    (hqh : (projectedTrace S P rho hn).time q ≤ hi)
    (hcx : (projectedTrace S P rho hn).projAC.CallAt x j ellx)
    (hcw : (projectedTrace S P rho hn).projAC.CallAt w q ellw)
    (hWv : W ∈ ellw.frame.viableHeads) (hWx : W ∈ ellx.frame.tree) :
    W ∈ ellx.frame.viableHeads := by
  let tr := projectedTrace S P rho hn
  have hr := projectedTrace_goldilocksRun S P rho hn hv hcol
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
    have inv := store_chain_invariant (nativeTrace_store_reachable S P rho hn v i)
      (((tr.state v i).fg.σ src.root).Th)
    dsimp only [tr] at inv ⊢
    rw [projectedTrace_state, project_eq] at inv
    rw [projectedTrace_state, project_eq]
    exact ⟨inv.one_le_h, inv.hj_lt_h,
      fun p hp => (inv.mem_pending p hp).2.trans_lt inv.hj_lt_h⟩
  have hheld := Healing.windowWitness_of_frameWindowWith
    (sp := S.params (pubOf E) hn) (ι := ι) (K := K) facts crossing hr input
    (projectedTrace_honest_blocks_coherent S P rho hn hv hcol) hframe hhorizon hbudget
    (by intro y i hy hlo hhi
        obtain ⟨hF, _, hFJ, _, _, _, hcarrier⟩ := geometry.cache y i (tr.time i)
          (hr.time_nonneg i) hhi (fun k hk => hr.time_mono hk.le) hy
        exact ⟨hF, hFJ, geometry.hj_lt_hmax y i (tr.time i) (hr.time_nonneg i)
          hhi (fun k hk => hr.time_mono hk.le) hy, hcarrier⟩)
    (by intro y i hy
        exact ((heldStoreGeometry S P rho hn (tr.time i) hv hcol).genesis
          y i (tr.time i) (hr.time_nonneg i) le_rfl
          (fun k hk => hr.time_mono hk.le) hy).2.2.2.2)
    (by intro y i hy B C hBC
        exact ((heldStoreGeometry S P rho hn (tr.time i) hv hcol).height
          y i (tr.time i) (hr.time_nonneg i) le_rfl
          (fun k hk => hr.time_mono hk.le) hy B C hBC).1)
    (by intro y i hy hWy
        exact (heldStoreGeometry S P rho hn (max (tr.time q) (tr.time i)) hv hcol).shared_state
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
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S P rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {y : Fin (Fintype.card V)} {i u : Nat}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    (hhorizon : ∀ horizon ∈ (projectedTrace S P rho hn).observationHorizon,
      (projectedTrace S P rho hn).time i ≤ horizon)
    (hbudget : ∀ cfg Q root k, facts.Counted y i cfg Q root k →
      facts.LiveBudget cfg ((projectedTrace S P rho hn).time i))
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S P rho hn).projAC.CallAt y i ell)
    (hcall : ell.call = .proposal)
    (hti : (projectedTrace S P rho hn).time i = (S.params (pubOf E) hn).toParams.slotTime u)
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hp : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S P rho hn).projAC.state y i) ell.frame
      ((projectedTrace S P rho hn).time i)).2 = some (d, pay)) :
    d.head ∈ ell.frame.viableHeads := by
  let tr := projectedTrace S P rho hn
  have hr := projectedTrace_goldilocksRun S P rho hn hv hcol
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
  have geo := heldStoreGeometry S P rho hn (tr.time i) hv hcol
  have input : ∀ v j src a, rho.key v ∉ rho.faultyAt (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h := by
    intro v j src a _ _
    have inv := store_chain_invariant (nativeTrace_store_reachable S P rho hn v j)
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
    (projectedTrace_honest_blocks_coherent S P rho hn hv hcol) hy hhorizon hbudget
    hF hcarrier (geo.hj_lt_hmax y i (tr.time i) (hr.time_nonneg i) le_rfl
      (fun k hk => hr.time_mono hk.le) hy) hmax
  exact Healing.Growing.proposal_parent_viable_full_frame_atWith hac hy hc
    (hr.cutLaw y i _ (Compose.projAC_callAt.mp hc) hy).1 hcall hti hp hfull

set_option backward.isDefEq.respectTransparency false in
private theorem frozen_competitor_reflect
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {ι : Type} {K : QuorumFamily ι (Fintype.card V)}
    (facts : Generic.SelectedQuorumFacts K (projectedTrace S P rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (crossing : Generic.SelectedCrossingFacts facts)
    {lo hi : Time} {M : Nat} {isTop : Prop} {J : Blk (S.params (pubOf E) hn)}
    (hframe : Generic.FrameWindow (projectedTrace S P rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}) lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi (projectedTrace S P rho hn)
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
    (hhorizon : ∀ horizon ∈ (projectedTrace S P rho hn).observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time j) →
      lo ≤ (projectedTrace S P rho hn).time j → (projectedTrace S P rho hn).time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k →
        facts.LiveBudget cfg ((projectedTrace S P rho hn).time j))
    {s : Nat} {z y : Fin (Fintype.card V)} {q a ip i : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (projectedTrace S P rho hn) z q a B)
    (hta : (projectedTrace S P rho hn).time a = (S.params (pubOf E) hn).ts (s + 1 : Nat))
    (hBs : B.slot = s + 1)
    (hz : rho.key z ∉ rho.faultyAt
      ((S.params (pubOf E) hn).ts (s + 1 : Nat) + (S.params (pubOf E) hn).Δ))
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer rho hn (s + 1))
    {ellp ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcp : (projectedTrace S P rho hn).projAC.CallAt z ip ellp)
    (hcall : ellp.call = .proposal)
    (htp : (projectedTrace S P rho hn).time ip = (S.params (pubOf E) hn).ts (s + 1 : Nat))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hp : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S P rho hn).projAC.state z ip) ellp.frame
      ((projectedTrace S P rho hn).time ip)).2 = some (d, pay))
    (hparent : B.parent = some d.head.root)
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S P rho hn).projAC y i ell e)
    (hhigh : (projectedTrace S P rho hn).time i ≤
      (S.params (pubOf E) hn).ts (s + 1 : Nat) + (S.params (pubOf E) hn).Δ)
    (hpl : lo ≤ (projectedTrace S P rho hn).time ip)
    (hph : (projectedTrace S P rho hn).time ip ≤ hi)
    (hil : lo ≤ (projectedTrace S P rho hn).time i)
    (hih : (projectedTrace S P rho hn).time i ≤ hi)
    (hrelay : ∀ W ∈ ell.frame.tree,
      ((projectedTrace S P rho hn).projAC.post i).blockStamp W.root <
        (AC.freeze (S.params (pubOf E) hn) (s + 1) : WithBot (WithTop Time)) →
      Anc ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) ellp.frame.F W → W ∈ ellp.frame.tree)
    {X C : Blk (S.params (pubOf E) hn)}
    (hX : X ∈ ellp.frame.tree) (hFX : ellp.frame.Anc ellp.frame.F X)
    (hCX : C.parent = some X.root) (hne : C ≠ B)
    (hC : C ∈ ell.frame.viableTree
      (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1))) :
    C ∈ ellp.frame.viableTree ellp.frame.tree := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S P rho hn
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
  have hz' := hac.localRun.antitone (show tr.time ip ≤ sp.ts (s + 1 : Nat) + sp.Δ by
    rw [htp]; linarith [sp.toParams.hΔ]) hz
  have hri := hac.upTo (hac.localRun.time_nonneg i)
  have hci := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc.1⟩
  have hPhi := AC.frameIn_of_callAt hri.localRun hy hci
  have hPhip := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg ip)).localRun
    hz' ((Trace.upTo_callAt _).mpr ⟨le_rfl, hcp⟩)
  have hvQ := proposal_parent_viable S P rho hn hv hcol facts crossing hz'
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
      exact ⟨W, hWp, viable_head_transfer S P rho hn hv hcol facts crossing hframe
        geometry hhorizon hbudget hz' hy hpl hph hil hih hcp hc.1 hvW hWp,
        hCW.mono hPhi.2⟩
    · obtain rfl := proposal_unique_before_hold S P rho hn hv hcol (by omega) ho hta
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
      ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) g rho.horizon
      (projectedTrace S P rho hn).projAC)
    (hcatch : ∀ w kw B, rho.key w ∉ rho.faultyAt ((projectedTrace S P rho hn).time kw) →
      (projectedTrace S P rho hn).projAC.AcceptAt w kw B →
      (projectedTrace S P rho hn).time kw < AC.gbar g → ∀ y i ell,
      rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i) →
      (projectedTrace S P rho hn).projAC.CallAt y i ell →
      AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (projectedTrace S P rho hn).time i →
      Anc ((projectedTrace S P rho hn).HonestBlocksAt
        (fun t => {x | rho.key x ∉ rho.faultyAt t})) ell.frame.F B →
      ∃ k ≤ i, (projectedTrace S P rho hn).projAC.AcceptAt y k B ∧
        (projectedTrace S P rho hn).time k < AC.gbar g + 2 * (S.params (pubOf E) hn).Δ)
    {s : Nat} {y z : Fin (Fintype.card V)} {i ip : Nat}
    {ell ellp : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S P rho hn).time ip))
    (hc : (projectedTrace S P rho hn).projAC.CallAt y i ell)
    (hcp : (projectedTrace S P rho hn).projAC.CallAt z ip ellp)
    (htp : (projectedTrace S P rho hn).time ip = (S.params (pubOf E) hn).ts (s + 1 : Nat))
    (hm : AC.gbar g + 2 * (S.params (pubOf E) hn).Δ ≤ (S.params (pubOf E) hn).ts s)
    (hih : (projectedTrace S P rho hn).time i ≤ rho.horizon)
    (hnr : ∀ k ≤ ip, (projectedTrace S P rho hn).projAC.RestartAt z k →
      (projectedTrace S P rho hn).time k ≤ AC.gbar g)
    {W : Blk (S.params (pubOf E) hn)} (hW : W ∈ ell.frame.tree)
    (hstamp : ((projectedTrace S P rho hn).projAC.post i).blockStamp W.root <
      (AC.freeze (S.params (pubOf E) hn) (s + 1) : WithBot (WithTop Time)))
    (hFW : Anc ((projectedTrace S P rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t})) ellp.frame.F W) :
    W ∈ ellp.frame.tree := by
  let sp := S.params (pubOf E) hn
  let tr := projectedTrace S P rho hn
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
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
  exact frame_relay S P rho hn hv hcol hsync hcatch
    (hac.localRun.antitone (hac.localRun.time_mono hqi) hy) hz
    ((Trace.upTo_callAt _).mp hq).2 hcp hWq
    (by rw [htp, hts]; linarith [sp.toParams.hΔ])
    (by rw [htp, hts]; linarith [sp.toParams.hΔ])
    ((hac.localRun.time_mono hqi).trans hih) hnr hFW

private theorem proposal_suffix_best
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {s : Nat} {z y : Fin (Fintype.card V)} {ip i : Nat}
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S P rho hn).time ip))
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    {ellp ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcp : (projectedTrace S P rho hn).projAC.CallAt z ip ellp)
    (htp : (projectedTrace S P rho hn).time ip = (S.params (pubOf E) hn).ts (s + 1 : Nat))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hp : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S P rho hn).projAC.state z ip) ellp.frame
      ((projectedTrace S P rho hn).time ip)).2 = some (d, pay))
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S P rho hn).projAC y i ell e)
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
    (hanchorX : Anc ((projectedTrace S P rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
      (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ell.frame
        ((projectedTrace S P rho hn).time i)) X)
    (hC : AC.IsBest (S.params (pubOf E) hn)
      (AC.headScore (S.params (pubOf E) hn) ellp.frame (AC.View.ofLists pay) s)
      {C | C ∈ ellp.frame.viableTree ellp.frame.tree ∧ C.parent = some X.root ∧
        AC.headEligible (S.params (pubOf E) hn) ellp.frame
          ((projectedTrace S P rho hn).time ip) (AC.View.ofLists pay) s C} C) :
    AC.IsBest (S.params (pubOf E) hn)
      (AC.headScore (S.params (pubOf E) hn) ell.frame
        (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s)
      {C | C ∈ ell.frame.viableTree
        (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) ∧
        C.parent = some X.root ∧ AC.headEligible (S.params (pubOf E) hn) ell.frame
          ((projectedTrace S P rho hn).time i)
          (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s C} C := by
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
  have hPhi := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg i)).localRun hy
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc.1⟩)
  have hPhip := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg ip)).localRun hz
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hcp⟩)
  exact Healing.suffix_best_of_proposal_walk hac.localRun.coherent hPhip.1 hPhip.2
    hPhi.1 hPhi.2 (AC.proposal_slot (tr := (projectedTrace S P rho hn).projAC) htp)
    (Healing.Growing.proposal_walk_end_atWith hac hz hcp hp) hBs hparent hBv hviews
    hreflect hviable hstartX hXQ hne hanchorX hC

private theorem proposal_parent_stop
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {s : Nat} {z y : Fin (Fintype.card V)} {ip i : Nat}
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S P rho hn).time ip))
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    {ellp ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcp : (projectedTrace S P rho hn).projAC.CallAt z ip ellp)
    (htp : (projectedTrace S P rho hn).time ip = (S.params (pubOf E) hn).ts (s + 1 : Nat))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hp : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S P rho hn).projAC.state z ip) ellp.frame
      ((projectedTrace S P rho hn).time ip)).2 = some (d, pay))
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S P rho hn).projAC y i ell e)
    (hes : e.msg.slot = s + 1)
    {B : Blk (S.params (pubOf E) hn)} (hBs : B.slot = s + 1)
    (hparent : B.parent = some d.head.root)
    (hpH : B.proposer ∈ {x | rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time i)})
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
        ((projectedTrace S P rho hn).time i)
        (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s C} ∧
      ∀ C ∈ {C | C ∈ ell.frame.viableTree
          (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) ∧
        C.parent = some d.head.root ∧ AC.headEligible (S.params (pubOf E) hn) ell.frame
          ((projectedTrace S P rho hn).time i)
          (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s C}, C = B) ∧
    ¬ ∃ C, AC.IsBest (S.params (pubOf E) hn)
      (AC.headScore (S.params (pubOf E) hn) ell.frame
        (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s)
      {C | C ∈ ell.frame.viableTree
        (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) ∧
        C.parent = some B.root ∧ AC.headEligible (S.params (pubOf E) hn) ell.frame
          ((projectedTrace S P rho hn).time i)
          (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s C} C := by
  let sp := S.params (pubOf E) hn
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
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
  change sp.slot ((projectedTrace S P rho hn).time i) = s + 1 at hsi
  exact Healing.old_child_ineligible_of_views hPhip.1 hp
    (AC.proposal_slot (tr := (projectedTrace S P rho hn).projAC) htp)
    hviews.1 hviews.2.1 hviews.2.2 hsi hvQy (hreflect C hC hCQ (by omega)) hC.1.1 hCQ hCs

private theorem proposal_path_head_eq
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {s : Nat} {z y : Fin (Fintype.card V)} {ip i : Nat}
    (hz : rho.key z ∉ rho.faultyAt ((projectedTrace S P rho hn).time ip))
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time i))
    {ellp ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcp : (projectedTrace S P rho hn).projAC.CallAt z ip ellp)
    (htp : (projectedTrace S P rho hn).time ip = (S.params (pubOf E) hn).ts (s + 1 : Nat))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hp : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S P rho hn).projAC.state z ip) ellp.frame
      ((projectedTrace S P rho hn).time ip)).2 = some (d, pay))
    {e : AC.Em (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : AC.CastAt (projectedTrace S P rho hn).projAC y i ell e)
    (hes : e.msg.slot = s + 1)
    {B : Blk (S.params (pubOf E) hn)} (hBs : B.slot = s + 1)
    (hparent : B.parent = some d.head.root)
    (hpH : B.proposer ∈ {x | rho.key x ∉ rho.faultyAt ((projectedTrace S P rho hn).time i)})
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
    (haB : Anc ((projectedTrace S P rho hn).HonestBlocksAt
      (fun t => {x | rho.key x ∉ rho.faultyAt t}))
      (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ell.frame
        ((projectedTrace S P rho hn).time i)) B)
    (hprefix : ell.frame.Anc (AC.getAnchor (S.params (pubOf E) hn) e.readPoint ell.frame
        ((projectedTrace S P rho hn).time i)) d.start →
      ell.frame.Anc d.start (AC.getHead (S.params (pubOf E) hn) e.readPoint ell.frame
        ((projectedTrace S P rho hn).time i)
        (ell.frame.viableTree
          (AC.voterBlockTree (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)))
        (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)) s)) :
    e.msg.head = B.root := by
  let sp := S.params (pubOf E) hn
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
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
  obtain ⟨hstep, hstop⟩ := proposal_parent_stop S P rho hn hv hcol hz hy hcp htp hp
    hc hes hBs hparent hpH hBv hvQy hviews (fun C hC hCQ hCs =>
      hreflect d.head C hQtree (hwalk.2.1.trans hSQ) hCQ (by
        intro heq; subst C; omega) hC)
  have hhead := AC.castAt_head_of_viableU hri.localRun.toU hy hc'
    (hes ▸ ⟨B, hBv⟩)
  simp only [Trace.upTo_time, hes,
    show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega] at hhead
  change e.msg.head = (AC.getHead sp e.readPoint ell.frame
    ((projectedTrace S P rho hn).time i)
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
      (AC.proposal_slot (tr := (projectedTrace S P rho hn).projAC) htp) hwalk
      (fun X C hSX hXQ hne haX hC => proposal_suffix_best S P rho hn hv hcol hz hy
        hcp htp hp hc hBs hparent hBv hviews hreflect hviable hSX hXQ hne haX hC)
      hstep hstop hSX hXQ haX hXE
    exact hhead.trans (congrArg Block.root heq)

/-- Proposal-start provenance is retained in the actual consuming prefix.
The proposer is honest through that prefix, not merely at proposal time. -/
theorem projectedTrace_proposal_start_live_origin
    (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {s₀ s ip : Nat} {b : Time}
    (hb : 0 ≤ b)
    (hPK : AC.CommitteeP (voteK S P rho) ((projectedTrace S P rho hn).projAC.upTo b)
      {x | rho.key x ∉ rho.faultyAt b})
    (hs : 0 < s)
    (hf : 2 * ((voteK S P rho).committee s ∩ {x | rho.key x ∉ rho.faultyAt b}ᶜ).ncard <
      (S.params (pubOf E) hn).committeeSize)
    (hmargin : s₀ + (S.params (pubOf E) hn).k ≤ s)
    (hz : rho.key (NodeAsChainShape.CanonicalTrace.runProposer rho hn s) ∉ rho.faultyAt b)
    {ell : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S P rho hn).projAC.CallAt
      (NodeAsChainShape.CanonicalTrace.runProposer rho hn s) ip ell)
    (hcall : ell.call = .proposal)
    (hti : (projectedTrace S P rho hn).time ip = (S.params (pubOf E) hn).ts s)
    (hip : (projectedTrace S P rho hn).time ip ≤ b)
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)}
    (hd : (AC.acProposal (S.params (pubOf E) hn)
      ((projectedTrace S P rho hn).projAC.state
        (NodeAsChainShape.CanonicalTrace.runProposer rho hn s) ip)
      ell.frame ((projectedTrace S P rho hn).time ip)).2 = some (d, pay)) :
    d.start = ell.frame.F ∨
      ∃ l ∈ AC.liveLocks (S.params (pubOf E) hn)
        ((projectedTrace S P rho hn).projAC.state
          (NodeAsChainShape.CanonicalTrace.runProposer rho hn s) ip).locks
        ell.frame ((projectedTrace S P rho hn).time ip),
        s₀ ≤ l.slot ∧ l.slot < s ∧ ∃ B ∈ ell.frame.tree,
          B.root = l.block ∧ ell.frame.Anc d.start B := by
  have hac := projectedTrace_acRun S P rho hn hv rfl hcol
  have hr := hac.upTo hb
  have hstate := Trace.upTo_state (projectedTrace S P rho hn).projAC
    (NodeAsChainShape.CanonicalTrace.runProposer rho hn s)
    (fun k (hk : k < ip) => (hac.localRun.time_mono hk.le).trans hip)
  have hd' := hd
  rw [← hstate] at hd'
  rw [← hstate]
  apply Healing.actual_proposal_start_live_origin_of_cut hr hPK hf hmargin hz
    ((Trace.upTo_callAt _).mpr ⟨hip, hc⟩) hti hd'
  intro y k ellv e hy hvote hslot
  obtain ⟨hkb, hvote⟩ := AC.upTo_castAt.mp hvote
  exact projectedTrace_proposal_cut_lt S P rho hn hv hcol hc hcall hti hs
    (hac.localRun.antitone hkb hy) (hac.localRun.antitone hkb hz) hvote hslot

end Consensus.Goldilocks.Dynasty.Simulation

end
