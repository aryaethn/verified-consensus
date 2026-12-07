module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeLockHistory
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Ready
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.ExpiryFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeHealthyPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewAgree
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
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
        AC.equivocators (AC.mergedVoteView (S.params (pubOf E) hn) e.readPoint ell.frame (s + 1)).votes ∧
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

end Consensus.Goldilocks.Dynasty.Simulation

end
