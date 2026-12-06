module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Prefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Healed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadCommittee

public section

/-! # AC cut facts in the original historical block universe -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}
  {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

theorem frameIn_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ℓ) :
    FrameOK ℓ.frame ∧ ℓ.frame.tree ⊆ tr.HonestBlocksAt H :=
  AC.frameIn_of_callAt (acRun.upTo (run.time_nonneg i)).localRun hy
    ((Trace.upTo_callAt_of_le _ le_rfl).mpr hc)

theorem castAt_spec_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) :
    e.msg.val = y ∧ e.msg.slot = sp.slot (tr.time i) ∧ AC.joined sp e.readPoint (tr.time i) ∧
      e.msg.head = (AC.getHead sp e.readPoint ℓ.frame (tr.time i)
        (ℓ.frame.viableTree (AC.voteDomain sp e.readPoint ℓ.frame e.msg.slot))
        (AC.mergedVoteView sp e.readPoint ℓ.frame e.msg.slot) ((e.msg.slot : Int) - 1)).root :=
  AC.castAt_specU (acRun.upTo (run.time_nonneg i)).localRun.toU hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)

theorem frame_upTo_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ℓ) :
    ℓ.frame.tree ⊆ (tr.upTo (tr.time i)).HonestBlocks (H (tr.time i)) :=
  fun _ hB => mem_upTo_of_frame run hy le_rfl hc hB

theorem mayVote_of_castAt_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) : (tr.state y i).ac.mayVote e.msg.slot = true := by
  have h := AC.mayVote_of_castAt (acRun.upTo (run.time_nonneg i)).localRun hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)
  rwa [Trace.upTo_state tr.projAC y (fun _ hk => run.time_mono hk.le),
    projAC_state_at run hy] at h

theorem frame_slot_le_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ℓ) :
    ∀ B ∈ ℓ.frame.tree, B.slot ≤ sp.slot (tr.time i) :=
  AC.frame_slot_leU sp (acRun.upTo (run.time_nonneg i)).localRun.toU hy
    ((Trace.upTo_callAt_of_le _ le_rfl).mpr hc)

theorem state_pool_slot_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i)) (σ : Nat) :
    ∀ v ∈ (tr.projAC.state y i).pool σ, v.slot = σ := by
  have h := AC.state_pool_slotU sp (acRun.upTo (run.time_nonneg i)).localRun.toU
    run.vstart hy i σ
  rwa [Trace.upTo_state tr.projAC y (fun _ hk => run.time_mono hk.le)] at h

theorem pool_vote_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i)) {σ : Nat} {v : Vote sp.n}
    (hv : v ∈ (tr.projAC.state y i).pool σ) (hvH : v.val ∈ H (tr.time i)) :
    ∃ j < i, ∃ e, HVoteAt tr H v.val j e ∧ e.msg = v := by
  obtain ⟨j, hj, e, hve, hev⟩ := (acRun.upTo (run.time_nonneg i)).honest.pool_vote y hy
    i σ v (by
      rw [Trace.upTo_state tr.projAC y (fun _ hk => run.time_mono hk.le)]
      exact hv) hvH
  obtain ⟨hjd, hve⟩ := AC.upTo_voteAt.mp hve
  exact ⟨j, hj, e, hVoteAt_iff.2 ⟨run.antitone hjd hvH, hve⟩, hev⟩

theorem one_vote_per_slot_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {x : Fin sp.n} {j j' : Nat} {e e' : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x j e) (hv' : HVoteAt tr H x j' e')
    (hs : e.msg.slot = e'.msg.slot) : j = j' ∧ e = e' := by
  wlog hjj : j ≤ j' generalizing j j' e e'
  · obtain ⟨h1, h2⟩ := this hv' hv hs.symm (by omega)
    exact ⟨h1.symm, h2.symm⟩
  exact AC.one_vote_per_slotU sp _ _ _ _ (acRun.upTo (run.time_nonneg j')).localRun.toU
    x (hVoteAt_iff.1 hv').1 j j' e e'
    (AC.upTo_voteAt.mpr ⟨run.time_mono hjj, (hVoteAt_iff.1 hv).2⟩)
    (AC.upTo_voteAt.mpr ⟨le_rfl, (hVoteAt_iff.1 hv').2⟩) hs

theorem cast_head_fcRoot_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) :
    (∃ Hd ∈ ℓ.frame.tree, Hd.root = e.msg.head ∧ ℓ.frame.Anc ℓ.frame.F Hd) ∧
      tr.time i ≤ sp.ts e.msg.slot + sp.Δ :=
  cast_head_fcRoot (acRun.upTo (run.time_nonneg i)).localRun run.vstart hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)

theorem frame_anc_accepted_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ℓ)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ ℓ.frame.tree)
    {X : AC.Blk sp.n (List (FG.Att sp.n))}
    (hXB : Anc (tr.HonestBlocksAt H) X B) :
    X.root = sp.genesisRoot ∨ ∃ k ≤ i, tr.projAC.AcceptAt y k X := by
  rcases frame_anc_acceptedU (acRun.upTo (run.time_nonneg i)).localRun.toU hy i ℓ
      ((Trace.upTo_callAt_of_le _ le_rfl).mpr hc) B hB X hXB with h | ⟨k, hk, hA⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, hk, (ACTrace.upTo_acceptAt.mp hA).2⟩

theorem mem_tree_of_acceptAt_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {k i : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    {ℓ : ACLabel (goldilocksNode sp)} (hy : y ∈ H (tr.time i))
    (hk : tr.projAC.AcceptAt y k B) (hki : k ≤ i) (hc : tr.projAC.CallAt y i ℓ)
    (hFB : Anc (tr.HonestBlocksAt H) ℓ.frame.F B) : B ∈ ℓ.frame.tree :=
  AC.mem_tree_of_acceptAtU sp (acRun.upTo (run.time_nonneg i)).localRun.toU hy
    ((ACTrace.upTo_acceptAt (tr := _)).mpr ⟨run.time_mono hki, hk⟩) hki
    ((Trace.upTo_callAt_of_le _ le_rfl).mpr hc) hFB

theorem pool_stamp_lt_top_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i)) {σ : Nat} {v : Vote sp.n}
    (hv : v ∈ (tr.projAC.state y i).pool σ) :
    (tr.projAC.state y i).voteStamp v < ⊤ := by
  have hs : (tr.projAC.upTo (tr.time i)).state y i = tr.projAC.state y i :=
    Trace.upTo_state tr.projAC y (fun _ hk => run.time_mono hk.le)
  have hvs := state_pool_slot_at run acRun hy σ v hv
  obtain ⟨k, -, -, hst, -⟩ := AC.pool_origin_sentU
    (acRun.upTo (run.time_nonneg i)).localRun.toU run.vstart hy i v
    (by rw [hs, hvs]; exact hv)
  rw [hs] at hst
  rw [hst]
  exact WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _)

theorem blockStamp_lt_of_acceptedBefore_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ℓ)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hB : B ∈ ℓ.frame.tree) {T : Time}
    (hacc : AC.AcceptedBefore tr.projAC y B T)
    (hrs : ∀ k ≤ i, tr.projAC.RestartAt y k → tr.time k < T) (hT : T ≤ tr.time i) :
    (tr.projAC.state y i).blockStamp B.root < AC.ETime.of T := by
  have h := AC.blockStamp_lt_of_acceptedBeforeU sp
    (acRun.upTo (run.time_nonneg i)).localRun.toU run.vstart hy
    ((Trace.upTo_callAt_of_le _ le_rfl).mpr hc) hB
    (hacc.imp_right fun ⟨k, hk, hkT⟩ =>
      ⟨k, (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hkT.le.trans hT, hk⟩, hkT⟩)
    (fun k hk hrk => hrs k hk ((ACTrace.upTo_restartAt (tr := _)).mp hrk).2) (Or.inl hT)
  rwa [Trace.upTo_state tr.projAC y (fun _ hk => run.time_mono hk.le)] at h

theorem committeeTAt {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini) :
    AC.CommitteeTAt K tr.projAC H := by
  intro y i ℓ e hy hc m v hv
  have hacr := acRun.upTo (run.time_nonneg i)
  have hb : ∀ k < i + 1, tr.time k ≤ tr.time i := fun k hk =>
    run.time_mono (Nat.lt_succ_iff.mp hk)
  have hcU := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hpool : ∀ k, ∀ w ∈ e.readPoint.pool k, w.slot = k := fun k w hw =>
    AC.state_pool_slotU _ hacr.localRun.toU hacr.vstart hy (i + 1) k w
      (AC.readPoint_poolU hacr.localRun.toU hy hcU hw).1
  have hmem : ∀ w ∈ e.readPoint.pool v.slot, w.val = v.val → v.val ∈ K.committee v.slot := by
    intro w hw hwv
    have hp := (AC.readPoint_poolU hacr.localRun.toU hy hcU hw).1
    rw [Trace.upTo_state tr.projAC y hb] at hp
    exact hwv ▸ hKB.hP.1 (tr.time i) y hy (i + 1) hb _ w hp
  rcases AC.merged_declared_backing_at_vote_slot hpool hv with h | ⟨w, hw, -, -, -, hwv, -⟩
  · exact hmem v h rfl
  · exact hmem w hw hwv

theorem writer_votes_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {x : Fin sp.n} {i₀ s : Nat} (hx : x ∈ H (tr.time i₀))
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hw : AC.ResultAt tr.projAC x i₀ s C CV ∨ AC.OptimisticLockAt tr.projAC x i₀ s C CV) :
    ∀ v ∈ CV, v.slot = s ∧
      (∃ k, x ∈ H (tr.time k) ∧ tr.projAC.SendOrAdmit x k v ∧ sp.ts s ≤ tr.time k ∧
        tr.time k < sp.ts s + 2 * sp.Δ) ∧
      ∃ Hv ∈ tr.HonestBlocksAt H, Hv.root = v.head ∧ Anc (tr.HonestBlocksAt H) C Hv ∧
        (Hv.root = sp.genesisRoot ∨ ∃ k, x ∈ H (tr.time k) ∧ tr.projAC.AcceptAt x k Hv ∧
          tr.time k < sp.ts s + 2 * sp.Δ) := by
  have hra := acRun.upTo (run.time_nonneg i₀)
  intro v hv
  obtain ⟨hvs, ⟨k, hk, hk1, hk2⟩, Hv, hHv, hHvr, hCHv, hacc⟩ :=
    hw.elim
      (fun hR => result_writer hra.localRun hra.vstart hx
        ((AC.upTo_resultAt run.time_mono).2 ⟨le_rfl, hR⟩) v hv)
      (fun hO => optimistic_writer_votes hra.localRun hra.vstart hx
        ((AC.upTo_optimisticLockAt run.time_mono).2 ⟨le_rfl, hO⟩) v hv)
  obtain ⟨hkd, hk⟩ := (ACTrace.upTo_sendOrAdmit run.time_mono).mp hk
  refine ⟨hvs, ⟨k, run.antitone hkd hx, hk, hk1, hk2⟩, Hv, hHv, hHvr, hCHv,
    hacc.imp_right fun ⟨k', hk', hk't⟩ => ?_⟩
  obtain ⟨hk'd, hk'⟩ := (ACTrace.upTo_acceptAt (tr := _)).mp hk'
  exact ⟨k', run.antitone hk'd hx, hk', hk't⟩

theorem voteExtends_upTo
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (coherent : Coherent (tr.HonestBlocksAt H))
    {b d : Time} (store : Generic.HeldStoreGeometry b tr H) (hd : 0 ≤ d) (hdb : d ≤ b)
    {x : Fin sp.n} (hx : x ∈ H d) {k : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : AC.VoteAt (tr.upTo d).projAC x k e) {C : (goldilocksNode sp).Blk}
    (h : AC.VoteExtends (tr.HonestBlocksAt H) e.msg C) :
    AC.VoteExtends ((tr.upTo d).HonestBlocks (H d)) e.msg C := by
  rw [RunTrace.upTo_projAC] at hv
  obtain ⟨hkd, hv⟩ := AC.upTo_voteAt.mp hv
  obtain ⟨Hd, hHd, hHdr, hCHd⟩ := h
  obtain ⟨ℓ, hc⟩ := hv
  obtain ⟨Hd₂, hHd₂, hHd₂r, -⟩ :=
    (cast_head_fcRoot_at run acRun (run.antitone hkd hx) hc).1
  have hHd₂' := mem_upTo_of_frame run hx hkd hc.1 hHd₂
  obtain rfl : Hd = Hd₂ := coherent.1 hHd (upTo_subset run hd hHd₂')
    (hHdr.trans hHd₂r.symm)
  exact ⟨Hd, hHd₂', hHdr, anc_upTo_of_right run store hd hdb hHd₂' hCHd⟩

theorem vote_of_awake_joined_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {y : Fin sp.n} {s : Nat} (hy : y ∈ H (sp.ts s + sp.Δ))
    (hmv : ∀ i, (∀ k < i, tr.time k ≤ sp.ts s + sp.Δ) → (tr.state y i).ac.mayVote s = true)
    (hw : tr.awake y (sp.ts s + sp.Δ)) (hj : tr.JoinedAt y (sp.ts s + sp.Δ)) :
    ∃ k e, HVoteAt tr H y k e ∧ e.msg.slot = s ∧ tr.time k ≤ sp.ts s + sp.Δ := by
  simpa only [hVoteAt_iff, and_assoc] using
    Generic.selected_vote_of_awake_joined run.toLocalRun calendar acRun hy hmv hw
      ((projAC_joinedAt_iff run.time_nonneg y _).mp hj)

theorem slowLockAt_of_upTo
    (hmono : Monotone tr.time) {d : Time} {x : Fin sp.n}
    {i s : Nat} {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : AC.SlowLockAt (tr.projAC.upTo d) x i s B) :
    tr.time i ≤ d ∧ AC.SlowLockAt tr.projAC x i s B := by
  obtain ⟨ℓ, C, hu, hconf, hdeep⟩ := h
  obtain ⟨hid, hu⟩ := (AC.upTo_updateAt hmono).mp hu
  have hst := Trace.upTo_state tr.projAC x (fun _ hk => (hmono hk.le).trans hid)
  refine ⟨hid, ℓ, C, hu, by rwa [hst] at hconf, ?_⟩
  simpa only [hst, Trace.upTo_time] using hdeep

theorem lock_below_origin_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {x : Fin sp.n} {i s : Nat} (hx : x ∈ H (tr.time i))
    {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : (∃ CV, AC.FastLockAt tr.projAC x i s C CV) ∨ AC.SlowLockAt tr.projAC x i s C) :
    ∃ O OV, (AC.ResultAt tr.projAC x i s O OV ∨ AC.OptimisticLockAt tr.projAC x i s O OV) ∧
      Anc (tr.HonestBlocksAt H) C O := by
  rcases h with ⟨CV, ⟨ℓ, O, hu, hconf, hdeep, -⟩ | hop⟩ | ⟨ℓ, O, hu, hconf, hdeep⟩
  · exact ⟨O, _, Or.inl ⟨ℓ, hu, hconf, rfl⟩,
      ((AC.deepest_mem hdeep).1.1.2.2).mono (frameIn_at run acRun hx hu.1).2⟩
  · exact ⟨C, CV, Or.inr hop, .refl⟩
  · exact ⟨O, _, Or.inl ⟨ℓ, hu, hconf, rfl⟩,
      ((AC.deepest_mem hdeep).1.1.2.2).mono (frameIn_at run acRun hx hu.1).2⟩

theorem lockWithin_below_origin
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} {b : Time}
    (h : LockWithin tr H C s b) :
    ∃ O, OriginWithin tr H O s b ∧ Anc (tr.HonestBlocksAt H) C O := by
  obtain ⟨x, i, hx, hib, h⟩ := lockWithin_iff.1 h
  obtain ⟨O, OV, hO, hCO⟩ := lock_below_origin_at run acRun hx h
  exact ⟨O, originWithin_iff.2 ⟨x, i, OV, hx, hib, hO⟩, hCO⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end
