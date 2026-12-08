module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalAnchorOrigin
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.RecordSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHealedVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProposalPasses
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ConsumeBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalSeedRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalSeedCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedLowFinal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ChainAccountability
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The healed record after an honest post-drain update

From a reader's own honest post-drain update on, its record and every later
write are members of the reset's healed family. The six source callbacks of
the family-generic record kernel follow from the healed compatibility and
votes, the drained live locks, the healed high rows and the update's fast lock. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- An honest write of a label at least `u − 1`, for a slot `u` at or after the
reset's drain, is a healed origin through the deadline. -/
theorem final_healed_write_member (Q : HealthyQueryAt S A V cfg M cap) {a : Time} {u : Nat}
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    {y : Fin (Fintype.card V)} {k l : Nat} {C : Blk Q.params}
    {CV : Set (AC.Vote (Fintype.card V))}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time k))
    (hkb : Q.trace.time k ≤ Q.deadline)
    (hw : AC.ResultAt Q.trace.projAC y k l C CV ∨ AC.OptimisticLockAt Q.trace.projAC y k l C CV)
    (hl : u ≤ l + 1) :
    Compose.Growing.HealedOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
      (Healing.Growing.healedLockFloor Q.params a)
      (Healing.Growing.healedOriginFloor Q.params a) C l Q.deadline := by
  rw [Healing.drainTime_eq] at hR
  have h : Q.params.slot a + 2 * Q.params.k + 5 ≤ u := by
    exact_mod_cast (AC.ts_le_iff Q.params).mp hR
  refine Compose.Growing.HealedOrigin.of_origin ?_
    (Compose.Growing.originWithin_iff.2 ⟨y, k, CV, hy, hkb, hw⟩)
  change Healing.cleanLabel Q.params a + Q.params.k + 2 + Q.params.k - 1 ≤ l
  rw [Healing.cleanLabel_eq]
  omega

set_option backward.isDefEq.respectTransparency false in
/-- A held honest row naming the reader's justified root has height at least the
reader's justified height: its signer's report entry is the justified block. -/
private theorem cache_row_height_ge {sp : AC.ACParams} {tr : GoldilocksTrace sp}
    {H : Time → Set (Fin sp.n)} {horizon : Time} {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (G : Generic.HeldStoreGeometry horizon tr H) (Sc : Generic.SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (hU : Coherent (tr.HonestBlocksAt H))
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ horizon)
    (hle : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {Z : AC.Blk sp.n (List (FG.Att sp.n))} (hZ : Z ∈ (tr.state y i).fg.tree)
    {a : FG.Att sp.n} (ha : a ∈ Z.fgPayload) (hav : a.val ∈ H t)
    (haT : a.T = (tr.state y i).fg.J.root) :
    (tr.state y i).fg.hj ≤ a.h := by
  obtain ⟨k, hki, C, hc⟩ := Generic.held_att_signed_at_with hrun ht hle hy ⟨Z, hZ, ha⟩ hav
  have hkt := hle k hki
  have hvk := hrun.antitone hkt hav
  obtain ⟨r, -, -, hrt, B, hB, hBr, -, hBh, -⟩ :=
    Generic.selected_sign_from_report_of_geometry G Sc hrun hvk (hkt.trans htb) hc
  have hrt' : tr.time r ≤ t := hrt ▸ hkt
  have hvr := hrun.antitone hrt' hav
  have hJ := (G.cache y i t ht htb hle hy).2.1
  have hBU : B ∈ tr.HonestBlocksAt H :=
    ⟨a.val, r, tr.time r, hrun.time_nonneg r, fun q hq => hrun.time_mono hq.le, hvr, hB⟩
  have hJU : (tr.state y i).fg.J ∈ tr.HonestBlocksAt H := ⟨y, i, t, ht, hle, hy, hJ⟩
  obtain rfl : B = (tr.state y i).fg.J := hU.1 hBU hJU (hBr.trans haT)
  have hsh := G.shared_state y i t a.val r (tr.time r) ht htb hle hy (hrun.time_nonneg r)
    (hrt'.trans htb) (fun q hq => hrun.time_mono hq.le) hvr _ hJ hB
  rcases G.J_self_entry y i t ht htb hle hy with ⟨-, h0⟩ | ⟨hh, -⟩
  · omega
  · rw [← hh, hsh, hBh]

set_option backward.isDefEq.respectTransparency false in
/-- **An honest finalized block after the cut is on the healed chain.** A low
justification finalizes below the reset seed; a high one is named by an honest
row whose healed writer lies above the justified block. -/
theorem final_healed_floor (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hab : a ≤ Q.deadline)
    {p : Fin (Fintype.card V)} {c : Nat} {d : Time} (hd0 : 0 ≤ d) (hdb : d ≤ Q.deadline)
    (hzd : Healing.cutZ Q.params.toParams Q.gst ≤ d)
    (hi : ∀ q < c, Q.trace.time q ≤ d) (hp : Q.run.2.key p ∉ Q.run.2.faultyAt d) :
    (Q.trace.state p c).fg.F.root = Q.params.genesisRoot ∨
      ∃ C s, Compose.Growing.HealedOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline ∧
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
        (Q.trace.state p c).fg.F C := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac.localRun.coherent
  have hbh := Q.deadline_bounded
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  have sub : (Q.trace.state p c).fg.tree ⊆ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    fun _ h => ⟨p, c, d, hd0, hi, hp, h⟩
  have cache := G.cache p c d hd0 hdb hi hp
  have hFJ : Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
      (Q.trace.state p c).fg.F (Q.trace.state p c).fg.J := cache.2.2.1.mono sub
  by_cases hlow : (Q.trace.state p c).fg.hj ≤ Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
  · obtain ⟨x, r, m, O, ho, hra, -⟩ := final_seed_held Q ha le_rfl hab
    exact Or.inr ⟨O, m, .of_high (hra.trans hab) ho,
      Generic.selected_low_finalized_below_origin_geometry G src hrun.toLocalRun
        (nativeChainAccountabilityFacts S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
          Q.observationBudget _) hd0 hdb hi hp hlow ho (hra.trans hab)⟩
  have facts := native_sleepy_facts S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
    Q.observationBudget
  rcases facts.cacheHonest p c d d hd0 hi hp le_rfl (hdb.trans hbh) _ (Or.inl rfl) with
    hg | ⟨v, hv, Z, hZ, att, hatt, hav, haT⟩
  · left
    have hgen := G.genesis p c d hd0 hdb hi hp
    have hJg : (Q.trace.state p c).fg.J = Q.params.toParams.genesisBlock
        (goldilocksNode Q.params).genesisPayload := hU.1 (sub cache.2.1) (sub hgen.1) hg
    have hgF := (hgen.2.2.2.2 _ cache.1).mono sub
    rw [hJg] at hFJ
    rw [Anc.antisymm hU hFJ hgF]
    rfl
  have hvd : Q.run.2.key att.val ∉ Q.run.2.faultyAt d := hav ▸ hv
  have hjh : (Q.trace.state p c).fg.hj ≤ att.h :=
    cache_row_height_ge G src hrun.toLocalRun hU hd0 hdb hi hp hZ hatt hvd haT
  have hΔ := Q.params.toParams.hΔ
  obtain ⟨m, hmc, -, k, hkm, -, D, ⟨q, hqk, hD, hDT⟩, w, hwk, C, l, O, OV, hC, -, hDC, -⟩ :=
    final_high_row_member Q ha (T := Healing.drainTime Q.params a) (by linarith) le_rfl hd0 hdb
      hzd hi hp hZ hatt hvd (by omega)
  have hqd : ∀ q' < q, Q.trace.time q' ≤ d :=
    fun q' hq' => hi q' (by omega)
  have hDU := fun B (hB : B ∈ (Q.trace.state att.val q).fg.tree) =>
    (⟨att.val, q, d, hd0, hqd, hvd, hB⟩ : B ∈ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
  obtain ⟨⟨E, hE, hEr, hED, -⟩, -⟩ := G.entry att.val q d hd0 hdb hqd hvd D hD
  have hEJ : E = (Q.trace.state p c).fg.J :=
    hU.1 (hDU E hE) (sub cache.2.1) (hEr.trans (hDT.trans haT))
  subst hEJ
  have hwd : Q.trace.time w ≤ Q.deadline :=
    (hi w (by omega)).trans hdb
  exact Or.inr ⟨C, l, hC.mono hwd, hFJ.trans ((hED.mono fun _ h => hDU _ h).trans hDC)⟩

set_option backward.isDefEq.respectTransparency false in
/-- **A healed member held at an honest state after the reset's service is viable
or below the state's finalized block.** The reader is honest at `t ≤` deadline, every
cut before `i` is at a time `≤ t`, and it made a call `c ≤ i` at a time in `[a + Δ, t]`.
Above the reset seed the member is high and compatible with every bounded high origin
and member; below the seed it inherits the seed's viability. The seed is held at the
call `c` and so at `i`, the finalized block being on the healed chain. No call at `i`
is needed. -/
theorem final_healed_member_viable_at (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    (hab : a ≤ Q.deadline)
    {p : Fin (Fintype.card V)} {i : Nat} {t : Time} (ht0 : 0 ≤ t) (htb : t ≤ Q.deadline)
    (hpre : ∀ q < i, Q.trace.time q ≤ t) (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt t)
    {c : Nat} (hci : c ≤ i) {ell : ACLabel (goldilocksNode Q.params)}
    (hcall : Q.trace.projAC.CallAt p c ell)
    (hac : a + Q.params.Δ ≤ Q.trace.time c) (hct : Q.trace.time c ≤ t)
    {C : Blk Q.params} {s : Nat}
    (hC : Compose.Growing.HealedOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
      (Healing.Growing.healedLockFloor Q.params a)
      (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline)
    (hCt : C ∈ (Node.frame (Q.trace.state p i)).tree) :
    C ∈ (Node.frame (Q.trace.state p i)).viableTree (Node.frame (Q.trace.state p i)).tree ∨
      (Node.frame (Q.trace.state p i)).Anc C (Node.frame (Q.trace.state p i)).F := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hac' := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac'.localRun.coherent
  obtain ⟨hpos, hz0, hzd, c₀, hsnap⟩ := final_cutZ_snapshot Q
  have Gall := heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have srcAll := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  have hΔ := Q.params.toParams.hΔ
  have ha0 : 0 ≤ a := by
    obtain ⟨_, k, _, _, _, _, hk⟩ := ha.1
    exact hk ▸ hrun.time_nonneg k
  have hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a := fun D hD => by
    rcases hcover with hq | hc
    · linarith [hq D hD]
    · linarith [hc.drain_le D hD, Healing.lt_drainTime (sp := Q.params) ha0]
  have hfloor := final_reset_slot_floor Q ha hab hqa
  have cmp := fun {B C : Blk Q.params} {l l' : Nat} =>
    final_healed_compatible_of_cover (B := B) (C := C) (s := l) (u := l') Q hz0 hzd hsnap
      ha hab hqa hfloor hcover
  have hPhi : FrameOK (Node.frame (Q.trace.state p i)) := G.frameOK p i t ht0 htb hpre hpH
  have sub : (Node.frame (Q.trace.state p i)).tree ⊆ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    fun W hW => ⟨p, i, t, ht0, hpre, hpH, hW.1⟩
  -- the reset seed
  obtain ⟨x, r, m, S₀, hS, hra, -, held⟩ := final_seed_held Q ha hab le_rfl
  have hS₀b : Q.trace.time r ≤ Q.deadline := hra.trans hab
  have hS₀ := Compose.Growing.HealedOrigin.of_high
    (rL := Healing.Growing.healedLockFloor Q.params a)
    (rO := Healing.Growing.healedOriginFloor Q.params a) hS₀b hS
  have viable_of_above {B : Blk Q.params} {l : Nat}
      (hB : Compose.Growing.HealedOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) B l Q.deadline)
      (hSB : Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) S₀ B)
      (hBt : B ∈ (Node.frame (Q.trace.state p i)).tree) :
      B ∈ (Node.frame (Q.trace.state p i)).viableTree (Node.frame (Q.trace.state p i)).tree ∨
        (Node.frame (Q.trace.state p i)).Anc B (Node.frame (Q.trace.state p i)).F :=
    final_held_origin_viable_at Q hcover ht0 htb hpre hpH
      (fun _ _ _ _ hO' hr' => cmp (Compose.Growing.HealedOrigin.of_high hr' hO') hB)
      (fun _ _ _ hC' => cmp hC' hB)
      (fun hBs => Generic.selected_high_of_ancestor_geometry Gall srcAll hrun hS
        (hS₀b.trans hbh) ht0 (htb.trans hbh) hpre hpH hBs hSB) hBt
  rcases cmp hS₀ hC with hSC | hCS
  · exact viable_of_above hC hSC hCt
  -- below the seed: the finalized block is on the healed chain, so comparable with the seed
  have hzt : Healing.cutZ Q.params.toParams Q.gst ≤ t := by
    have hca := Generic.selected_cutZ_lt_reset_of_geometry G src hrun hz0 hzd hsnap ha hab
    change Healing.cutZ Q.params.toParams Q.gst < a at hca
    linarith
  have hFS : Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) (Q.trace.state p i).fg.F S₀ ∨
      Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) S₀ (Q.trace.state p i).fg.F := by
    have hFU := sub hPhi.rooted.1
    rcases final_healed_floor Q ha hab ht0 htb hzt hpre hpH with hg | ⟨D, l, hD, hFD⟩
    · left
      have hgen := G.genesis p i t ht0 htb hpre hpH
      have hFg : (Q.trace.state p i).fg.F = Q.params.toParams.genesisBlock
          (goldilocksNode Q.params).genesisPayload :=
        hU.1 hFU ⟨p, i, t, ht0, hpre, hpH, hgen.1⟩ hg
      rw [hFg]
      exact (Compose.Growing.SleepyKernel.genesis_anc_at G ht0 htb hpre hpH hCt.1).2.trans hCS
    · rcases cmp hD hS₀ with hDS | hSD
      · exact Or.inl (hFD.trans hDS)
      · exact Anc.total hU hFD hSD
  rcases hFS with hFS | hSF
  · -- the seed is held at the call `c`, hence at `i`
    have hcpre : ∀ q < c, Q.trace.time q ≤ Q.trace.time c :=
      fun _ hq => hrun.time_mono hq.le
    have hpc : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time c) :=
      fun h => hpH (Q.run.2.faultyAt_mono hct h)
    have hfr := src.frame p c ell hpc (hct.trans htb) (Compose.projAC_callAt.mp hcall)
    have hFc : Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) ell.frame.F S₀ := by
      rw [hfr, Goldilocks.Node.frame_eq, Store.toFrame_F]
      exact (G.F_mono p i t ht0 htb hpre hpH c hci).trans hFS
    have hS₀c := held p c ell hpc hcall hac (hct.trans htb) hFc
    rw [hfr] at hS₀c
    have hS₀i := G.tree_mono p i t ht0 htb hpre hpH c hci hS₀c.1
    have hS₀t : S₀ ∈ (Node.frame (Q.trace.state p i)).tree :=
      ⟨hS₀i, G.lift_anc p i t ht0 htb hpre hpH _ _ hFS hS₀i⟩
    have hCS' := ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi sub hCt hCS hS₀t
    rcases viable_of_above hS₀ .refl hS₀t with hv | hSF'
    · obtain ⟨W, hW, hWv, hSW⟩ := Frame.viableTree_witness hv
      exact Or.inl (Frame.mem_viableTree_iff.mpr
        ⟨hCt, hPhi.rooted.2 C hCt, W, hW, hWv, hCS'.trans hSW⟩)
    · exact Or.inr (hCS'.trans hSF')
  · exact Or.inr (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi sub hCt
      (hCS.trans hSF) hPhi.rooted.1)

set_option backward.isDefEq.respectTransparency false in
/-- **A healed member held at an honest call after the reset's service is viable
or below the call's finalized block**: `final_healed_member_viable_at` at the call. -/
theorem final_healed_member_viable (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    (hab : a ≤ Q.deadline)
    {p : Fin (Fintype.card V)} {c : Nat}
    (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time c))
    {ell : ACLabel (goldilocksNode Q.params)} (hci : Q.trace.projAC.CallAt p c ell)
    (hac : a + Q.params.Δ ≤ Q.trace.time c) (hcb : Q.trace.time c ≤ Q.deadline)
    {C : Blk Q.params} {s : Nat}
    (hC : Compose.Growing.HealedOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
      (Healing.Growing.healedLockFloor Q.params a)
      (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline)
    (hCt : C ∈ ell.frame.tree) :
    C ∈ ell.frame.viableTree ell.frame.tree ∨ ell.frame.Anc C ell.frame.F := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hfr := (Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline).frame p c ell hpH hcb
    (Compose.projAC_callAt.mp hci)
  rw [hfr] at hCt ⊢
  exact final_healed_member_viable_at Q ha hcover hab (hrun.time_nonneg c) hcb
    (fun _ hq => hrun.time_mono hq.le) hpH le_rfl hci hac le_rfl hC hCt

/-- A reset time `a ≥ 0` is at least `Δ` before its drain time. -/
private theorem add_delta_le_drainTime (sp : AC.ACParams) {a : Time} (ha0 : 0 ≤ a) :
    a + sp.Δ ≤ Healing.drainTime sp a := by
  have hΔ := sp.toParams.hΔ
  have h1 : a < sp.ts ((sp.slot a : Int) + 1) := not_le.1 fun h => by
    have := (AC.ts_le_iff_le_slot sp ha0 _).1 h
    omega
  have h2 : sp.ts ((sp.slot a : Int) + 2) ≤ Healing.drainTime sp a := by
    rw [Healing.drainTime_eq]
    exact (AC.ts_le_iff sp).2 (by push_cast; omega)
  simp only [AC.ACParams.ts] at h1 h2
  linarith

set_option backward.isDefEq.respectTransparency false in
/-- A write at a cut at or after `t_u` has a label at least `u − 1`: an update of
label `l` runs at `t_l + 6Δ`, an optimistic lock at a time of its slot `l`. -/
theorem write_label_ge (Q : HealthyQueryAt S A V cfg M cap) {u : Nat}
    {y : Fin (Fintype.card V)} {m l : Nat} {C : Blk Q.params}
    {CV : Set (AC.Vote (Fintype.card V))} (hm0 : 0 ≤ Q.trace.time m)
    (hu : Q.params.ts u ≤ Q.trace.time m)
    (hw : AC.ResultAt Q.trace.projAC y m l C CV ∨ AC.OptimisticLockAt Q.trace.projAC y m l C CV) :
    u ≤ l + 1 := by
  rcases hw with ⟨ℓ, hup, -⟩ | ⟨ℓ, A', -, hs, -⟩
  · have h := hu.trans_eq hup.2.2.1
    by_contra hc
    have : Q.params.ts ((l : Int) + 2) ≤ Q.params.ts u :=
      (AC.ts_le_iff Q.params).2 (by omega)
    have hΔ := Q.params.toParams.hΔ
    simp only [AC.ACParams.ts] at this h
    linarith
  · have := (AC.ts_le_iff_le_slot Q.params hm0 u).mp hu
    change (u : Int) ≤ (Q.params.slot (Q.trace.time m) : Int) at this
    change Q.params.slot (Q.trace.time m) = l at hs
    omega

set_option backward.isDefEq.respectTransparency false in
/-- **Healed record history from a post-drain cut.** From a cut at or after `t_u`,
for a drained slot `u`, every write of an honest reader is a healed member and every
healed member it holds at a call is viable, so the record history over the reader's
prefix through `t` extends from that cut on, whatever its base root. -/
private theorem final_healed_record_extend (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    {y : Fin (Fintype.card V)} {t : Time} (ht0 : 0 ≤ t) (htb : t ≤ Q.deadline)
    (hyt : Q.run.2.key y ∉ Q.run.2.faultyAt t) {k₁ n : Nat} (hkn : k₁ ≤ n)
    (hk₁ : Q.params.ts u ≤ Q.trace.time k₁) (hle : ∀ m < n, Q.trace.time m ≤ t) {r₀ : Nat}
    (h₀ : Compose.RecordWriter (Q.trace.projAC.upTo t) y r₀
      (fun C l => Compose.Growing.HealedOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C l Q.deadline)
      (fun C l => Compose.Growing.HealedOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C l Q.deadline) k₁) :
    Compose.RecordWriter (Q.trace.projAC.upTo t) y r₀
      (fun C l => Compose.Growing.HealedOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C l Q.deadline)
      (fun C l => Compose.Growing.HealedOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C l Q.deadline) n := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hmono := hrun.time_mono
  have hac' := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hr := (hac'.upTo ht0).localRun
  have hΔ := Q.params.toParams.hΔ
  have honest : ∀ m, Q.trace.time m ≤ t →
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time m) :=
    fun m hm h => hyt (Q.run.2.faultyAt_mono hm h)
  have hafter : ∀ m, k₁ ≤ m → Q.params.ts u ≤ Q.trace.time m :=
    fun m hm => hk₁.trans (hmono hm)
  have ha0 : 0 ≤ a := by
    obtain ⟨_, k, _, _, _, _, hk⟩ := hreset.1
    exact hk ▸ hrun.time_nonneg k
  have haΔ : a + Q.params.Δ ≤ Q.params.ts u := (add_delta_le_drainTime Q.params ha0).trans hR
  have write : ∀ m, k₁ ≤ m → m < n → ∀ C s CV,
      AC.ResultAt Q.trace.projAC y m s C CV ∨ AC.OptimisticLockAt Q.trace.projAC y m s C CV →
      Compose.Growing.HealedOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline :=
    fun m h₁ h₂ _ _ _ hw => final_healed_write_member Q hR (honest m (hle m h₂))
      ((hle m h₂).trans htb) hw (write_label_ge Q (hrun.time_nonneg m) (hafter m h₁) hw)
  exact Compose.record_writer_from hr (hac'.upTo ht0).vstart hyt hkn h₀
    (fun m h₁ h₂ C s CV hres =>
      write m h₁ h₂ C s CV (Or.inl ((AC.upTo_resultAt hmono).mp hres).2))
    (fun m h₁ h₂ C s CV hopt =>
      write m h₁ h₂ C s CV (Or.inr ((AC.upTo_optimisticLockAt hmono).mp hopt).2))
    (fun m h₁ h₂ ell' hc C hC s hO =>
      final_healed_member_viable Q hreset hcover
        ((le_of_lt (Healing.lt_drainTime (sp := Q.params) ha0)).trans
          (hR.trans ((hafter m h₁).trans ((hle m h₂).trans htb))))
        (honest m (hle m h₂)) ((Trace.upTo_callAt _).mp hc).2
        (haΔ.trans (hafter m h₁)) ((hle m h₂).trans htb) hO hC)

set_option backward.isDefEq.respectTransparency false in
/-- **The record after an honest post-drain update is a healed writer.** Just after
the reader's slot-`u` update, its record is written by a call from the first cut at
or after `t_u` on, by a result or optimistic lock of label at least `u − 1`: the
record before `t_u` is genesis or the root of a block of slot below `u`, and the
update moves the record onto the slot-`u` proposal `B` or keeps one above it. -/
theorem final_healed_record_base (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    {B : AsChainShape.Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    {y : Fin (Fintype.card V)} {j : Nat}
    {ell : ACLabel (goldilocksNode Q.params)} (hup : AC.UpdateAt Q.trace.projAC y j u ell)
    {t : Time} (hjt : Q.trace.time j ≤ t) (htb : t ≤ Q.deadline)
    (hyt : Q.run.2.key y ∉ Q.run.2.faultyAt t) :
    Compose.RecordWriter (Q.trace.projAC.upTo t) y Q.params.genesisRoot
      (fun C l => Compose.Growing.HealedOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C l Q.deadline)
      (fun C l => Compose.Growing.HealedOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C l Q.deadline) (j + 1) := by
  classical
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hmono := hrun.time_mono
  have hac' := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac'.localRun.coherent
  have hΔ := Q.params.toParams.hΔ
  have hj0 := hrun.time_nonneg j
  have ht0 : 0 ≤ t := hj0.trans hjt
  have hr := (hac'.upTo ht0).localRun
  have hvs := (hac'.upTo ht0).vstart
  have hjtime : Q.trace.time j = Q.params.ts u + 6 * Q.params.Δ := hup.2.2.1
  have hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline := hjtime ▸ hjt.trans htb
  have honest : ∀ m, Q.trace.time m ≤ t →
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time m) :=
    fun m hm h => hyt (Q.run.2.faultyAt_mono hm h)
  have hyj := honest j hjt
  have hle : ∀ m < j + 1, Q.trace.time m ≤ t := fun m hm => (hmono (by omega)).trans hjt
  obtain ⟨hBt, -, -, -, -, hlc⟩ :=
    final_post_drain_update_selection Q hreset hcover hR hgu hTb hBs ho hta hdes hz hyj hup
  have hR' := hR
  rw [Healing.drainTime_eq] at hR
  have hau : Q.params.slot a + 2 * Q.params.k + 5 ≤ u := by
    exact_mod_cast (AC.ts_le_iff Q.params).mp hR
  -- the first cut at or after `t_u`
  have hex : ∃ m, Q.params.ts u ≤ Q.trace.time m := ⟨j, by rw [hjtime]; linarith⟩
  have hk₁ : Q.params.ts u ≤ Q.trace.time (Nat.find hex) := Nat.find_spec hex
  have hk₁j : Nat.find hex ≤ j := Nat.find_min' hex (by rw [hjtime]; linarith)
  -- the record at that cut is genesis or the root of a held block of slot below `u`
  have h0 : ((Q.trace.projAC.upTo t).state y 0).latestConfirmed = Q.params.genesisRoot := by
    rcases Compose.recordWriter_iff.1
        (Compose.recordWriter_zero hr hvs hyt (fun _ _ => True) (fun _ _ => True)) with
      h | ⟨_, h, -⟩
    · exact h
    · exact absurd h (Nat.not_lt_zero _)
  have hold : ((Q.trace.projAC.upTo t).state y (Nat.find hex)).latestConfirmed =
        Q.params.genesisRoot ∨
      ∃ C ∈ Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}),
        C.slot < u ∧ C.root = ((Q.trace.projAC.upTo t).state y (Nat.find hex)).latestConfirmed := by
    rcases Compose.record_root_from hr hvs hyt (Nat.zero_le (Nat.find hex)) with
      h | ⟨m, -, hm, ell', hc, C, hC, hCr⟩
    · exact Or.inl (h.trans h0)
    · refine Or.inr ⟨C, (AC.frameIn_of_callAt hr hyt hc).2 hC, ?_, hCr⟩
      have hs := AC.frame_slot_leU Q.params hr.toU hyt hc C hC
      have hmt : ¬ Q.params.ts u ≤ Q.trace.time m := Nat.find_min hex hm
      have := (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg m) u).not.mp hmt
      change C.slot ≤ Q.params.slot (Q.trace.time m) at hs
      change ¬ ((u : Int) ≤ Q.params.slot (Q.trace.time m)) at this
      omega
  have hgenU : Q.params.toParams.genesisBlock (goldilocksNode Q.params).genesisPayload ∈
      Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    ⟨y, j, _, hj0, fun m hm => hmono hm.le, hyj,
      ((heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision).genesis
        y j _ hj0 (hjt.trans htb) (fun m hm => hmono hm.le) hyj).1⟩
  have fresh : ∀ R ∈ Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}),
      u ≤ R.slot →
      R.root ≠ ((Q.trace.projAC.upTo t).state y (Nat.find hex)).latestConfirmed := by
    intro R hRU hRs hRr
    rcases hold with hg | ⟨C, hCU, hCs, hCr⟩
    · obtain rfl := hU.1 hRU hgenU (hRr.trans hg)
      simp only [Params.genesisBlock] at hRs
      omega
    · obtain rfl := hU.1 hRU hCU (hRr.trans hCr.symm)
      omega
  -- every write and held member from that cut on is healed and viable
  have hw := final_healed_record_extend Q hreset hcover hR' ht0 htb hyt
    (Nat.le_succ_of_le hk₁j) hk₁ hle (Compose.recordWriter_iff.2 (Or.inl rfl))
  rcases Compose.recordWriter_iff.1 hw with heq | h
  swap
  · exact Compose.recordWriter_iff.2 (Or.inr h)
  exfalso
  have hcj : (Q.trace.projAC.upTo t).CallAt y j ell :=
    (Trace.upTo_callAt_of_le Q.trace.projAC hjt).mpr hup.1
  have sub := (AC.frameIn_of_callAt hr hyt hcj).2
  change ((Q.trace.projAC.upTo t).state y (j + 1)).latestConfirmed = _ at heq
  rw [Trace.upTo_state Q.trace.projAC y hle, Q.trace.projAC.state_succ_of_call hup.1, hlc] at heq
  unfold AC.updateLatestConfirmed at heq
  split_ifs at heq with hanc
  · obtain ⟨R, hR, hRr, hBR⟩ := hanc
    refine fresh R (sub hR) (hBs ▸ Healing.slot_le_of_anc hU (hBR.mono sub)) ?_
    rw [hRr, ← heq]
  · exact fresh B (sub hBt) hBs.ge heq

set_option backward.isDefEq.respectTransparency false in
/-- **Drained live locks are healed.** After the drain, a stored lock live at `t`
has a label at least the lock floor, and its block lies below the block of the
reader's own earlier lock write, a healed member. -/
private theorem final_healed_live_locks (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    {y : Fin (Fintype.card V)} {i : Nat} {t : Time}
    (hdr : Healing.drainTime Q.params a ≤ t) (ht0 : 0 ≤ t)
    (hi : ∀ k < i, Q.trace.time k ≤ t) (htb : t ≤ Q.deadline)
    (hyt : Q.run.2.key y ∉ Q.run.2.faultyAt t) :
    ∀ l ∈ (Q.trace.state y i).ac.locks, l.LiveAt Q.params t →
      ∀ L ∈ (Q.trace.state y i).fg.tree, L.root = l.block →
        L.root = Q.params.genesisRoot ∨ ∃ C s, Compose.Growing.HealedOrigin Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
          (Healing.Growing.healedLockFloor Q.params a)
          (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline ∧
        Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) L C := by
  intro l hl hlive L hL hLr
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hmono := hrun.time_mono
  have hac' := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac'.localRun.coherent
  have hr := (hac'.upTo ht0).localRun
  have hvs := (hac'.upTo ht0).vstart
  have hst : (Q.trace.projAC.upTo t).state y i = (Q.trace.state y i).ac := by
    rw [Trace.upTo_state Q.trace.projAC y hi]
    exact Generic.selected_ac_state_at hrun ht0 hi hyt
  have hl' : l ∈ ((Q.trace.projAC.upTo t).state y i).locks := hst ▸ hl
  have hfl : Healing.Growing.healedLockFloor Q.params a ≤ l.slot := by
    change Healing.cleanLabel Q.params a + Q.params.k + 2 ≤ l.slot
    exact Healing.drain_stored_lock_label hdr
      (hlive.trans ((AC.locksWF_state hr hvs hyt i).cap hl'))
  obtain ⟨r, hri, D, hraw, X, hXU, hXr, hXD⟩ :
      ∃ r < i, ∃ D,
        ((∃ CV, AC.FastLockAt (Q.trace.projAC.upTo t) y r l.slot D CV) ∨
          AC.SlowLockAt (Q.trace.projAC.upTo t) y r l.slot D) ∧
        ∃ X ∈ Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}),
          X.root = l.block ∧ Anc (Q.trace.HonestBlocksAt
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) X D := by
    cases hf : l.fast with
    | false =>
      obtain ⟨r, hri, D, hslow, hX⟩ := AC.slow_lock_provenance hr hvs hyt i l hl' hf
      exact ⟨r, hri, D, Or.inr hslow, hX⟩
    | true =>
      obtain ⟨r, hri, D, CV, hfast, hX⟩ := AC.fast_lock_provenance hr hvs hyt i l hl' hf
      exact ⟨r, hri, D, Or.inl ⟨CV, hfast⟩, hX⟩
  obtain rfl : L = X := hU.1 ⟨y, i, t, ht0, hi, hyt, hL⟩ hXU (hLr.trans hXr.symm)
  have hrt := hi r hri
  have horig : (∃ CV, AC.FastLockAt Q.trace.projAC y r l.slot D CV) ∨
      AC.SlowLockAt Q.trace.projAC y r l.slot D := by
    rcases hraw with ⟨CV, hf⟩ | ⟨ell', C, hu, hC, hslow⟩
    · exact Or.inl ⟨CV, ((AC.upTo_fastLockAt hmono).mp hf).2⟩
    · have hst' : (Q.trace.projAC.upTo t).state y r = Q.trace.projAC.state y r :=
        Trace.upTo_state Q.trace.projAC y (i := r) (fun _ hq => (hmono hq.le).trans hrt)
      simp only [Trace.upTo_time, hst'] at hslow hC
      exact Or.inr ⟨ell', C, ((AC.upTo_updateAt hmono).mp hu).2, hC, hslow⟩
  exact Or.inr ⟨D, l.slot, Compose.Growing.HealedOrigin.of_lock hfl
    (Compose.Growing.lockWithin_iff.2 ⟨y, r, fun h => hyt (Q.run.2.faultyAt_mono hrt h),
      hrt.trans htb, horig⟩), hXD⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The record after an honest post-drain update is held and healed.** At any cut `i`
of a reader after its own honest slot-`u` update at cut `j`, every earlier cut at a time
`≤ t ≤` deadline, the record is the root of a held block that is genesis or a member of
the reset's healed family. -/
theorem final_healed_record_held (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    {B : AsChainShape.Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    {y : Fin (Fintype.card V)} {j : Nat}
    {ell : ACLabel (goldilocksNode Q.params)} (hup : AC.UpdateAt Q.trace.projAC y j u ell)
    {i : Nat} (hji : j < i) {t : Time} (hi : ∀ m < i, Q.trace.time m ≤ t)
    (htb : t ≤ Q.deadline) (hyt : Q.run.2.key y ∉ Q.run.2.faultyAt t) :
    ∃ C ∈ (Q.trace.state y i).fg.tree, C.root = (Q.trace.state y i).ac.latestConfirmed ∧
      (C.root = Q.params.genesisRoot ∨ ∃ s, Compose.Growing.HealedOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
        (Healing.Growing.healedLockFloor Q.params a)
        (Healing.Growing.healedOriginFloor Q.params a) C s Q.deadline) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hmono := hrun.time_mono
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  have hjt := hi j hji
  have ht0 : 0 ≤ t := (hrun.time_nonneg j).trans hjt
  have honest : ∀ m, Q.trace.time m ≤ t →
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time m) :=
    fun m hm h => hyt (Q.run.2.faultyAt_mono hm h)
  have hjts : Q.params.ts u ≤ Q.trace.time j := by
    have h : Q.trace.time j = Q.params.ts u + 6 * Q.params.Δ := hup.2.2.1
    rw [h]; linarith [Q.params.toParams.hΔ]
  have h₀ := final_healed_record_base Q hreset hcover hR hgu hBs ho hta hdes hz hup hjt htb hyt
  have hwi := final_healed_record_extend Q hreset hcover hR ht0 htb hyt hji
    (hjts.trans (hmono j.le_succ)) hi h₀
  have hst : (Q.trace.projAC.upTo t).state y i = (Q.trace.state y i).ac := by
    rw [Trace.upTo_state Q.trace.projAC y hi]
    exact Generic.selected_ac_state_at hrun ht0 hi hyt
  rcases Compose.recordWriter_iff.1 hwi with hg | ⟨m, hmi, ellm, hc, C, hC, hCr, hw⟩
  · refine ⟨_, (G.genesis y i t ht0 htb hi hyt).1, ?_, Or.inl rfl⟩
    rw [← hst]
    exact hg.symm
  · have hcm := ((Trace.upTo_callAt _).mp hc).2
    have hfr := src.frame y m ellm (honest m (hi m hmi)) ((hi m hmi).trans htb)
      (Compose.projAC_callAt.mp hcm)
    have hCm : C ∈ (Q.trace.state y m).fg.tree := (hfr ▸ hC).1
    refine ⟨C, G.tree_mono y i t ht0 htb hi hyt m hmi.le hCm, hCr.trans (by rw [hst]), ?_⟩
    rcases hw with ⟨s, -, -, hO⟩ | ⟨-, hO, -⟩
    · exact Or.inr ⟨s, hO⟩
    · exact Or.inr ⟨_, hO⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Both record source arms after an honest post-drain update** (HS-3). At any
cut `i` of a reader after its own honest slot-`u` update at cut `j`, every earlier cut
at a time `≤ t ≤` deadline (a read point; no call at `i` is needed), the record is
compared with every live lock and the finalized block, and is below the anchor or a
viable healed member extended by every honest vote of the latest view. The family is
the reset's healed family through the deadline; its six source callbacks come from the
post-drain update, the healed compatibility and votes, the healed finalized floor and
the drained live locks; viability at `i` holds by `final_healed_member_viable_at`. -/
theorem final_healed_record_sources (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    {B : AsChainShape.Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    {y : Fin (Fintype.card V)} {j : Nat}
    {ell : ACLabel (goldilocksNode Q.params)} (hup : AC.UpdateAt Q.trace.projAC y j u ell)
    {i : Nat} (hji : j < i) {t : Time} (hi : ∀ m < i, Q.trace.time m ≤ t) (htb : t ≤ Q.deadline)
    (hyt : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    {L : Nat} (hL : (L : Int) = (AC.latestView Q.params (Q.trace.state y i).ac
      (Node.frame (Q.trace.state y i)) t).2)
    {R : Blk Q.params}
    (hRl : AC.lookup (Node.frame (Q.trace.state y i)) (Q.trace.state y i).ac.latestConfirmed =
      some R) :
    (∀ X ∈ AC.liveLockBlocks Q.params (Q.trace.state y i).ac.locks
        (Node.frame (Q.trace.state y i)) t ∪ {(Node.frame (Q.trace.state y i)).F},
      Compatible (Node.frame (Q.trace.state y i)).tree X R) ∧
    ((Node.frame (Q.trace.state y i)).Anc R
        (AC.getAnchor Q.params (Q.trace.state y i).ac (Node.frame (Q.trace.state y i)) t) ∨
      (R ∈ (Node.frame (Q.trace.state y i)).viableTree (Node.frame (Q.trace.state y i)).tree ∧
        ∀ z q e, Compose.Growing.HVoteAt Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) z q e → Q.trace.time q ≤ t →
          e.msg.slot = L → AC.VoteExtends (Q.trace.HonestBlocksAt
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg R)) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun0 := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hrun := hrun0.toLocalRun
  have hmono := hrun.time_mono
  have hac' := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac'.localRun.coherent
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  obtain ⟨-, hz0, hzd, c₀, hsnap⟩ := final_cutZ_snapshot Q
  have hjt := hi j hji
  have ht0 : 0 ≤ t := (hrun.time_nonneg j).trans hjt
  have honest : ∀ m, Q.trace.time m ≤ t →
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time m) :=
    fun m hm h => hyt (Q.run.2.faultyAt_mono hm h)
  have hjts : Q.params.ts u ≤ Q.trace.time j := by
    have h : Q.trace.time j = Q.params.ts u + 6 * Q.params.Δ := hup.2.2.1
    rw [h]; linarith [Q.params.toParams.hΔ]
  have ha0 : 0 ≤ a := by
    obtain ⟨_, k, _, _, _, _, hk⟩ := hreset.1
    exact hk ▸ hrun.time_nonneg k
  have haΔ : a + Q.params.Δ ≤ Q.params.ts u := (add_delta_le_drainTime Q.params ha0).trans hR
  have hdr : Healing.drainTime Q.params a ≤ t := hR.trans (hjts.trans hjt)
  have hab : a ≤ Q.deadline := by linarith [Q.params.toParams.hΔ]
  have hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a := fun D hD => by
    rcases hcover with hq | hc
    · linarith [hq D hD]
    · linarith [hc.drain_le D hD, Healing.lt_drainTime (sp := Q.params) ha0,
        Q.params.toParams.hΔ]
  have hfloor := final_reset_slot_floor Q hreset hab hqa
  have hzt : Healing.cutZ Q.params.toParams Q.gst ≤ t := by
    have hca := Generic.selected_cutZ_lt_reset_of_geometry G src hrun hz0 hzd hsnap hreset hab
    change Healing.cutZ Q.params.toParams Q.gst < a at hca
    linarith [Q.params.toParams.hΔ]
  have h₀ := final_healed_record_base Q hreset hcover hR hgu hBs ho hta hdes hz hup hjt htb hyt
  refine Compose.Growing.SleepyKernel.record_sources_at_with hrun0 hac' hU G ht0 htb hi hyt hji h₀
    (fun m h₁ h₂ C s CV hw => final_healed_write_member Q hR (honest m (hi m h₂))
      ((hi m h₂).trans htb) hw
      (write_label_ge Q (hrun.time_nonneg m) (hjts.trans (hmono (by omega))) hw))
    ?_ (fun _ _ _ _ hC hC' => final_healed_compatible_of_cover Q hz0 hzd hsnap hreset hab hqa
      hfloor hcover hC hC') ?_ (final_healed_floor Q hreset hab ht0 htb hzt hi hyt)
    (final_healed_live_locks Q hdr ht0 hi htb hyt)
    (fun C s hO z q e hv hqt hs => final_healed_votes_of_cover Q hz0 hzd hsnap hreset hab hqa
      hfloor hcover hO z q e hv (hqt.trans htb) hs) hL hRl
  · intro m h₁ h₂ _ C s hO hC
    exact (final_healed_member_viable_at Q hreset hcover hab ht0 htb
      (fun q hq => hi q (by omega)) hyt (c := j) (by omega) hup.1 (haΔ.trans hjts) hjt
      hO hC).symm
  · exact final_healed_record_held Q hreset hcover hR hgu hBs ho hta hdes hz hup hji hi htb hyt

set_option backward.isDefEq.respectTransparency false in
/-- **The effective record stays above the post-drain proposal** (HS-4). After a
reader's own honest slot-`u` update at cut `j`, at every later cut `n` read through
`t` up to the deadline its effective record extends the slot-`u` proposal `B`: the
update confirms `B` or keeps a record above it, every later write is a healed member
compatible with `B`, and every later finalized block is on the healed chain. -/
theorem final_healed_record_interval (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    {B : AsChainShape.Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    {y : Fin (Fintype.card V)} {j : Nat}
    {ell : ACLabel (goldilocksNode Q.params)} (hup : AC.UpdateAt Q.trace.projAC y j u ell)
    {n : Nat} (hjn : j < n) {t : Time} (hle : ∀ m < n, Q.trace.time m ≤ t)
    (htb : t ≤ Q.deadline) (hyt : Q.run.2.key y ∉ Q.run.2.faultyAt t) :
    Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B
      ((AC.lookup (Node.frame (Q.trace.state y n))
        (Q.trace.state y n).ac.latestConfirmed).getD (Q.trace.state y n).fg.F) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hmono := hrun.time_mono
  have hac' := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac'.localRun.coherent
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  obtain ⟨-, hz0, hzd, c₀, hsnap⟩ := final_cutZ_snapshot Q
  have hΔ := Q.params.toParams.hΔ
  have hjt := hle j hjn
  have hj0 := hrun.time_nonneg j
  have ht0 : 0 ≤ t := hj0.trans hjt
  have honest : ∀ m, Q.trace.time m ≤ t →
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time m) :=
    fun m hm h => hyt (Q.run.2.faultyAt_mono hm h)
  have hyj := honest j hjt
  have hjtime : Q.trace.time j = Q.params.ts u + 6 * Q.params.Δ := hup.2.2.1
  have hjts : Q.params.ts u ≤ Q.trace.time j := by rw [hjtime]; linarith
  have hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline := hjtime ▸ hjt.trans htb
  have ha0 : 0 ≤ a := by
    obtain ⟨_, k, _, _, _, _, hk⟩ := hreset.1
    exact hk ▸ hrun.time_nonneg k
  have hab : a ≤ Q.deadline := by
    linarith [(add_delta_le_drainTime Q.params ha0).trans hR]
  have hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a := fun D hD => by
    rcases hcover with hq | hc
    · linarith [hq D hD]
    · linarith [hc.drain_le D hD, Healing.lt_drainTime (sp := Q.params) ha0]
  have hfloor := final_reset_slot_floor Q hreset hab hqa
  have hzt : Healing.cutZ Q.params.toParams Q.gst ≤ t := by
    have hca := Generic.selected_cutZ_lt_reset_of_geometry G src hrun hz0 hzd hsnap hreset hab
    change Healing.cutZ Q.params.toParams Q.gst < a at hca
    linarith [(add_delta_le_drainTime Q.params ha0).trans hR]
  have cmp := fun {C D : Blk Q.params} {l l' : Nat} =>
    final_healed_compatible_of_cover (B := C) (C := D) (s := l) (u := l') Q hz0 hzd hsnap
      hreset hab hqa hfloor hcover
  have hBm := final_post_drain_healed_update Q hreset hcover hR hgu hTb hBs ho hta hdes hz hyj hup
  obtain ⟨hBt, -, -, -, -, hlc⟩ :=
    final_post_drain_update_selection Q hreset hcover hR hgu hTb hBs ho hta hdes hz hyj hup
  obtain ⟨hΦ, hΦU⟩ := AC.frameIn_of_callAt (hac'.upTo hj0).localRun hyj
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hup.1⟩)
  have hbase := Generic.selected_effective_record_after_ac_call_at hrun hyj hup.1 (O := B) (by
    rw [hlc]
    exact (Obligations.effective_record_update_slot_growth hΦ hBt).1.mono hΦU)
  refine Generic.selected_effective_record_of_interval_at G hU ht0 htb hle hyt hjn ?_ hbase
  refine Generic.selected_effective_record_interval_of_candidates_at src hrun hac'.localRun ht0
    htb hle hyt (fun m h₁ h₂ D s CV hw => cmp hBm (final_healed_write_member Q hR
      (honest m (hle m h₂)) ((hle m h₂).trans htb) hw
      (write_label_ge Q (hrun.time_nonneg m) (hjts.trans (hmono (by omega))) hw))) ?_
  intro m h₁ h₂
  have hpre : ∀ k < m + 1, Q.trace.time k ≤ t := fun k hk => hle k (by omega)
  have hBj : B ∈ (Q.trace.state y j).fg.tree := by
    have h := hBt
    rw [src.frame y j ell hyj (hjt.trans htb) (Compose.projAC_callAt.mp hup.1)] at h
    exact h.1
  rcases final_healed_floor Q hreset hab ht0 htb hzt hpre hyt with hg | ⟨D, l, hD, hFD⟩
  · left
    have hgen := G.genesis y (m + 1) t ht0 htb hpre hyt
    have hFg : (Q.trace.state y (m + 1)).fg.F = Q.params.toParams.genesisBlock
        (goldilocksNode Q.params).genesisPayload :=
      hU.1 ⟨y, m + 1, t, ht0, hpre, hyt, (G.frameOK y (m + 1) t ht0 htb hpre hyt).rooted.1.1⟩
        ⟨y, m + 1, t, ht0, hpre, hyt, hgen.1⟩ hg
    rw [hFg]
    exact (Compose.Growing.SleepyKernel.genesis_anc_at G ht0 htb
      (fun k hk => hle k (by omega)) hyt hBj).2
  · rcases cmp hD hBm with hDB | hBD
    · exact Or.inl (hFD.trans hDB)
    · exact Anc.total hU hFD hBD

end Consensus.Goldilocks.Dynasty.FinalProgress
end
