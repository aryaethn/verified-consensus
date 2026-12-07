module
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Batch
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Later
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.SelectedReadCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.LockVeto
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.LiftFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.Adopt
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.OutageArmingSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Batch
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Record
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Later
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Groups
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Saved
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Confirmation
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Outage arming under growing faults: Lemma P at an update

`update_result_extends_origin_at` (**Lemma P**): an update of slot `s` by a node honest at its
cut `c`, whose slot's votes are delivered by `t_s + 2Δ ≤ b`, has a result extending an origin
within `b` of an earlier label, held in its frame when `Σ.F ⪯ C`, with a supporter honest at the
update in its pool. The count is charged at the update's cut, inside the slot-`s` committee `K`
(`hKB`): its members still honest at `t_c`, awake and joined at `t_s + Δ`, outnumber its members
compromised by `t_c` (`FaultBoundK`), and each of them is delivered to the update (the static
delivery, lifted to the prefix through `t_c`). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)} {labels : RunTrace.EventLabels (goldilocksNode sp)}

/-- **Lemma P at an update cut**, on any execution law with a tick calendar: an update of slot
`s > σ` by a node honest at its cut `c`, whose slot's votes are delivered by `t_s + 2Δ ≤ b` (the
update itself may be after `b`), with the
slot count charged at `t_c`, has a result `D` extending an origin `C` within `b` of label `σ`,
held in its frame when `Σ.F ⪯ C`, and a supporter of `D` honest at its cast and at `t_c` in its
pool. -/
theorem update_result_extends_origin_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {ΔF b : Time} (hinv : SleepyInvariantUpTo tr H b) (hsync : SleepyServiceBefore tr H ΔF b)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {σ : Nat} (hC : OriginWithin tr H C σ b)
    {y : Fin sp.n} {c s : Nat} (hy : y ∈ H (tr.time c))
    {ℓ : ACLabel (goldilocksNode sp)} (hσs : σ < s) (hu : AC.UpdateAt tr.projAC y c s ℓ)
    (hsb : sp.ts s + 2 * sp.Δ ≤ b)
    (hfb : AC.FaultBoundK K s tr.projAC (H (tr.time c)) (sp.ts s + sp.Δ))
    (hFC : Anc (tr.HonestBlocksAt H) (tr.state y c).fg.F C) :
    C ∈ ℓ.frame.tree ∧ ∃ D, AC.getConfirmation sp (tr.state y c).ac ℓ.frame s = some D ∧
      ℓ.frame.Anc C D ∧ ∃ x j e, HVoteAt tr H x j e ∧ x ∈ H (tr.time c) ∧ e.msg.slot = s ∧
        e.msg ∈ (tr.state y c).ac.pool s ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg D := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hd := run.time_nonneg c
  have hm := run.time_mono
  have ht : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
  set d := tr.time c with hdef
  set Hv := {x | x ∈ H d ∧ ∃ j e, HVoteAt tr H x j e ∧ e.msg.slot = s}
  have hcount : (K.committee s ∩ (H d)ᶜ).ncard < Hv.ncard := by
    refine lt_of_lt_of_le hfb (Set.ncard_le_ncard ?_)
    rintro x ⟨hxK, hx, hw', hj'⟩
    have hxs : x ∈ H (sp.ts s + sp.Δ) := run.antitone (by rw [ht]; linarith) hx
    obtain ⟨j, e, hv, hs, -⟩ := SleepyKernel.vote_of_awake_joined_at run calendar acRun hxs
      (mayVote_of_committee hKB.hGate (ts_add_delta_nonneg _) hxs hxK) hw'
      ((projAC_joinedAt_iff run.time_nonneg x _).mpr hj')
    exact ⟨hx, j, e, hv, hs⟩
  have hvb : ∀ x j e, HVoteAt tr H x j e → e.msg.slot = s → tr.time j ≤ sp.ts s + sp.Δ := by
    rintro x j e hv hs
    obtain ⟨hx, ℓx, hc, he⟩ := hVoteAt_iff.1 hv
    have h := (SleepyKernel.cast_head_fcRoot_at run acRun hx ⟨hc, he⟩).2
    rwa [hs] at h
  obtain ⟨hΦ, hHB⟩ := SleepyKernel.frameIn_at run acRun hy hu.1
  have hfr := SleepyKernel.frame_of_projAC_at run hy hu.1
  have hFeq : ℓ.frame.F = (tr.state y c).fg.F := by rw [hfr]; rfl
  have hts0 : (0 : Time) ≤ sp.ts s := by simp only [ACParams.ts]; positivity
  -- every slot-`s` vote of a node honest at `t_c` is held and resolved at the update
  have hbatch : ∀ x ∈ H d, ∀ j e, HVoteAt tr H x j e → e.msg.slot = s →
      ∃ Hd ∈ ℓ.frame.tree, Hd.root = e.msg.head ∧ Anc (tr.HonestBlocksAt H) C Hd ∧
        e.msg ∈ (tr.projAC.state y c).pool s ∧
        AC.resolutionTime (tr.projAC.state y c) ℓ.frame e.msg <
          AC.ETime.of (sp.ts s + 2 * sp.Δ) := by
    intro x hx j e hv hes
    obtain ⟨Hd, hHdU, hHdr, hCHd⟩ := hinv.vote_extends C σ hC x j e hv
      (by have := hvb x j e hv hes; linarith) (by omega)
    have h := SleepyKernel.honest_vote_at_update_by run acRun (hsync.toFrom_with run) hy hu hsb
      hts0 (by simp only [add_zero]; linarith) hHdU (by rw [hFeq]; exact hFC.trans hCHd) hv hx hes
      hHdr.symm
    exact ⟨Hd, h.1, hHdr, hCHd, h.2.1, h.2.2⟩
  -- `C` is in the frame, above `Σ.F`
  have hCt : C ∈ ℓ.frame.tree := by
    obtain ⟨x, hx, j, e, hv, hes⟩ := Set.nonempty_of_ncard_ne_zero
      (Nat.zero_lt_of_lt hcount).ne'
    obtain ⟨Hd, hHdt, -, hCHd, -⟩ := hbatch x hx j e hv hes
    exact AC.frame_mem_of_between sp hU hΦ hHB hHdt hCHd (hFeq ▸ hFC)
  rw [← SleepyKernel.projAC_state_at run hy]
  set A := tr.projAC.state y c
  set V : AC.View sp.n := ⟨{v | v ∈ A.pool s}, {v | v ∈ A.pool s ∧
    AC.resolutionTime A ℓ.frame v < AC.ETime.of (sp.ts s + 2 * sp.Δ)}⟩
  have hsupp : Hv ⊆ AC.supporters ℓ.frame V s C := by
    rintro x ⟨hx, j, e, hv, hs⟩
    obtain ⟨Hd, hHdt, hHdr, hCHd, hvp, hres⟩ := hbatch x hx j e hv hs
    obtain ⟨hxj, ℓx, hcx, hex⟩ := hVoteAt_iff.1 hv
    have hval := (SleepyKernel.castAt_spec_at run acRun hxj ⟨hcx, hex⟩).1
    exact ⟨honest_pool_not_equivocator_of_acRun acRun hd hy (fun _ hk => hm hk.le) s hx,
      e.msg, ⟨hvp, hres⟩, hval, by exact_mod_cast hs, Hd, hHdt, hHdr,
      ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hHB hCt hCHd hHdt⟩
  have hPK : ∀ v ∈ A.pool s, v.val ∈ K.committee s :=
    hKB.hP.1 d y hy c (fun k hk => hm hk.le) s
  have hvot : AC.voters {v | v ∈ A.pool s} ⊆ Hv ∪ (K.committee s ∩ (H d)ᶜ) := by
    rintro w ⟨v, hv, rfl⟩
    by_cases hw : v.val ∈ H d
    · obtain ⟨j, -, e, he, rfl⟩ := SleepyKernel.pool_vote_at run acRun hy hv hw
      exact Or.inl ⟨hw, j, e, he, SleepyKernel.state_pool_slot_at run acRun hy s _ hv⟩
    · exact Or.inr ⟨hPK v hv, hw⟩
  have hHvv : Hv ⊆ AC.voters {v | v ∈ A.pool s} := by
    rintro x ⟨hx, j, e, hv, hs⟩
    obtain ⟨-, -, -, -, hvp, -⟩ := hbatch x hx j e hv hs
    obtain ⟨hxj, ℓx, hcx, hex⟩ := hVoteAt_iff.1 hv
    exact ⟨e.msg, hvp, (SleepyKernel.castAt_spec_at run acRun hxj ⟨hcx, hex⟩).1⟩
  have hmaj : (AC.voters {v | v ∈ A.pool s}).ncard <
      2 * AC.confirmationScore sp A ℓ.frame s C := majority_of_voter_cover hvot hsupp hcount
  obtain ⟨D, hD, hCD, hDmaj⟩ := getConfirmation_extends_of_majority hΦ hCt
    (hΦ.rooted.2 C hCt) hmaj
  change _ < 2 * (AC.supporters ℓ.frame V s D).ncard at hDmaj
  refine ⟨hCt, D, hD, hCD, ?_⟩
  -- a supporter of `D` honest at `t_c`
  by_contra hno
  have hSpF : AC.supporters ℓ.frame V s D ⊆ K.committee s ∩ (H d)ᶜ := by
    rintro i ⟨-, v, ⟨hvp, -⟩, hvi, hvs, R, hR, hRr, hDR⟩
    refine ⟨hvi ▸ hPK v hvp, fun hi => ?_⟩
    obtain ⟨j, -, e, he, rfl⟩ := SleepyKernel.pool_vote_at run acRun hy hvp (hvi ▸ hi)
    exact hno ⟨_, j, e, he, hvi ▸ hi, by exact_mod_cast hvs, hvp, R, hHB hR, hRr, hDR.mono hHB⟩
  have hSpv : AC.supporters ℓ.frame V s D ⊆ AC.voters {v | v ∈ A.pool s} := by
    rintro i ⟨-, v, ⟨hvp, -⟩, hvi, -⟩
    exact ⟨v, hvp, hvi⟩
  have hdisj : Disjoint Hv (AC.supporters ℓ.frame V s D) :=
    Set.disjoint_left.2 fun x hx hx' => (hSpF hx').2 hx.1
  have h1 := Set.ncard_le_ncard (Set.union_subset hHvv hSpv) (Set.toFinite _)
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)] at h1
  have h2 := Set.ncard_le_ncard hSpF (Set.toFinite _)
  omega

/-- **Lemma P at an update cut** (`update_result_extends_origin_with` on a stock run): an update of
slot `s > σ` by a node honest at its cut `c`, whose slot's votes are delivered by `t_s + 2Δ ≤ b`
(the update itself may be after `b`), with the
slot count charged at `t_c`, has a result `D` extending an origin `C` within `b` of label `σ`,
held in its frame when `Σ.F ⪯ C`, and a supporter of `D` honest at its cast and at `t_c` in its
pool. -/
theorem update_result_extends_origin_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {ΔF b : Time} (hinv : SleepyInvariantUpTo tr H b) (hsync : SleepyServiceBefore tr H ΔF b)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {σ : Nat} (hC : OriginWithin tr H C σ b)
    {y : Fin sp.n} {c s : Nat} (hy : y ∈ H (tr.time c))
    {ℓ : ACLabel (goldilocksNode sp)} (hσs : σ < s) (hu : AC.UpdateAt tr.projAC y c s ℓ)
    (hsb : sp.ts s + 2 * sp.Δ ≤ b)
    (hfb : AC.FaultBoundK K s tr.projAC (H (tr.time c)) (sp.ts s + sp.Δ))
    (hFC : Anc (tr.HonestBlocksAt H) (tr.state y c).fg.F C) :
    C ∈ ℓ.frame.tree ∧ ∃ D, AC.getConfirmation sp (tr.state y c).ac ℓ.frame s = some D ∧
      ℓ.frame.Anc C D ∧ ∃ x j e, HVoteAt tr H x j e ∧ x ∈ H (tr.time c) ∧ e.msg.slot = s ∧
        e.msg ∈ (tr.state y c).ac.pool s ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg D :=
  update_result_extends_origin_with hrun stock_tickCalendar (goldilocks_ac_projection_from hrun hnc)
    (honestBlocksAt_coherent hrun hnc) hKB hinv hsync hC hy hσs hu hsb hfb hFC

/-- An origin within `b` descends from genesis inside the blocks held while honest, from store
geometry through `hor ≥ b`. -/
private theorem origin_genesis_anc_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {b hor : Time} (store : Generic.HeldStoreGeometry hor tr H) (hbh : b ≤ hor)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {σ : Nat} (hC : OriginWithin tr H C σ b) :
    sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈ tr.HonestBlocksAt H ∧
      Anc (tr.HonestBlocksAt H) (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) C :=
      by
  obtain ⟨x, k, CV, hx, hkb, hO⟩ := originWithin_iff.1 hC
  have hCm : C ∈ (tr.state x k).fg.tree := by
    rcases hO with h | h
    · obtain ⟨ℓ, hc, hCt⟩ := SleepyKernel.resultAt_mem_frame h
      rw [SleepyKernel.frame_of_projAC_at run hx hc] at hCt
      exact hCt.1
    · obtain ⟨ℓ, A, hpt, -, hsel, -⟩ := h
      have hCt := AC.optimisticSelect_mem_tree hsel
      rw [SleepyKernel.frame_of_projAC_at run hx hpt.1] at hCt
      exact hCt.1
  exact SleepyKernel.genesis_anc_at store (run.time_nonneg k) (hkb.trans hbh)
    (fun _ hq => run.time_mono hq.le) hx hCm

/-- **P≤ at an update cut**, on any execution law with a tick calendar: an update within `b` of a
node honest at it has root cover, or Lemma P's frame conclusion. -/
theorem update_result_or_root_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) {hor : Time} (store : Generic.HeldStoreGeometry hor tr H)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {ΔF b : Time} (hbh : b ≤ hor) (hinv : SleepyInvariantUpTo tr H b) (hsync : SleepyServiceBefore
    tr H ΔF b)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {σ : Nat} (hC : OriginWithin tr H C σ b)
    (hCU : C ∈ tr.HonestBlocksAt H) {y : Fin sp.n} {c s : Nat} (hy : y ∈ H (tr.time c))
    {ℓ : ACLabel (goldilocksNode sp)} (hσs : σ < s) (hu : AC.UpdateAt tr.projAC y c s ℓ)
    (hcb : tr.time c ≤ b)
    (hfb : AC.FaultBoundK K s tr.projAC (H (tr.time c)) (sp.ts s + sp.Δ)) :
    Anc (tr.HonestBlocksAt H) C (tr.state y c).fg.F ∨
      (Anc (tr.HonestBlocksAt H) (tr.state y c).fg.F C ∧ C ∈ ℓ.frame.tree ∧
        ∃ D, AC.getConfirmation sp (tr.state y c).ac ℓ.frame s = some D ∧ ℓ.frame.Anc C D) := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hfr := SleepyKernel.frame_of_projAC_at run hy hu.1
  obtain ⟨hΦ, hHB⟩ := SleepyKernel.frameIn_at run acRun hy hu.1
  have hFt : (tr.state y c).fg.F ∈ (tr.state y c).fg.tree := by
    have h := hΦ.rooted.1
    rw [hfr] at h
    exact h.1
  have hi : ∀ k < c, tr.time k ≤ tr.time c := fun k hk => run.time_mono hk.le
  have hgF := SleepyKernel.genesis_anc_at store (run.time_nonneg c) (hcb.trans hbh) hi hy hFt
  have hgC := origin_genesis_anc_with run store hbh hC
  rcases SleepyKernel.chain_compatible hU hinv.origins_compatible hCU
      (SleepyKernel.mem_honestBlocksAt run hy hFt) hgC.1 hgC.2 hgF.2 (Or.inr ⟨C, σ, hC, .refl⟩)
      (onOriginChainWithin_iff.1
        (hinv.caches y c (tr.time c) (run.time_nonneg c) hi hcb hy).1) with hCF | hFC
  · exact Or.inl hCF
  have ht : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
  obtain ⟨hCt, D, hD, hCD, -⟩ := update_result_extends_origin_with run calendar acRun hU hKB hinv
    hsync hC hy hσs hu (by linarith) hfb hFC
  exact Or.inr ⟨hFC, hCt, D, hD, hCD⟩

/-- **P≤ at an update cut** (`update_result_or_root_with` on a stock run): an update within `b` of
a node honest at it has root cover, or Lemma P's frame conclusion. -/
theorem update_result_or_root_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {ΔF b : Time} (hinv : SleepyInvariantUpTo tr H b) (hsync : SleepyServiceBefore tr H ΔF b)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {σ : Nat} (hC : OriginWithin tr H C σ b)
    (hCU : C ∈ tr.HonestBlocksAt H) {y : Fin sp.n} {c s : Nat} (hy : y ∈ H (tr.time c))
    {ℓ : ACLabel (goldilocksNode sp)} (hσs : σ < s) (hu : AC.UpdateAt tr.projAC y c s ℓ)
    (hcb : tr.time c ≤ b)
    (hfb : AC.FaultBoundK K s tr.projAC (H (tr.time c)) (sp.ts s + sp.Δ)) :
    Anc (tr.HonestBlocksAt H) C (tr.state y c).fg.F ∨
      (Anc (tr.HonestBlocksAt H) (tr.state y c).fg.F C ∧ C ∈ ℓ.frame.tree ∧
        ∃ D, AC.getConfirmation sp (tr.state y c).ac ℓ.frame s = some D ∧ ℓ.frame.Anc C D) :=
  update_result_or_root_with hrun stock_tickCalendar (goldilocks_ac_projection_from hrun hnc)
    (honestBlocksAt_coherent hrun hnc) (SleepyKernel.stock_geometry hrun hnc b) hKB le_rfl hinv
    hsync hC hCU hy
    hσs hu hcb hfb

/-- **The saved attestations** at an update of slot `s ≥ k` by a node honest at its cut `c`, on
any execution law with store geometry through `t_c` (`saved_rows_above_of_acRun` on the AC run of
the prefix through `t_c`, in the historical block universe). -/
theorem saved_rows_above_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {hor : Time} (store : Generic.HeldStoreGeometry hor tr H)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {c s : Nat} (hy : y ∈ H (tr.time c))
    {ℓ : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC y c s ℓ) (hch : tr.time c ≤ hor)
    (hks : sp.k ≤ s)
    (hFC : Anc (tr.HonestBlocksAt H) (tr.state y c).fg.F C)
    (hCt : C ∈ (tr.state y c).fg.tree)
    (hnr : ∀ k ≤ c, tr.RestartAt y k → tr.time k ≤ sp.ts ((s : Int) - sp.k + 1))
    (hex : ∀ q : Nat, (s : Int) - sp.k < q → q < s →
      ∃ k < c, ∃ ℓ', AC.UpdateAt tr.projAC y k q ℓ')
    (hrow : ∀ q : Nat, (s : Int) - sp.k < q → q < s → ∀ k < c, ∀ ℓ',
      AC.UpdateAt tr.projAC y k q ℓ' → ∃ R, AC.getConfirmation sp (tr.state y k).ac
        ℓ'.frame q = some R ∧ Anc (tr.HonestBlocksAt H) C R) :
    ∀ j : Int, (s : Int) - sp.k < j → j < s → ∃ S ∈ ℓ.frame.tree,
      (tr.state y c).ac.saved j = some S.root ∧ ℓ.frame.Anc C S := by
  have hd := run.time_nonneg c
  have hm := run.time_mono
  have hi : ∀ k < c, tr.time k ≤ tr.time c := fun _ hk => hm hk.le
  refine saved_rows_above_of_acRun (tr := tr) (acRun.upTo hd) hy (fun i hic => ?_)
    (fun k hk q ℓ' hu' => ?_) (store.tree_mono y c _ hd hch hi hy)
    (fun _ h => ⟨y, c, tr.time c, hd, hi, hy, h⟩) (store.frameOK y c _ hd hch hi hy)
    (store.lift_anc y c _ hd hch hi hy) ((AC.upTo_updateAt hm).mpr ⟨le_rfl, hu⟩) hks hFC hCt
    (fun k hk hrk => hnr k hk ((ACTrace.upTo_restartAt.mp hrk).2.elim fun ℓr ⟨hcr, hrr⟩ =>
      ⟨ℓr, projAC_callAt.1 hcr, hrr⟩)) (fun q hq₁ hq₂ => ?_) (fun q hq₁ hq₂ k hk ℓ' hu' => ?_)
  · rw [Trace.upTo_state tr.projAC y (fun k hk => hm (by omega))]
    exact SleepyKernel.projAC_state_at run (run.antitone (hm hic) hy)
  · obtain ⟨hkd, hu'⟩ := (AC.upTo_updateAt hm).mp hu'
    exact SleepyKernel.frame_of_projAC_at run (run.antitone hkd hy) hu'.1
  · obtain ⟨k, hk, ℓ', hu'⟩ := hex q hq₁ hq₂
    exact ⟨k, hk, ℓ', (AC.upTo_updateAt hm).mpr ⟨hm hk.le, hu'⟩⟩
  · exact hrow q hq₁ hq₂ k hk ℓ' ((AC.upTo_updateAt hm).mp hu').2

/-- **The saved attestations** at an update of slot `s ≥ k` by a node honest at its cut `c`
(lifted to the prefix through `t_c`). -/
theorem saved_rows_above_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {c s : Nat} (hy : y ∈ H (tr.time c))
    {ℓ : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC y c s ℓ) (hks : sp.k ≤ s)
    (hFC : Anc (tr.HonestBlocksAt H) (tr.state y c).fg.F C)
    (hCt : C ∈ (tr.state y c).fg.tree)
    (hnr : ∀ k ≤ c, tr.RestartAt y k → tr.time k ≤ sp.ts ((s : Int) - sp.k + 1))
    (hex : ∀ q : Nat, (s : Int) - sp.k < q → q < s →
      ∃ k < c, ∃ ℓ', AC.UpdateAt tr.projAC y k q ℓ')
    (hrow : ∀ q : Nat, (s : Int) - sp.k < q → q < s → ∀ k < c, ∀ ℓ',
      AC.UpdateAt tr.projAC y k q ℓ' → ∃ R, AC.getConfirmation sp (tr.state y k).ac
        ℓ'.frame q = some R ∧ Anc (tr.HonestBlocksAt H) C R) :
    ∀ j : Int, (s : Int) - sp.k < j → j < s → ∃ S ∈ ℓ.frame.tree,
      (tr.state y c).ac.saved j = some S.root ∧ ℓ.frame.Anc C S :=
  saved_rows_above_with hrun (goldilocks_ac_projection_from hrun hnc)
    (SleepyKernel.stock_geometry hrun hnc (tr.time c)) hy hu le_rfl hks hFC hCt hnr hex hrow

/-- **An own optimistic selection is compatible with a later result of the same label**, at
cuts of a node honest at the result, on any execution law (the AC run of the prefix through the
result's time, in the historical block universe). -/
theorem own_optimistic_compatible_result_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini) {K : AC.CommitteeDict
    sp.n} (hKB : CommitteeFacts tr H K)
    {y : Fin sp.n} {k c s : Nat} (hy : y ∈ H (tr.time c))
    {B' D : AC.Blk sp.n (List (FG.Att sp.n))} {CV CV' : Set (AC.Vote sp.n)}
    (hO : AC.OptimisticLockAt tr.projAC y k s B' CV) (hR : AC.ResultAt tr.projAC y c s D CV')
    (hkc : k < c) (hnr : ∀ r, k < r → r ≤ c → ¬ tr.RestartAt y r) :
    Compatible (tr.HonestBlocksAt H) B' D := by
  have hd := run.time_nonneg c
  have hm := run.time_mono
  exact own_optimistic_compatible_result_of_acRun (acRun.upTo hd)
    (AC.CommitteePAt.upTo hm run.antitone hKB.hP _) hKB.hsize hy
    ((AC.upTo_optimisticLockAt hm).mpr ⟨hm hkc.le, hO⟩) ((AC.upTo_resultAt hm).mpr ⟨le_rfl, hR⟩)
    hkc (fun r h₁ h₂ hrr => hnr r h₁ h₂
      ((ACTrace.upTo_restartAt.mp hrr).2.elim fun ℓr ⟨hcr, hrr⟩ => ⟨ℓr, projAC_callAt.1 hcr, hrr⟩))

/-- **An own optimistic selection is compatible with a later result of the same label**, at
cuts of a node honest at the result (lifted to the prefix through the result's time). -/
theorem own_optimistic_compatible_result_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {y : Fin sp.n} {k c s : Nat} (hy : y ∈ H (tr.time c))
    {B' D : AC.Blk sp.n (List (FG.Att sp.n))} {CV CV' : Set (AC.Vote sp.n)}
    (hO : AC.OptimisticLockAt tr.projAC y k s B' CV) (hR : AC.ResultAt tr.projAC y c s D CV')
    (hkc : k < c) (hnr : ∀ r, k < r → r ≤ c → ¬ tr.RestartAt y r) :
    Compatible (tr.HonestBlocksAt H) B' D :=
  own_optimistic_compatible_result_with hrun (goldilocks_ac_projection_from hrun hnc) hKB hy hO hR
    hkc hnr

/-- **The veto analysis at the cover gate**, on any execution law, at the first update of slot `s`
by a node honest at its cut `c`, with a result `D ⪰ C` supported by a pool vote of a node honest at
its cast and at
`t_c`: every live block that vetoes `D` is that of a stored lock of slot `s + 1` and extends `C`.
The opponents `Opp` contain the validators compromised by `t_c`; the optimistic voters of a
slot-`(s + 1)` selection are classified at `t_c` (a voter honest then has a genuine vote). -/
theorem cover_gate_veto_above_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {b : Time} (hinv : SleepyInvariantUpTo tr H b)
    {C D : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {c s : Nat} (hy : y ∈ H (tr.time c))
    {ℓ : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC y c s ℓ)
    (hfirst : ∀ k < c, ∀ ℓ', ¬ AC.UpdateAt tr.projAC y k s ℓ')
    (hD : AC.getConfirmation sp (tr.state y c).ac ℓ.frame s = some D) (hCD : ℓ.frame.Anc C D)
    (hsupp : ∃ x j e, HVoteAt tr H x j e ∧ x ∈ H (tr.time c) ∧ e.msg.slot = s ∧
      e.msg ∈ (tr.state y c).ac.pool s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg D)
    (hsb : sp.ts s + 2 * sp.Δ ≤ b)
    (hnr : ∀ r ≤ c, tr.RestartAt y r → tr.time r < sp.ts s)
    (Hold Opp : Set (Fin sp.n)) (hF : (H (tr.time c))ᶜ ⊆ Opp)
    (hopp : 2 * (K.committee (s + 1) ∩ Opp).ncard < sp.committeeSize)
    (hcast : ∀ x j e, HVoteAt tr H x j e → x ∈ H (tr.time c) → e.msg.slot = s + 1 → j < c →
      x ∈ Hold ∨ x ∈ Opp)
    (hN : ∀ x ∈ Hold, ∀ j e, HVoteAt tr H x j e → e.msg.slot = s + 1 → j < c →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg C) :
    ∀ V ∈ AC.liveLockBlocks sp (tr.state y c).ac.locks ℓ.frame (tr.time c),
      ¬ Compatible ℓ.frame.tree D V →
        (∃ l ∈ (tr.state y c).ac.locks, l.slot = s + 1 ∧
          ∃ B₀ ∈ ℓ.frame.tree, B₀.root = l.block ∧ V = ℓ.frame.viableAncestor B₀) ∧
        ℓ.frame.Anc C V := by
  have hΔ := sp.toParams.hΔ
  have hd := run.time_nonneg c
  have hm := run.time_mono
  have hacr := acRun.upTo hd
  obtain ⟨hΦ, hHB⟩ := SleepyKernel.frameIn_at run acRun hy hu.1
  have hDt : D ∈ ℓ.frame.tree := (AC.deepest_mem hD).1.1
  have hCt : C ∈ ℓ.frame.tree := AC.mem_of_anc hCD hDt
  have hCD' := hCD.mono hHB
  have htc : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
  intro V hV hconf
  obtain ⟨l, hl, B₀, hB₀, hB₀r, -, rfl⟩ := AC.mem_liveLockBlocks hΦ hV
  obtain ⟨hVt, hVB⟩ := AC.viableAncestor_anc hΦ hB₀
  have hVB' := hVB.mono hHB
  have hnoU : ¬ Compatible (tr.HonestBlocksAt H) D (ℓ.frame.viableAncestor B₀) := by
    rintro (h | h)
    · exact hconf (Or.inl (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hHB hDt h hVt))
    · exact hconf (Or.inr (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hHB hVt h hDt))
  have hO : ∀ O, Anc (tr.HonestBlocksAt H) B₀ O → Compatible (tr.HonestBlocksAt H) O D →
      False := by
    intro O hBO h
    apply hnoU
    rcases h with h | h
    · exact Or.inr (hVB'.trans (hBO.trans h))
    · exact AC.anc_total hU h (hVB'.trans hBO)
  obtain ⟨L, hL, hLr, O, hLO, k', hk', CV, hO'⟩ :=
    AC.lock_below_origin hacr.localRun hacr.vstart hy c l
      (by rw [Trace.upTo_state tr.projAC y (fun _ hk => hm hk.le),
          SleepyKernel.projAC_state_at run hy]; exact hl)
  obtain rfl : B₀ = L := (hU.1 hL (hHB hB₀) (hLr.trans hB₀r.symm)).symm
  have hLO' := hLO
  have hk'c := hm hk'.le
  have hyk' : y ∈ H (tr.time k') := run.antitone hk'c hy
  replace hO' : AC.ResultAt tr.projAC y k' l.slot O CV ∨
      AC.OptimisticLockAt tr.projAC y k' l.slot O CV :=
    hO'.imp (fun h => ((AC.upTo_resultAt hm).mp h).2)
      (fun h => ((AC.upTo_optimisticLockAt hm).mp h).2)
  -- an origin within `b` of a label below `s` is compatible with `D` (its supporter)
  have hearly : ∀ σ', σ' < s → OriginWithin tr H O σ' b →
      Compatible (tr.HonestBlocksAt H) O D := by
    intro σ' hσ' hOw
    obtain ⟨x, j, e, hv, -, hes, -, Hd', hHd', hHd'r, hDHd'⟩ := hsupp
    obtain ⟨hxj, ℓx, hcx, hex⟩ := hVoteAt_iff.1 hv
    have hvt := (SleepyKernel.cast_head_fcRoot_at run acRun hxj ⟨hcx, hex⟩).2
    rw [hes] at hvt
    obtain ⟨Hd, hHd, hHdr, hOHd⟩ := hinv.vote_extends O σ' hOw x j e hv
      (by linarith) (by omega)
    obtain rfl : Hd = Hd' := hU.1 hHd hHd' (hHdr.trans hHd'r.symm)
    exact AC.anc_total hU hOHd hDHd'
  rcases lt_trichotomy l.slot s with hls | hls | hls
  · -- (a) a label below `s`: an origin within `b`
    exfalso
    have hts := (AC.ts_le_iff sp).2 (show (l.slot : Int) + 1 ≤ s by omega)
    refine hO O hLO' (hearly l.slot hls (originWithin_iff.2 ⟨y, k', CV, hyk', ?_, hO'⟩))
    rcases hO' with ⟨ℓ', hu', -⟩ | hopt
    · have ht : tr.time k' = sp.ts l.slot + 6 * sp.Δ := hu'.2.2.1
      simp only [ACParams.ts] at hts ht hsb ⊢
      linarith
    · have ht := (AC.optimisticLockAt_spec (acRun.upTo (run.time_nonneg k')) hyk'
        ((AC.upTo_optimisticLockAt hm).mpr ⟨le_rfl, hopt⟩) K
        ((AC.CommitteePAt.upTo hm run.antitone hKB.hP (tr.time k')).1 y hyk' (k' + 1))).1
      change tr.time k' < _ at ht
      simp only [ACParams.ts] at hts ht hsb ⊢
      linarith
  · -- (b) label `s`: the own optimistic selection, compatible with the result
    exfalso
    rcases hO' with ⟨ℓ', hu', -⟩ | hopt
    · exact hfirst k' hk' ℓ' (hls ▸ hu')
    · rw [hls] at hopt
      refine hO O hLO' (own_optimistic_compatible_result_with run acRun hKB hy hopt
        ⟨ℓ, hu, by rw [SleepyKernel.projAC_state_at run hy]; exact hD, rfl⟩ hk' ?_)
      intro r hr₁ hr₂ hrr
      have h1 := hnr r hr₂ hrr
      have h2 := hm hr₁.le
      obtain ⟨ℓo, Ao, -, hso, -⟩ := hopt
      have h3 := (AC.ts_le_iff_le_slot sp (run.time_nonneg k') s).2 (by
        have : sp.slot (tr.time k') = s := hso
        rw [this])
      linarith
  · -- (c) a later label: an own optimistic selection of slot `s + 1`
    have hsc : sp.slot (tr.time c) = s + 1 := by
      have h6 : tr.time c = sp.ts ((s + 1 : Nat) : Int) + 2 * sp.Δ := by
        rw [htc]; simp only [ACParams.ts]; push_cast; ring
      exact AC.slot_of_mem sp (s + 1) (by rw [h6]; linarith)
        (by rw [h6]; simp only [ACParams.ts]; push_cast; linarith)
    rcases hO' with ⟨ℓ', hu', -⟩ | hopt
    · exfalso
      have ht : tr.time k' = sp.ts l.slot + 6 * sp.Δ := hu'.2.2.1
      have := (AC.ts_le_iff sp).1 (show sp.ts l.slot ≤ sp.ts s by linarith)
      omega
    have hls' : l.slot = s + 1 := by
      obtain ⟨ℓo, Ao, -, hso, -⟩ := hopt
      have h1 := AC.slot_mono sp (run.time_nonneg k') hk'c
      have hso' : sp.slot (tr.time k') = l.slot := hso
      rw [hso', hsc] at h1
      omega
    -- the optimistic voters, classified at `t_c`
    obtain ⟨-, hcnt, ell, A, hp, -, hCV, hCVv, hCVK⟩ := AC.optimisticLockAt_spec hacr hy
      ((AC.upTo_optimisticLockAt hm).mpr ⟨hk'c, hopt⟩) K
      ((AC.CommitteePAt.upTo hm run.antitone hKB.hP (tr.time c)).1 y hy (k' + 1))
    obtain ⟨-, hpc⟩ := (Trace.upTo_callAt _).mp hp.1
    have hellU := (SleepyKernel.frameIn_at run acRun hyk' hpc).2
    obtain ⟨v, hvCV, hvH, hvHold⟩ : ∃ v ∈ CV, v.val ∈ H (tr.time c) ∧ v.val ∈ Hold := by
      by_contra hno
      push Not at hno
      have hsub' : AC.voters CV ⊆ K.committee (s + 1) ∩ Opp := by
        rintro i ⟨v, hv, rfl⟩
        refine ⟨hls' ▸ hCVK ⟨v, hv, rfl⟩, ?_⟩
        by_cases hvH : v.val ∈ H (tr.time c)
        · obtain ⟨a, ha, e', he', hev⟩ := hCVv v hv hvH
          obtain ⟨had, he'⟩ := AC.upTo_voteAt.mp he'
          rcases hcast _ a e' (hVoteAt_iff.2 ⟨run.antitone had (hev ▸ hvH), hev ▸ he'⟩)
            hvH (by rw [hev, (hCV v hv).2.1, hls']) (by omega) with h | h
          · exact absurd h (hno v hv hvH)
          · exact h
        · exact hF hvH
      have := Set.ncard_le_ncard hsub' (Set.toFinite _)
      omega
    obtain ⟨a, ha, e', he', hev⟩ := hCVv v hvCV hvH
    obtain ⟨had, he'⟩ := AC.upTo_voteAt.mp he'
    obtain ⟨Hd, hHd, hHdr, hCHd⟩ := hN v.val hvHold a e'
      (hVoteAt_iff.2 ⟨run.antitone had (hev ▸ hvH), hev ▸ he'⟩)
      (by rw [hev, (hCV v hvCV).2.1, hls']) (by omega)
    obtain ⟨-, -, R, hR, hRr, hOR⟩ := hCV v hvCV
    obtain rfl : R = Hd := hU.1 (hellU hR) hHd (hRr.trans (by rw [hHdr, hev]))
    rcases AC.anc_total hU (hOR.mono hellU) hCHd with hOC | hCO
    · exact (hO O hLO' (Or.inl (hOC.trans hCD'))).elim
    rcases AC.anc_total hU hCO (hVB'.trans hLO') with hCV' | hVC
    · exact ⟨⟨l, hl, hls', B₀, hB₀, hB₀r, rfl⟩,
        ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hHB hCt hCV' hVt⟩
    · exact (hnoU (Or.inr (hVC.trans hCD'))).elim

/-- **The veto analysis at the cover gate**, at the first update of slot `s` by a node honest at
its cut `c`, with a result `D ⪰ C` supported by a pool vote of a node honest at its cast and at
`t_c`: every live block that vetoes `D` is that of a stored lock of slot `s + 1` and extends `C`.
The opponents `Opp` contain the validators compromised by `t_c`; the optimistic voters of a
slot-`(s + 1)` selection are classified at `t_c` (a voter honest then has a genuine vote). -/
theorem cover_gate_veto_above_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {b : Time} (hinv : SleepyInvariantUpTo tr H b)
    {C D : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {c s : Nat} (hy : y ∈ H (tr.time c))
    {ℓ : ACLabel (goldilocksNode sp)} (hu : AC.UpdateAt tr.projAC y c s ℓ)
    (hfirst : ∀ k < c, ∀ ℓ', ¬ AC.UpdateAt tr.projAC y k s ℓ')
    (hD : AC.getConfirmation sp (tr.state y c).ac ℓ.frame s = some D) (hCD : ℓ.frame.Anc C D)
    (hsupp : ∃ x j e, HVoteAt tr H x j e ∧ x ∈ H (tr.time c) ∧ e.msg.slot = s ∧
      e.msg ∈ (tr.state y c).ac.pool s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg D)
    (hsb : sp.ts s + 2 * sp.Δ ≤ b)
    (hnr : ∀ r ≤ c, tr.RestartAt y r → tr.time r < sp.ts s)
    (Hold Opp : Set (Fin sp.n)) (hF : (H (tr.time c))ᶜ ⊆ Opp)
    (hopp : 2 * (K.committee (s + 1) ∩ Opp).ncard < sp.committeeSize)
    (hcast : ∀ x j e, HVoteAt tr H x j e → x ∈ H (tr.time c) → e.msg.slot = s + 1 → j < c →
      x ∈ Hold ∨ x ∈ Opp)
    (hN : ∀ x ∈ Hold, ∀ j e, HVoteAt tr H x j e → e.msg.slot = s + 1 → j < c →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg C) :
    ∀ V ∈ AC.liveLockBlocks sp (tr.state y c).ac.locks ℓ.frame (tr.time c),
      ¬ Compatible ℓ.frame.tree D V →
        (∃ l ∈ (tr.state y c).ac.locks, l.slot = s + 1 ∧
          ∃ B₀ ∈ ℓ.frame.tree, B₀.root = l.block ∧ V = ℓ.frame.viableAncestor B₀) ∧
        ℓ.frame.Anc C V :=
  cover_gate_veto_above_with hrun (goldilocks_ac_projection_from hrun hnc)
    (honestBlocksAt_coherent hrun hnc) hKB hinv hy hu hfirst hD hCD hsupp hsb hnr Hold Opp hF hopp
    hcast hN

/-! ### The armed updates of a holder -/

/-- (R1) Awake on `[a, z]` and honest at `z`: every restart up to `z` is at or before every
public `τ ∈ [a, z]`. -/
theorem restart_le_of_awakeOn_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {y : Fin sp.n}
    {a z τ : Time} (hy : y ∈ H z) (haw : ∀ u, a ≤ u → u ≤ z → tr.awake y u)
    (haτ : a ≤ τ) (hτz : τ ≤ z) (hτ0 : 0 ≤ τ) (hpub : sp.toParams.IsPublic τ)
    {k : Nat} (hk : tr.RestartAt y k) (hkz : tr.time k ≤ z) : tr.time k ≤ τ := by
  by_contra hgt
  push Not at hgt
  obtain ⟨u, -, huk, hs, hb⟩ := run.sleep_of_restart y k (run.antitone hkz hy) hk
  have hua : u < a := by
    by_contra hle
    exact hs (haw u (not_lt.1 hle) (by linarith))
  obtain ⟨j, x, fgDue, hj⟩ :=
    run.tick_of_awake y τ (run.antitone hτz hy) hτ0 hpub (haw τ haτ hτz)
  obtain ⟨hn, hjt, -, -, hl⟩ := hj.2.1 0 (List.length_pos_iff.2 hj.1)
  simp only [Nat.add_zero] at hn hjt hl
  have hjc : tr.IsCall y j := ⟨_, hn, hl⟩
  have hjk : j < k := by
    by_contra hkj
    have := run.time_mono (not_lt.1 hkj)
    linarith
  have := hb j hjk hjc
  linarith

/-- (R1) Awake on `[a, z]` and honest at `z`: every restart up to `z` is at or before every
public `τ ∈ [a, z]`. -/
theorem restart_le_of_awakeOn_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini) {y : Fin sp.n}
    {a z τ : Time} (hy : y ∈ H z) (haw : ∀ u, a ≤ u → u ≤ z → tr.awake y u)
    (haτ : a ≤ τ) (hτz : τ ≤ z) (hτ0 : 0 ≤ τ) (hpub : sp.toParams.IsPublic τ)
    {k : Nat} (hk : tr.RestartAt y k) (hkz : tr.time k ≤ z) : tr.time k ≤ τ :=
  restart_le_of_awakeOn_with hrun hy haw haτ hτz hτ0 hpub hk hkz

/-- **A validator honest, awake and joined at `t_s + 6Δ` runs the update of slot `s` there**, on
any execution law with a tick calendar: its tick at that public time has an AC tick call, joined. -/
theorem update_of_awake_joined_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {x : Fin sp.n} {s : Nat} (hx : x ∈ H (sp.ts s + 6 * sp.Δ))
    (hw : tr.awake x (sp.ts s + 6 * sp.Δ)) (hj : tr.JoinedAt x (sp.ts s + 6 * sp.Δ)) :
    ∃ k ℓ, AC.UpdateAt tr.projAC x k s ℓ := by
  have hΔ := sp.toParams.hΔ
  have hd : (0 : Time) ≤ sp.ts s + 6 * sp.Δ := by
    have : (0 : Time) ≤ sp.ts s := by simp only [ACParams.ts]; positivity
    linarith
  obtain ⟨j, hg⟩ := run.tick_of_awake x _ hx hd
    (show sp.toParams.IsPublic _ from Dvd.intro (4 * (s : Int) + 6)
      (by simp only [ACParams.ts]; ring)) hw
  obtain ⟨k, -, ell, hc, he, ht⟩ := Generic.selected_tick_ac_call calendar hg
  have hjp : AC.JoinedAt (tr.projAC.upTo (sp.ts s + 6 * sp.Δ)) x (sp.ts s + 6 * sp.Δ) :=
    fun r hr hrt => (projAC_joinedAt_iff run.time_nonneg x _).mp hj r
      (ACTrace.upTo_restartAt.mp hr).2 hrt
  have hjo := Generic.selected_joined_prestate (acRun.upTo hd) hx hjp k ht.le
  rw [Trace.upTo_state tr.projAC x (fun q hq => (run.time_mono hq.le).trans ht.le)] at hjo
  exact ⟨k, ell, hc, he, ht, by change AC.joined sp _ (tr.time k); rw [ht]; exact hjo⟩

/-- A node awake on `[a, z]` and honest at `z`, with `a ≤ t_r`, runs the update of every slot
`q ≥ r` whose update is by `z`, given the update of an honest, awake, joined node. -/
theorem update_of_awakeOn_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hupd : ∀ x (s : Nat), x ∈ H (sp.ts s + 6 * sp.Δ) → tr.awake x (sp.ts s + 6 * sp.Δ) →
      tr.JoinedAt x (sp.ts s + 6 * sp.Δ) → ∃ k ℓ, AC.UpdateAt tr.projAC x k s ℓ)
    {w : Fin sp.n}
    {a z : Time} (hw : w ∈ H z) (haw : ∀ u, a ≤ u → u ≤ z → tr.awake w u) {r q : Nat}
    (ha : a ≤ sp.ts r) (hrq : r ≤ q) (hqz : sp.ts q + 6 * sp.Δ ≤ z) :
    ∃ k ℓ, AC.UpdateAt tr.projAC w k q ℓ := by
  have hΔ := sp.toParams.hΔ
  have hrq' := (AC.ts_le_iff sp).2 (show (r : Int) ≤ q by exact_mod_cast hrq)
  have h0 : (0 : Time) ≤ sp.ts r := by simp only [ACParams.ts]; positivity
  have hd : 0 ≤ sp.ts q + 6 * sp.Δ := by linarith
  have hj : tr.JoinedAt w (sp.ts q + 6 * sp.Δ) := fun k hk hkt => by
    have hkr := restart_le_of_awakeOn_with run hw haw ha (by linarith) h0
      (show sp.toParams.IsPublic _ from
        Dvd.intro (4 * (r : Int)) (by simp only [ACParams.ts]; ring))
      hk (hkt.trans hqz)
    have hsl : sp.slot (sp.ts q + 6 * sp.Δ) = q + 1 := by
      have h6 : sp.ts q + 6 * sp.Δ = sp.ts ((q + 1 : Nat) : Int) + 2 * sp.Δ := by
        simp only [ACParams.ts]; push_cast; ring
      rw [h6]
      exact AC.slot_of_mem sp (q + 1) (by linarith)
        (by simp only [ACParams.ts]; push_cast; linarith)
    change 0 < sp.slot _ ∧ _ ≤ sp.toParams.slotTime (sp.slot _ - 1)
    rw [hsl, Nat.add_sub_cancel, sp.slotTime_eq]
    refine ⟨Nat.succ_pos q, ?_⟩
    change _ ≤ sp.ts q
    linarith
  exact hupd w q (run.antitone hqz hw) (haw _ (by linarith) hqz) hj

/-- A node awake on `[a, z]` and honest at `z`, with `a ≤ t_r`, runs the update of every slot
`q ≥ r` whose update is by `z`. -/
theorem update_of_awakeOn_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini) {w : Fin sp.n}
    {a z : Time} (hw : w ∈ H z) (haw : ∀ u, a ≤ u → u ≤ z → tr.awake w u) {r q : Nat}
    (ha : a ≤ sp.ts r) (hrq : r ≤ q) (hqz : sp.ts q + 6 * sp.Δ ≤ z) :
    ∃ k ℓ, AC.UpdateAt tr.projAC w k q ℓ :=
  update_of_awakeOn_with hrun (fun _ _ hx hw hj => update_of_awake_joined_at hrun hx hw hj) hw haw
    ha hrq hqz

/-- **The first armed update** of slot `s` of a holder `w` (honest at `z`, awake on
`[a, z]`): it exists, its restarts are at or before `t_{s−k+1}`, and when `Σ.F ⪯ C` the origin
`C` (of a label `σ ≤ s − k`) is in its frame below its result, which a pool vote of a node honest
at its cast and at the update supports, and every saved attestation of the slow test names a
block of the frame above `C`. The slot counts are charged at the update times (`hBK` through
`b' ≥ z`), on any execution law with a tick calendar and store geometry through the update. -/
theorem armed_first_update_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) {hor : Time} (store : Generic.HeldStoreGeometry hor tr H)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {ΔF b b' : Time} (hinv : SleepyInvariantUpTo tr H b) (hsync : SleepyServiceBefore tr H ΔF b)
    (hBK : CommitteeBoundsFrom tr H K 0 b')
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {σ : Nat} (hC : OriginWithin tr H C σ b)
    {w : Fin sp.n} {a z : Time} (hw : w ∈ H z) (hzb : z ≤ b')
    (haw : ∀ u, a ≤ u → u ≤ z → tr.awake w u)
    {s : Nat} (hks : sp.k ≤ s) (hσs : σ + sp.k ≤ s)
    (ha : a ≤ sp.ts ((s : Int) - sp.k + 1)) (hsz : sp.ts s + 6 * sp.Δ ≤ z)
    (hsb : sp.ts s + 2 * sp.Δ ≤ b) (hsh : sp.ts s + 6 * sp.Δ ≤ hor) :
    ∃ c ℓ, AC.UpdateAt tr.projAC w c s ℓ ∧ (∀ k < c, ∀ ℓ', ¬ AC.UpdateAt tr.projAC w k s ℓ') ∧
      (∀ r ≤ c, tr.RestartAt w r → tr.time r ≤ sp.ts ((s : Int) - sp.k + 1)) ∧
      (Anc (tr.HonestBlocksAt H) (tr.state w c).fg.F C →
        C ∈ ℓ.frame.tree ∧ ∃ D, AC.getConfirmation sp (tr.state w c).ac ℓ.frame s = some D ∧
          ℓ.frame.Anc C D ∧
          (∃ x j e, HVoteAt tr H x j e ∧ x ∈ H (tr.time c) ∧ e.msg.slot = s ∧
            e.msg ∈ (tr.state w c).ac.pool s ∧
            AC.VoteExtends (tr.HonestBlocksAt H) e.msg D) ∧
          ∀ j : Int, (s : Int) - sp.k < j → j < s → ∃ S ∈ ℓ.frame.tree,
            (tr.state w c).ac.saved j = some S.root ∧ ℓ.frame.Anc C S) := by
  classical
  have hΔ := sp.toParams.hΔ
  have hk2 := sp.two_le_k
  have hm := run.time_mono
  have hupd : ∀ x (q : Nat), x ∈ H (sp.ts q + 6 * sp.Δ) → tr.awake x (sp.ts q + 6 * sp.Δ) →
      tr.JoinedAt x (sp.ts q + 6 * sp.Δ) → ∃ k ℓ, AC.UpdateAt tr.projAC x k q ℓ :=
    fun _ _ hx hw hj => update_of_awake_joined_with run calendar acRun hx hw hj
  have hrI : ((s - sp.k + 1 : Nat) : Int) = (s : Int) - sp.k + 1 := by omega
  have ha' : a ≤ sp.ts (s - sp.k + 1 : Nat) := by rw [hrI]; exact ha
  have hex₀ : ∃ c, ∃ ℓ, AC.UpdateAt tr.projAC w c s ℓ :=
    update_of_awakeOn_with run hupd hw haw ha' (by omega) hsz
  obtain ⟨ℓ, hu⟩ := Nat.find_spec hex₀
  have hfirst : ∀ k < Nat.find hex₀, ∀ ℓ', ¬ AC.UpdateAt tr.projAC w k s ℓ' :=
    fun k hk ℓ' h => Nat.find_min hex₀ hk ⟨ℓ', h⟩
  have htc : tr.time (Nat.find hex₀) = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have hwc : w ∈ H (tr.time (Nat.find hex₀)) := run.antitone (htc ▸ hsz) hw
  -- the slot count of an update of a slot `q`, charged at its time `t_q + 6Δ ≤ z`
  have hfbu : ∀ {k q : Nat} {ℓ'}, AC.UpdateAt tr.projAC w k q ℓ' →
      sp.ts q + 6 * sp.Δ ≤ z →
        AC.FaultBoundK K q tr.projAC (H (tr.time k)) (sp.ts q + sp.Δ) := by
    intro k q ℓ' hu' hqz
    have ht : tr.time k = sp.ts q + 6 * sp.Δ := hu'.2.2.1
    exact hBK.slotK q (tr.time k) (Nat.zero_le _) (by rw [ht]; linarith) (by rw [ht]; linarith)
      ht.le
  have hτs := (AC.ts_le_iff sp).2 (show (s : Int) - sp.k + 1 ≤ s by omega)
  have h0 : (0 : Time) ≤ sp.ts (s - sp.k + 1 : Nat) := by simp only [ACParams.ts]; positivity
  have hnr : ∀ r ≤ Nat.find hex₀, tr.RestartAt w r →
      tr.time r ≤ sp.ts ((s : Int) - sp.k + 1) := by
    intro r hr' hrr
    rw [← hrI]
    exact restart_le_of_awakeOn_with run hw haw ha' (by rw [hrI]; linarith) h0
      (show sp.toParams.IsPublic _ from Dvd.intro (4 * ((s - sp.k + 1 : Nat) : Int))
        (by simp only [ACParams.ts]; ring)) hrr ((hm hr').trans (htc ▸ hsz))
  refine ⟨Nat.find hex₀, ℓ, hu, hfirst, hnr, fun hFC => ?_⟩
  obtain ⟨hCt, D, hD, hCD, hsupp⟩ := update_result_extends_origin_with run calendar acRun hU hKB
    hinv hsync hC hwc (by omega) hu hsb (hfbu hu hsz) hFC
  refine ⟨hCt, D, hD, hCD, hsupp, ?_⟩
  have hCtfg : C ∈ (tr.state w (Nat.find hex₀)).fg.tree := by
    rw [SleepyKernel.frame_of_projAC_at run hwc hu.1] at hCt; exact hCt.1
  refine saved_rows_above_with run acRun store hwc hu (htc ▸ hsh) hks hFC hCtfg hnr ?_ ?_
  · intro q hq₁ hq₂
    have hqs := (AC.ts_lt_iff sp).2 (show (q : Int) < s by exact_mod_cast hq₂)
    obtain ⟨k, ℓ', hu'⟩ := update_of_awakeOn_with run hupd hw haw ha' (r := s - sp.k + 1) (q := q)
      (by omega) (by linarith)
    refine ⟨k, ?_, ℓ', hu'⟩
    by_contra hck
    push Not at hck
    have h1 := hm hck
    have h2 : tr.time k = sp.ts q + 6 * sp.Δ := hu'.2.2.1
    linarith
  · intro q hq₁ hq₂ k hk ℓ' hu'
    have hqs := (AC.ts_lt_iff sp).2 (show (q : Int) < s by exact_mod_cast hq₂)
    have hwk : w ∈ H (tr.time k) := run.antitone (hm hk.le) hwc
    have hFk : Anc (tr.HonestBlocksAt H) (tr.state w k).fg.F C :=
      (store.F_mono w _ _ (run.time_nonneg _) (htc ▸ hsh) (fun _ hq => hm hq.le) hwc
        k hk.le).trans hFC
    obtain ⟨-, R, hR, hCR, -⟩ := update_result_extends_origin_with run calendar acRun hU hKB hinv
      hsync hC hwk (by omega) hu' (by linarith) (hfbu hu' (by linarith)) hFk
    exact ⟨R, hR, hCR.mono (SleepyKernel.frameIn_at run acRun hwk hu'.1).2⟩

/-- **The first armed update** of slot `s` of a holder `w` (honest at `z`, awake on
`[a, z]`): it exists, its restarts are at or before `t_{s−k+1}`, and when `Σ.F ⪯ C` the origin
`C` (of a label `σ ≤ s − k`) is in its frame below its result, which a pool vote of a node honest
at its cast and at the update supports, and every saved attestation of the slow test names a
block of the frame above `C`. The slot counts are charged at the update times (`hBK` through
`b' ≥ z`). -/
theorem armed_first_update_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {ΔF b b' : Time} (hinv : SleepyInvariantUpTo tr H b) (hsync : SleepyServiceBefore tr H ΔF b)
    (hBK : CommitteeBoundsFrom tr H K 0 b')
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {σ : Nat} (hC : OriginWithin tr H C σ b)
    {w : Fin sp.n} {a z : Time} (hw : w ∈ H z) (hzb : z ≤ b')
    (haw : ∀ u, a ≤ u → u ≤ z → tr.awake w u)
    {s : Nat} (hks : sp.k ≤ s) (hσs : σ + sp.k ≤ s)
    (ha : a ≤ sp.ts ((s : Int) - sp.k + 1)) (hsz : sp.ts s + 6 * sp.Δ ≤ z)
    (hsb : sp.ts s + 2 * sp.Δ ≤ b) :
    ∃ c ℓ, AC.UpdateAt tr.projAC w c s ℓ ∧ (∀ k < c, ∀ ℓ', ¬ AC.UpdateAt tr.projAC w k s ℓ') ∧
      (∀ r ≤ c, tr.RestartAt w r → tr.time r ≤ sp.ts ((s : Int) - sp.k + 1)) ∧
      (Anc (tr.HonestBlocksAt H) (tr.state w c).fg.F C →
        C ∈ ℓ.frame.tree ∧ ∃ D, AC.getConfirmation sp (tr.state w c).ac ℓ.frame s = some D ∧
          ℓ.frame.Anc C D ∧
          (∃ x j e, HVoteAt tr H x j e ∧ x ∈ H (tr.time c) ∧ e.msg.slot = s ∧
            e.msg ∈ (tr.state w c).ac.pool s ∧
            AC.VoteExtends (tr.HonestBlocksAt H) e.msg D) ∧
          ∀ j : Int, (s : Int) - sp.k < j → j < s → ∃ S ∈ ℓ.frame.tree,
            (tr.state w c).ac.saved j = some S.root ∧ ℓ.frame.Anc C S) :=
  armed_first_update_with hrun stock_tickCalendar (goldilocks_ac_projection_from hrun hnc)
    (honestBlocksAt_coherent hrun hnc) (SleepyKernel.stock_geometry hrun hnc (sp.ts s + 6 * sp.Δ))
    hKB hinv
    hsync hBK hC hw hzb haw hks hσs ha hsz hsb le_rfl

/-- The post-state locks of an update by a node honest at it are those of
`update_confirmation`, on any execution law. -/
private theorem locks_after_update_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {w : Fin sp.n} {c s : Nat} (hw : w ∈ H (tr.time c)) {ℓ : ACLabel (goldilocksNode sp)}
    (hu : AC.UpdateAt tr.projAC w c s ℓ) :
    (tr.state w (c + 1)).ac.locks =
      (AC.updateConfirmation sp (tr.state w c).ac ℓ.frame (tr.time c) s).locks := by
  have hd := run.time_nonneg c
  have hm := run.time_mono
  have hr := run.upTo hd
  have hst1 : (tr.upTo (tr.time c)).state w (c + 1) = tr.state w (c + 1) :=
    Trace.upTo_state tr w fun _ hk' => hm (Nat.lt_succ_iff.1 hk')
  have h := AC.state_after_update (acRun.upTo hd).localRun hw
    ((AC.upTo_updateAt hm).mpr ⟨le_rfl, hu⟩)
  rw [← RunTrace.upTo_projAC, projAC_stateWith hr.toLocalRun hw (c + 1),
    projAC_stateWith hr.toLocalRun hw c, hst1, RunTrace.upTo_state_of_le hm le_rfl] at h
  rw [h]
  rfl

/-- The slot of an update's time is the next slot. -/
private theorem slot_update_time {s : Nat} : sp.slot (sp.ts s + 6 * sp.Δ) = s + 1 := by
  have hΔ := sp.toParams.hΔ
  have h6 : sp.ts s + 6 * sp.Δ = sp.ts ((s + 1 : Nat) : Int) + 2 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  rw [h6]
  exact AC.slot_of_mem sp (s + 1) (by linarith) (by simp only [ACParams.ts]; push_cast; linarith)

/-- **O1 at an update within `b`**: the first update of slot `s` of a holder, at a time
`≤ b`, has root cover, or stores a lock of slot `s` on a block of its frame above `C`. -/
theorem armed_lock_formed_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {ΔF b b' : Time} (store : Generic.HeldStoreGeometry b tr H) (hinv : SleepyInvariantUpTo tr H b)
    (hsync : SleepyServiceBefore tr H ΔF b)
    (hBK : CommitteeBoundsFrom tr H K 0 b')
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {σ : Nat} (hC : OriginWithin tr H C σ b)
    (hCU : C ∈ tr.HonestBlocksAt H) (hCg : C.root ≠ sp.genesisRoot)
    {w : Fin sp.n} {a z : Time} (hw : w ∈ H z) (hzb : z ≤ b')
    (haw : ∀ u, a ≤ u → u ≤ z → tr.awake w u)
    {s : Nat} (hks : sp.k ≤ s) (hσs : σ + sp.k ≤ s)
    (ha : a ≤ sp.ts ((s : Int) - sp.k + 1)) (hsz : sp.ts s + 6 * sp.Δ ≤ z)
    (hsb : sp.ts s + 6 * sp.Δ ≤ b) :
    ∃ c ℓ, AC.UpdateAt tr.projAC w c s ℓ ∧
      (Anc (tr.HonestBlocksAt H) C (tr.state w c).fg.F ∨
        ∃ L f, L ∈ ℓ.frame.tree ∧ ℓ.frame.Anc C L ∧
          (⟨L.root, s, f, s + sp.k⟩ : AC.Lock) ∈ (tr.state w (c + 1)).ac.locks) := by
  have hΔ := sp.toParams.hΔ
  have hk2 := sp.two_le_k
  obtain ⟨c, ℓ, hu, -, -, hP⟩ := armed_first_update_with run calendar acRun hU store hKB hinv hsync
    hBK hC hw hzb haw hks hσs ha hsz (by linarith) hsb
  have htc : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have hwc : w ∈ H (tr.time c) := run.antitone (htc ▸ hsz) hw
  refine ⟨c, ℓ, hu, ?_⟩
  rcases update_result_or_root_with run calendar acRun hU store hKB le_rfl hinv hsync hC hCU hwc
      (by omega) hu (htc ▸ hsb)
      (hBK.slotK s (tr.time c) (Nat.zero_le _) (by rw [htc]; linarith) (by rw [htc]; linarith)
        htc.le) with
      hroot | ⟨hFC, -, -⟩
  · exact Or.inl hroot
  obtain ⟨hCt, D, hD, hCD, -, hrows⟩ := hP hFC
  have hfr := SleepyKernel.frame_of_projAC_at run hwc hu.1
  obtain ⟨hΦ, -⟩ := SleepyKernel.frameIn_at run acRun hwc hu.1
  have hcand : ℓ.frame.AncestorCandidate C := by
    rw [hfr] at hCt ⊢
    exact hinv.viable w c (tr.time c) (run.time_nonneg c) (fun k hk => run.time_mono hk.le)
      (htc ▸ hsb) hwc C σ hC hCt
  have hlive : sp.slot (tr.time c) ≤ s + sp.k := by
    rw [htc, slot_update_time]; omega
  obtain ⟨L, f, hL, hCL, hl⟩ := AC.updateConfirmation_slow_lock_effective hΦ hD
    (SleepyKernel.result_not_vetoed_at run hU store hinv hwc hu (htc ▸ hsb) hD) hCt hCg hCD hrows
    hlive hcand
  exact Or.inr ⟨L, f, hL, hCL, (locks_after_update_with run acRun hwc hu).symm ▸ hl⟩

/-- **O1 at an update within `b`**: the first update of slot `s` of a holder, at a time
`≤ b`, has root cover, or stores a lock of slot `s` on a block of its frame above `C`. -/
theorem armed_lock_formed_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {ΔF b b' : Time} (hinv : SleepyInvariantUpTo tr H b) (hsync : SleepyServiceBefore tr H ΔF b)
    (hBK : CommitteeBoundsFrom tr H K 0 b')
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {σ : Nat} (hC : OriginWithin tr H C σ b)
    (hCU : C ∈ tr.HonestBlocksAt H) (hCg : C.root ≠ sp.genesisRoot)
    {w : Fin sp.n} {a z : Time} (hw : w ∈ H z) (hzb : z ≤ b')
    (haw : ∀ u, a ≤ u → u ≤ z → tr.awake w u)
    {s : Nat} (hks : sp.k ≤ s) (hσs : σ + sp.k ≤ s)
    (ha : a ≤ sp.ts ((s : Int) - sp.k + 1)) (hsz : sp.ts s + 6 * sp.Δ ≤ z)
    (hsb : sp.ts s + 6 * sp.Δ ≤ b) :
    ∃ c ℓ, AC.UpdateAt tr.projAC w c s ℓ ∧
      (Anc (tr.HonestBlocksAt H) C (tr.state w c).fg.F ∨
        ∃ L f, L ∈ ℓ.frame.tree ∧ ℓ.frame.Anc C L ∧
          (⟨L.root, s, f, s + sp.k⟩ : AC.Lock) ∈ (tr.state w (c + 1)).ac.locks) :=
  armed_lock_formed_with hrun stock_tickCalendar (goldilocks_ac_projection_from hrun hnc)
    (honestBlocksAt_coherent hrun hnc) hKB (SleepyKernel.stock_geometry hrun hnc b) hinv hsync hBK
    hC
    hCU hCg hw hzb haw hks hσs ha hsz hsb

/-- **O1 at the cover gate**: the first update of slot `s` of a holder, whose slot's
votes are delivered by `t_s + 2Δ ≤ b` but which may itself be after `b`. Given (F), (VA) when
`Σ.F ⪯ C`, and (N) for the `Hold` votes of slot `s + 1` before it, it has root cover or stores a
lock of slot `s` and expiry `s + k` above `C`. The opponents `Opp` hold the validators
compromised by the update's time `t_s + 6Δ`; a slot-`(s + 1)` caster honest then is in `Hold` or
`Opp`. On any execution law with a tick calendar and store geometry through the update. -/
theorem armed_lock_cover_with {ini}
    (run : Consensus.Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (hU : Coherent (tr.HonestBlocksAt H)) {hor : Time} (store : Generic.HeldStoreGeometry hor tr H)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {ΔF b b' : Time} (hinv : SleepyInvariantUpTo tr H b) (hsync : SleepyServiceBefore tr H ΔF b)
    (hBK : CommitteeBoundsFrom tr H K 0 b')
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {σ : Nat} (hC : OriginWithin tr H C σ b)
    (hCg : C.root ≠ sp.genesisRoot)
    {w : Fin sp.n} {a z : Time} (hw : w ∈ H z) (hzb : z ≤ b')
    (haw : ∀ u, a ≤ u → u ≤ z → tr.awake w u)
    {s : Nat} (hks : sp.k ≤ s) (hσs : σ + sp.k ≤ s)
    (ha : a ≤ sp.ts ((s : Int) - sp.k + 1)) (hsz : sp.ts s + 6 * sp.Δ ≤ z)
    (hsb : sp.ts s + 2 * sp.Δ ≤ b) (hsh : sp.ts s + 6 * sp.Δ ≤ hor)
    (Hold Opp : Set (Fin sp.n)) (hF : (H (sp.ts s + 6 * sp.Δ))ᶜ ⊆ Opp)
    (hopp : 2 * (K.committee (s + 1) ∩ Opp).ncard < sp.committeeSize)
    (hcast : ∀ x j e, HVoteAt tr H x j e → x ∈ H (sp.ts s + 6 * sp.Δ) → e.msg.slot = s + 1 →
      tr.time j ≤ sp.ts s + 6 * sp.Δ → x ∈ Hold ∨ x ∈ Opp) :
    ∃ c ℓ, AC.UpdateAt tr.projAC w c s ℓ ∧ (∀ k < c, ∀ ℓ', ¬ AC.UpdateAt tr.projAC w k s ℓ') ∧
      (Compatible (tr.HonestBlocksAt H) (tr.state w c).fg.F C →
        (Anc (tr.HonestBlocksAt H) (tr.state w c).fg.F C → ℓ.frame.AncestorCandidate C) →
        (∀ x ∈ Hold, ∀ j e, HVoteAt tr H x j e → e.msg.slot = s + 1 → j < c →
          AC.VoteExtends (tr.HonestBlocksAt H) e.msg C) →
        Anc (tr.HonestBlocksAt H) C (tr.state w c).fg.F ∨
        ∃ L f, ℓ.frame.Anc C L ∧
          (⟨L.root, s, f, s + sp.k⟩ : AC.Lock) ∈ (tr.state w (c + 1)).ac.locks) := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨c, ℓ, hu, hfirst, hnr, hP⟩ := armed_first_update_with run calendar acRun hU store hKB hinv
    hsync hBK hC hw hzb haw hks hσs ha hsz hsb hsh
  have htc : tr.time c = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have hwc : w ∈ H (tr.time c) := run.antitone (htc ▸ hsz) hw
  refine ⟨c, ℓ, hu, hfirst, fun hFcomp hVA hN => ?_⟩
  rcases hFcomp with hFC | hCF
  swap
  · exact Or.inl hCF
  obtain ⟨hCt, D, hD, hCD, hsupp, hrows⟩ := hP hFC
  obtain ⟨hΦ, -⟩ := SleepyKernel.frameIn_at run acRun hwc hu.1
  have hτs := (AC.ts_lt_iff sp).2 (show (s : Int) - sp.k + 1 < s by
    have := sp.two_le_k; omega)
  have hveto := cover_gate_veto_above_with run acRun hU hKB hinv hwc hu hfirst hD hCD hsupp hsb
    (fun r hr hrr => (hnr r hr hrr).trans_lt hτs) Hold Opp (htc ▸ hF) hopp
    (fun x j e hv hx hs hj => hcast x j e hv (htc ▸ hx) hs (htc ▸ run.time_mono hj.le)) hN
  have hnvC : ¬ AC.conflictsWithLock sp (tr.state w c).ac.locks ℓ.frame (tr.time c) C := by
    apply AC.not_conflictsWithLock_of_forall
    intro W hW
    by_cases hDW : Compatible ℓ.frame.tree D W
    · rcases hDW with h | h
      · exact Or.inl (hCD.trans h)
      · exact AC.anc_total hΦ.coherent hCD h
    · exact Or.inl (hveto W hW hDW).2
  have hlive : sp.slot (tr.time c) ≤ s + sp.k := by
    rw [htc, slot_update_time]; have := sp.two_le_k; omega
  obtain ⟨L, -, hCL, hl⟩ := AC.updateConfirmation_slow_lock_effective_of hΦ hD hnvC hCt hCg
    hCD hrows hlive (hVA hFC)
  exact Or.inr ⟨L, false, hCL, (locks_after_update_with run acRun hwc hu).symm ▸ hl⟩

/-- **O1 at the cover gate**: the first update of slot `s` of a holder, whose slot's
votes are delivered by `t_s + 2Δ ≤ b` but which may itself be after `b`. Given (F), (VA) when
`Σ.F ⪯ C`, and (N) for the `Hold` votes of slot `s + 1` before it, it has root cover or stores a
lock of slot `s` and expiry `s + k` above `C`. The opponents `Opp` hold the validators
compromised by the update's time `t_s + 6Δ`; a slot-`(s + 1)` caster honest then is in `Hold` or
`Opp`. -/
theorem armed_lock_cover_at
    {ini} (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {ΔF b b' : Time} (hinv : SleepyInvariantUpTo tr H b) (hsync : SleepyServiceBefore tr H ΔF b)
    (hBK : CommitteeBoundsFrom tr H K 0 b')
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {σ : Nat} (hC : OriginWithin tr H C σ b)
    (hCg : C.root ≠ sp.genesisRoot)
    {w : Fin sp.n} {a z : Time} (hw : w ∈ H z) (hzb : z ≤ b')
    (haw : ∀ u, a ≤ u → u ≤ z → tr.awake w u)
    {s : Nat} (hks : sp.k ≤ s) (hσs : σ + sp.k ≤ s)
    (ha : a ≤ sp.ts ((s : Int) - sp.k + 1)) (hsz : sp.ts s + 6 * sp.Δ ≤ z)
    (hsb : sp.ts s + 2 * sp.Δ ≤ b)
    (Hold Opp : Set (Fin sp.n)) (hF : (H (sp.ts s + 6 * sp.Δ))ᶜ ⊆ Opp)
    (hopp : 2 * (K.committee (s + 1) ∩ Opp).ncard < sp.committeeSize)
    (hcast : ∀ x j e, HVoteAt tr H x j e → x ∈ H (sp.ts s + 6 * sp.Δ) → e.msg.slot = s + 1 →
      tr.time j ≤ sp.ts s + 6 * sp.Δ → x ∈ Hold ∨ x ∈ Opp) :
    ∃ c ℓ, AC.UpdateAt tr.projAC w c s ℓ ∧ (∀ k < c, ∀ ℓ', ¬ AC.UpdateAt tr.projAC w k s ℓ') ∧
      (Compatible (tr.HonestBlocksAt H) (tr.state w c).fg.F C →
        (Anc (tr.HonestBlocksAt H) (tr.state w c).fg.F C → ℓ.frame.AncestorCandidate C) →
        (∀ x ∈ Hold, ∀ j e, HVoteAt tr H x j e → e.msg.slot = s + 1 → j < c →
          AC.VoteExtends (tr.HonestBlocksAt H) e.msg C) →
        Anc (tr.HonestBlocksAt H) C (tr.state w c).fg.F ∨
        ∃ L f, ℓ.frame.Anc C L ∧
          (⟨L.root, s, f, s + sp.k⟩ : AC.Lock) ∈ (tr.state w (c + 1)).ac.locks) :=
  armed_lock_cover_with hrun stock_tickCalendar (goldilocks_ac_projection_from hrun hnc)
    (honestBlocksAt_coherent hrun hnc) (SleepyKernel.stock_geometry hrun hnc (sp.ts s + 6 * sp.Δ))
    hKB hinv hsync hBK hC hCg hw hzb haw hks hσs ha hsz hsb le_rfl Hold Opp hF hopp hcast

end Consensus.Goldilocks.Compose.Growing

end
