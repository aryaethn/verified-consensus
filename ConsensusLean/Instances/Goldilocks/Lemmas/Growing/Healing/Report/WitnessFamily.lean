module
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.UnanimousStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.ServiceCarry
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Arith
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.StoreCache
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Finality
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Store
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.HeldSafety
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.HeldSafetyAt
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.EarlyWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.RegularSupport
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.FGChain.QuorumMargin
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry

public section

/-! # Early witnesses across a frame window

A retained viable head `Q` above `X` supplies viability for propagating `X` through later votes
and proposal heads. The height and top-window justification clauses belong to `Q`, not to `X`.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)
open Consensus.Goldilocks.Healing.Growing (ResetService CatchRun NoRestartAfter
  CommitteeHalfUpTo)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State} {hold : Time}

/-- An early frame block is genesis or comes from an AC acceptance before the relay cutoff. -/
theorem early_frame_source_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {w : Fin sp.n} {a : Nat} (hw : w ∈ H (tr.time a))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt w a ell)
    {t : Time} (ha : tr.time a < t) {Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hQ : Q ∈ ell.frame.tree) :
    Q.root = sp.genesisRoot ∨ ∃ z q, z ∈ H (tr.time q) ∧
      tr.projAC.AcceptAt z q Q ∧ tr.time q < t := by
  have hr := (hac.upTo (hac.localRun.time_nonneg a)).localRun
  rcases AC.frame_acceptedU hr.toU hw a
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩) Q hQ with hg | ⟨k, hka, hk⟩
  · exact Or.inl hg
  exact Or.inr ⟨w, k, hac.localRun.antitone (hac.localRun.time_mono hka) hw,
    (ACTrace.upTo_acceptAt.mp hk).2, (hac.localRun.time_mono hka).trans_lt ha⟩

/-- Stock frame-block provenance does not require a no-collision hypothesis. -/
theorem early_frame_source_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {w : Fin sp.n} {a : Nat} (hw : w ∈ H (tr.time a))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt w a ell)
    {t : Time} (ha : tr.time a < t) {Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hQ : Q ∈ ell.frame.tree) :
    Q.root = sp.genesisRoot ∨ ∃ z q, z ∈ H (tr.time q) ∧
      tr.projAC.AcceptAt z q Q ∧ tr.time q < t := by
  rcases frame_block_acceptance_at hrun hw hc hQ with hg | ⟨k, hka, hwk, hk⟩
  · exact Or.inl (congrArg Block.root hg)
  obtain ⟨hacc, htk, -⟩ := Healing.ac_block_after (hrun.upTo (hrun.time_nonneg k)).toLocalRun hwk
    ((RunTrace.upTo_acceptAt _).mpr ⟨le_rfl, hk⟩)
  rw [RunTrace.upTo_projAC] at hacc
  change tr.time (k + 1) = tr.time k at htk
  exact Or.inr ⟨w, k + 1, htk.symm ▸ hwk, (ACTrace.upTo_acceptAt.mp hacc).2,
    htk.symm ▸ (hrun.time_mono hka.le).trans_lt ha⟩

/-- Native service retains an early frame witness with a pre-freeze read-point stamp. -/
theorem witness_stamp_atWith {acini : Fin sp.n → AC.ACState sp.n}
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
    {w y : Fin sp.n} {a i : Nat} (hw : w ∈ H (tr.time a)) (hy : y ∈ H (tr.time i))
    {ellw ell : ACLabel (goldilocksNode sp)} (hcw : tr.projAC.CallAt w a ellw)
    (hat : tr.time a < sp.ts s + 2 * sp.Δ)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hQw : Q ∈ ellw.frame.tree)
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ell e)
    (hs : e.msg.slot = s + 1) (hFQ : Anc (tr.HonestBlocksAt H) ell.frame.F Q) :
    Q ∈ ell.frame.tree ∧ e.readPoint.blockStamp Q.root < AC.ETime.of (AC.freeze sp (s + 1)) := by
  have ht0 := hac.localRun.time_nonneg i
  change 0 ≤ tr.time i at ht0
  have hr := (hac.upTo ht0).localRun
  change ACLocalRun _ (H (tr.time i)) _ (tr.projAC.upTo (tr.time i)) _ at hr
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hslot : sp.slot (tr.time i) = s + 1 := (AC.castAt_specU hr.toU hy hc').2.1.symm.trans hs
  have hti : sp.ts (s + 1 : Nat) ≤ tr.time i :=
    (AC.ts_le_iff_le_slot sp ht0 _).2 (by rw [hslot])
  have hts := AC.ts_succ s (sp := sp)
  have hΔ := sp.toParams.hΔ
  have hfz : AC.freeze sp (s + 1) = sp.ts s + 3 * sp.Δ := by
    simp only [AC.freeze, show ((s + 1 : Nat) : Int) - 1 = s by omega]
  have hrs : ∀ k ≤ i, tr.projAC.RestartAt y k → tr.time k ≤ sp.ts s := by
    have hjoined := (AC.castAt_specU hr.toU hy hc').2.2.1
    have hj : AC.joined sp ((tr.projAC.upTo (tr.time i)).post i) (tr.time i) := by
      unfold AC.joined
      rw [AC.restartTime_of_castAtU hr.toU hy hc']
      exact hjoined
    intro k hk hrestart
    have h := (AC.joined_awakeU sp _ (H (tr.time i)) _ _ hr.toU y hy i ell hc'.1 hj).2 k hk
      (ACTrace.upTo_restartAt.mpr ⟨hac.localRun.time_mono hk, hrestart⟩)
    change tr.time k ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) at h
    simpa only [hslot, show ((s + 1 : Nat) : Int) - 1 = s by omega] using h
  have hwa := (hac.upTo (hac.localRun.time_nonneg a)).localRun
  have hcwa := (Trace.upTo_callAt _).mpr ⟨le_rfl, hcw⟩
  obtain ⟨hQt, ha⟩ := UnanimousStep.relay_before_freeze_atWith hac hsync hcatch hm hy hc.1 hti hrs
    ((AC.frameIn_of_callAt hwa hw hcwa).2 hQw)
    (early_frame_source_atWith hac hw hcw hat hQw) hFQ
  have hacc : AC.AcceptedBefore (tr.projAC.upTo (tr.time i)) y Q (AC.freeze sp (s + 1)) := by
    rw [hfz]
    exact ha.imp_right fun ⟨k, hki, hk, ht⟩ =>
      ⟨k, ACTrace.upTo_acceptAt.mpr ⟨hac.localRun.time_mono hki, hk⟩, ht⟩
  have hstamp := AC.readPoint_blockStamp_lt_of_acceptedBefore hr hac.vstart hy hc' hQt
    (by simpa only [hs] using hacc)
    (fun k hk hrk => by
      have h := hrs k hk (ACTrace.upTo_restartAt.mp hrk).2
      change tr.time k < _
      rw [hs, hfz]
      linarith only [h, hΔ])
    (by change AC.freeze sp e.msg.slot ≤ tr.time i; rw [hs, hfz];
        linarith only [hti, hts, hΔ])
  exact ⟨hQt, by simpa only [hs] using hstamp⟩

private theorem witness_stamp_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time} (hsvc : ResetService tr H g ΔF b hold)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) {s : Nat} (hm : gbar g ≤ sp.ts s)
    {w y : Fin sp.n} {a i : Nat} (hw : w ∈ H (tr.time a)) (hy : y ∈ H (tr.time i))
    {ellw ell : ACLabel (goldilocksNode sp)} (hcw : tr.projAC.CallAt w a ellw)
    (hat : tr.time a < sp.ts s + 2 * sp.Δ)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hQw : Q ∈ ellw.frame.tree)
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ell e)
    (hs : e.msg.slot = s + 1) (hFQ : Anc (tr.HonestBlocksAt H) ell.frame.F Q) :
    Q ∈ ell.frame.tree ∧ e.readPoint.blockStamp Q.root < AC.ETime.of (AC.freeze sp (s + 1)) :=
  witness_stamp_atWith (Compose.Growing.goldilocks_ac_projection_from hrun hnc)
    (KernelProof.service_syncACAt hrun hsvc le_rfl)
    (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
      KernelProof.service_catch_at hrun hcatch hw ha ht hy hc hi hanc)
    hm hw hy hcw hat hQw hc hs hFQ

theorem witness_voterBlockTree_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time} (hsvc : ResetService tr H g ΔF b hold)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) {s : Nat} (hm : gbar g ≤ sp.ts s)
    {w y : Fin sp.n} {a i : Nat} (hw : w ∈ H (tr.time a)) (hy : y ∈ H (tr.time i))
    {ellw ell : ACLabel (goldilocksNode sp)} (hcw : tr.projAC.CallAt w a ellw)
    (hat : tr.time a < sp.ts s + 2 * sp.Δ)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hQw : Q ∈ ellw.frame.tree)
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ell e)
    (hs : e.msg.slot = s + 1) (hFQ : Anc (tr.HonestBlocksAt H) ell.frame.F Q) :
    Q ∈ AC.voterBlockTree sp e.readPoint ell.frame (s + 1) := by
  obtain ⟨hQt, hstamp⟩ := witness_stamp_at hrun hnc hsvc hcatch hm hw hy hcw hat hQw hc hs hFQ
  exact ⟨hQt, Or.inl hstamp⟩

/-- An early frame witness is held with a pre-freeze stamp at the next cast. -/
theorem frame_witness_readPoint_stamp_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time}
    (hsvc : ResetService tr H g ΔF b hold) (hcatch : CatchRun tr H g (2 * sp.Δ))
    (_hnr : NoRestartAfter tr H (gbar g))
    {x y : Fin sp.n} {a i s : Nat} (hx : x ∈ H (tr.time a))
    (hy : y ∈ H (tr.time i))
    {ellx ell : ACLabel (goldilocksNode sp)}
    (hcx : tr.projAC.CallAt x a ellx)
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ell e)
    (hes : e.msg.slot = s + 1) (hm : gbar g + 4 * sp.Δ ≤ sp.ts s)
    (ha : tr.time a < sp.ts s + 2 * sp.Δ)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hQ : Q ∈ ellx.frame.tree)
    (hFQ : Anc (tr.HonestBlocksAt H) ell.frame.F Q) :
    Q ∈ (tr.state y i).fg.tree ∧
      e.readPoint.blockStamp Q.root < AC.ETime.of (AC.freeze sp (s + 1)) := by
  have hm' : gbar g ≤ sp.ts s := by linarith [sp.toParams.hΔ]
  obtain ⟨hQt, hstamp⟩ := witness_stamp_at hrun hnc hsvc hcatch hm' hx hy hcx ha hQ hc hes hFQ
  rw [Compose.Growing.frame_of_projAC_at hrun hy hc.1, Node.frame_eq, Store.toFrame_tree] at hQt
  exact ⟨hQt.1, hstamp⟩

end Consensus.Goldilocks.Healing.Growing

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **`Σ.F` below a crossing**: a finalized block `F` of `y`'s chain to `X` (observed while honest
at `u`) is below a block `W` held by `x` (observed while honest at `t`) whose state height exceeds
the finalized height of `X`. Certificate intersection is charged at `max u t`. -/
private theorem finalized_anc_obs
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y x : Fin sp.n} {m i : Nat} {u t : Time}
    (hu : 0 ≤ u) (hytime : ∀ k < m, tr.time k ≤ u) (hy : y ∈ H u)
    (ht : 0 ≤ t) (hxtime : ∀ k < i, tr.time k ≤ t) (hx : x ∈ H t)
    (hf : (H (max u t))ᶜ.ncard < 2 * sp.toParams.fg.q - sp.n)
    {X F W : AC.Blk sp.n (List (FG.Att sp.n))} (hX : X ∈ (tr.state y m).fg.tree)
    (hFt : F ∈ (tr.state y m).fg.tree) (hFr : F.root = ((tr.state y m).fg.σ X.root).F)
    (hW : W ∈ (tr.state x i).fg.tree)
    (hlt : ((tr.state y m).fg.σ X.root).hF < ((tr.state x i).fg.σ W.root).h) :
    Anc (tr.HonestBlocksAt H) F W :=
  honest_anc_of_store_anc_at ht hxtime hx <| Store.finalized_anc_of_safe
    (fg_reachable_at hrun hu hytime hy) (fg_reachable_at hrun ht hxtime hx)
    (Compose.Growing.honest_blocks_coherent hrun hnc) (fun _ h => ⟨y, m, u, hu, hytime, hy, h⟩)
    (fun _ h => ⟨x, i, t, ht, hxtime, hx, h⟩) hf
    (held_atts_safe_at hrun hu hytime hy ht hxtime hx (le_max_left _ _) (le_max_right _ _))
    hX hFt hFr hW hlt

/-- A source's replay floor passes to a descendant held at an independently honest cut. -/
private theorem floor_le_of_honest_ancestor_at
    {sp : ACParams}
    {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {x z : Fin sp.n} {i c : Nat}
    (hx : x ∈ H (tr.time i)) (hz : z ∈ H (tr.time c))
    {X W : AC.Blk sp.n (List (FG.Att sp.n))} {floor : Nat}
    (hX : X ∈ (tr.state z c).fg.tree) (hh : floor ≤ ((tr.state z c).fg.σ X.root).h)
    (hW : W ∈ (tr.state x i).fg.tree) (hXW : Anc (tr.HonestBlocksAt H) X W) :
    floor ≤ ((tr.state x i).fg.σ W.root).h := by
  have hti := hrun.time_nonneg i
  have hbi : ∀ q < i, tr.time q ≤ tr.time i := fun q hq => hrun.time_mono hq.le
  have hXt := mem_of_honest_anc_at hrun hnc hti hbi hx hXW hW
  have ha := store_anc_of_honest_anc_at hrun hnc hti hbi hx hXW hW
  have hle := Healing.h_le_of_store_anc (fg_reachable_at hrun hti hbi hx) ha
  rw [← σ_eq_honest_at hrun hnc (hrun.time_nonneg c)
    (fun q hq => hrun.time_mono hq.le) hz hti hbi hx hX hXt] at hle
  exact hh.trans hle

/-- Selected certificates put the cached finalization below a higher held
entry. The carrier is an actual replay entry; its finalized height is bounded
by the source cache's justified height, not a population-count margin. -/
theorem finalized_below_of_hj_lt_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {y z : Fin sp.n} {i m : Nat}
    (hy : y ∈ H (tr.time i)) (hz : z ∈ H (tr.time m))
    (hih : ∀ horizon ∈ tr.observationHorizon, tr.time i ≤ horizon)
    (hmh : ∀ horizon ∈ tr.observationHorizon, tr.time m ≤ horizon)
    (hb₁ : ∀ cfg Q root j, facts.Counted y i cfg Q root j →
      facts.LiveBudget cfg (max (tr.time i) (tr.time m)))
    (hb₂ : ∀ cfg Q root j, facts.Counted z m cfg Q root j →
      facts.LiveBudget cfg (max (tr.time i) (tr.time m)))
    (hF : (tr.state y i).fg.F ∈ (tr.state y i).fg.tree)
    (hcarrier : ∃ X ∈ (tr.state y i).fg.tree,
      ((tr.state y i).fg.σ X.root).F = (tr.state y i).fg.F.root ∧
      ((tr.state y i).fg.σ X.root).hF ≤ (tr.state y i).fg.hj)
    {W : AC.Blk sp.n (List (FG.Att sp.n))} (hW : W ∈ (tr.state z m).fg.tree)
    (hgt : (tr.state y i).fg.hj < ((tr.state z m).fg.σ W.root).h) :
    Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F W := by
  have hi : ∀ q < i, tr.time q ≤ tr.time i := fun _ hq => hrun.time_mono hq.le
  have hm : ∀ q < m, tr.time q ≤ tr.time m := fun _ hq => hrun.time_mono hq.le
  have hanc := Generic.cache_F_anc_with facts crossing (hrun.time_nonneg i) hi hy
    (hrun.time_nonneg m) hm hz hih hmh hb₁ hb₂
    (Generic.held_atts_safe_at_fromWith hrun.toLocalRun hinput
      (hrun.time_nonneg i) hi hy (hrun.time_nonneg m) hm hz
      (le_max_left _ _) (le_max_right _ _)) hcoh hF hcarrier hW hgt
  exact hanc.mono fun B hB => ⟨z, m, tr.time m, hrun.time_nonneg m, hm, hz, hB⟩

/-- **The finalized tip of an honest observation is below every held block strictly above its
justified height** (the quorum branch of `finalized_below_floor_held_at`, read off the justified
height instead of the stock head-height floor). -/
theorem finalized_below_of_hj_lt_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y z : Fin sp.n} {i m : Nat}
    (hy : y ∈ H (tr.time i)) (hz : z ∈ H (tr.time m))
    (hf : (H (max (tr.time i) (tr.time m)))ᶜ.ncard < 2 * sp.toParams.fg.q - sp.n)
    {W : AC.Blk sp.n (List (FG.Att sp.n))} (hW : W ∈ (tr.state z m).fg.tree)
    (hgt : (tr.state y i).fg.hj < ((tr.state z m).fg.σ W.root).h) :
    Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F W := by
  have ht := hrun.time_nonneg i
  have hb : ∀ q < i, tr.time q ≤ tr.time i := fun q hq => hrun.time_mono hq.le
  have htm := hrun.time_nonneg m
  have hbm : ∀ q < m, tr.time q ≤ tr.time m := fun q hq => hrun.time_mono hq.le
  have hr := Compose.Growing.reachable_at hrun ht hy hb
  have hrz := Compose.Growing.reachable_at hrun htm hz hbm
  have hU := Compose.Growing.honestBlocksAt_coherent hrun hnc
  have hsub := Compose.Growing.tree_held_at ht hy hb
  have hcoh := hU.mono hsub
  obtain ⟨hF, hJm, hFJ, ⟨Bj, hBj, hBjJ, _⟩, hmax, -, X, hX, hXF⟩ :=
    Store.cache_invariants _ _ _ _ hr
  have hg := Healing.Store.genesis_mem hr
  have hgen : (tr.state y i).fg.F.root = sp.toParams.genesisRoot →
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F W := fun he => by
    rw [hcoh.1 hF hg he]
    exact ((Goldilocks.Store.accepted_tree _ _ _ _ hrz).2.2.2 W hW)
      |>.mono (Compose.Growing.tree_held_at htm hz hbm)
  rcases Healing.Store.fin_pair_self_entry hr hX with
    ⟨he, -⟩ | ⟨E, hE, hEr, _⟩
  · exact hgen (hXF.symm.trans he)
  obtain rfl : E = (tr.state y i).fg.F := hcoh.1 hE hF (hEr.trans hXF)
  obtain ⟨J, hJt, hJr, -, hcase⟩ :=
    Goldilocks.Store.J_entry_hj _ _ hr hBj
  obtain rfl : J = (tr.state y i).fg.J := hcoh.1 hJt hJm (hJr.trans hBjJ)
  rcases hcase with ⟨he, -⟩ | ⟨hJh, -⟩
  · have hgF := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.2.2 _ hF
    rw [he] at hFJ
    exact hgen (congrArg Block.root (Anc.antisymm hcoh hFJ hgF))
  have hFh := Healing.h_le_of_store_anc hr hFJ
  have hstrict : ((tr.state y i).fg.σ X.root).hF < ((tr.state z m).fg.σ W.root).h := by
    omega
  exact finalized_anc_obs hrun hnc ht hb hy htm hbm hz hf hX hF hXF.symm hW hstrict

end Consensus.Goldilocks.Healing.Growing

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **A window's witness places every honest finalized tip in it below an independently held
descendant** (`FrameWindow.finalized_below_descendant_at` over the shadow run, with the witness
clause on `X` in place of `floor ≤ σ(X).h` and `kindJ → J ⪯ X`). -/
theorem _root_.Consensus.Goldilocks.Generic.FrameWindow.finalized_below_descendant_at
    {lo hi : Time} {M : Nat}
    {isTop : Prop} {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {y x z : Fin sp.n} {j i c : Nat}
    (hy : y ∈ H (tr.time j)) (hx : x ∈ H (tr.time i)) (hz : z ∈ H (tr.time c))
    (hf : (H (max (tr.time j) (tr.time i)))ᶜ.ncard < 2 * sp.toParams.fg.q - sp.n)
    (hjlo : lo ≤ tr.time j) (hjhi : tr.time j ≤ hi)
    {X W : AC.Blk sp.n (List (FG.Att sp.n))} (hX : X ∈ (tr.state z c).fg.tree)
    (hwit : M - 1 ≤ ((tr.state z c).fg.σ X.root).h ∧
      (isTop → ((tr.state z c).fg.σ X.root).h = M - 1 → Anc (tr.HonestBlocksAt H) J X))
    (hW : W ∈ (tr.state x i).fg.tree) (hXW : Anc (tr.HonestBlocksAt H) X W) :
    Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F W := by
  have hjt := hrun.time_nonneg j
  have hbj : ∀ q < j, tr.time q ≤ tr.time j := fun q hq => hrun.time_mono hq.le
  have hM := hframe.M_eq y j hy hjlo hjhi
  have htop := hframe.top_iff y j hy hjlo hjhi
  have hjm := Healing.Store.hj_lt_hmax_of_reachable
    (Compose.Growing.reachable_at hrun hjt hy hbj)
  by_cases hcase : isTop ∧ ((tr.state z c).fg.σ X.root).h = M - 1
  · obtain ⟨ht, he⟩ := hcase
    have hJX := hwit.2 ht he
    have hFJ :=
      (Store.cache_invariants _ _ _ _ (Compose.Growing.reachable_at hrun hjt hy hbj)).2.2.1
    rw [hframe.root_eq y j hy hjlo hjhi ht] at hFJ
    exact (hFJ.mono (Compose.Growing.tree_held_at hjt hy hbj)).trans (hJX.trans hXW)
  · have hWh := Growing.floor_le_of_honest_ancestor_at hrun hnc hx hz hX le_rfl hW hXW
    refine Growing.finalized_below_of_hj_lt_at hrun hnc hy hx hf hW ?_
    by_cases ht : isTop
    · have hX' : M ≤ ((tr.state z c).fg.σ X.root).h := by
        have := hwit.1
        by_contra hlt
        exact hcase ⟨ht, by omega⟩
      have := htop.2 ht
      omega
    · have := mt htop.1 ht
      have := hwit.1
      omega

private theorem store_anc_of_rooted_replay
    {x : Fin sp.n} {i : Nat} {X W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hsub : (tr.state x i).fg.tree ⊆ tr.HonestBlocksAt H)
    (hroot : ∀ B ∈ (tr.state x i).fg.tree,
      (tr.state x i).fg.Anc (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) B)
    (hW : W ∈ (tr.state x i).fg.tree) (hXW : Anc (tr.HonestBlocksAt H) X W) :
    (tr.state x i).fg.Anc X W := by
  induction hXW with
  | refl => exact .refl
  | @tail B C _ edge ih =>
    rcases Relation.ReflTransGen.cases_tail (hroot C hW) with he | ⟨D, _, hd⟩
    · rw [he] at edge
      cases edge.2.2
    · obtain rfl : D = B := hcoh.1 (hsub hd.1) edge.1
        (Option.some.inj (hd.2.2.symm.trans edge.2.2))
      exact (ih hd.1).tail hd

/-- Native replay transports a witness floor across readers. Only shared-entry
agreement and height monotonicity of the receiving replay are used. -/
private theorem floor_le_of_shared_replay
    {x z : Fin sp.n} {i c : Nat} {X W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hsub : (tr.state x i).fg.tree ⊆ tr.HonestBlocksAt H)
    (hroot : ∀ B ∈ (tr.state x i).fg.tree,
      (tr.state x i).fg.Anc (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) B)
    (hheight : ∀ B C, (tr.state x i).fg.Anc B C →
      ((tr.state x i).fg.σ B.root).h ≤ ((tr.state x i).fg.σ C.root).h)
    (hshared : X ∈ (tr.state x i).fg.tree →
      (tr.state z c).fg.σ X.root = (tr.state x i).fg.σ X.root)
    (hW : W ∈ (tr.state x i).fg.tree) (hXW : Anc (tr.HonestBlocksAt H) X W) :
    ((tr.state z c).fg.σ X.root).h ≤ ((tr.state x i).fg.σ W.root).h := by
  have localAnc := store_anc_of_rooted_replay hcoh hsub hroot hW hXW
  have hX : X ∈ (tr.state x i).fg.tree := by
    by_cases he : X = W
    · exact he ▸ hW
    · exact (Anc.mem localAnc he).1
  rw [hshared hX]
  exact hheight X W localAnc

/-- Selected certificates and shared native replay transport the frame-window
witness to an independently held descendant. The top case uses cached F–J
ancestry; only the strict-height case needs certificate intersection. -/
theorem _root_.Consensus.Goldilocks.Generic.FrameWindow.finalized_below_descendant_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {lo hi : Time} {M : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    {y x z : Fin sp.n} {j i c : Nat}
    (hy : y ∈ H (tr.time j)) (hx : x ∈ H (tr.time i))
    (hjh : ∀ horizon ∈ tr.observationHorizon, tr.time j ≤ horizon)
    (hih : ∀ horizon ∈ tr.observationHorizon, tr.time i ≤ horizon)
    (hb₁ : ∀ cfg Q root k, facts.Counted y j cfg Q root k →
      facts.LiveBudget cfg (max (tr.time j) (tr.time i)))
    (hb₂ : ∀ cfg Q root k, facts.Counted x i cfg Q root k →
      facts.LiveBudget cfg (max (tr.time j) (tr.time i)))
    (hjlo : lo ≤ tr.time j) (hjhi : tr.time j ≤ hi)
    (hF : (tr.state y j).fg.F ∈ (tr.state y j).fg.tree)
    (hFJ : (tr.state y j).fg.Anc (tr.state y j).fg.F (tr.state y j).fg.J)
    (hj : (tr.state y j).fg.hj < (tr.state y j).fg.hmax)
    (hcarrier : ∃ B ∈ (tr.state y j).fg.tree,
      ((tr.state y j).fg.σ B.root).F = (tr.state y j).fg.F.root ∧
      ((tr.state y j).fg.σ B.root).hF ≤ (tr.state y j).fg.hj)
    (hroot : ∀ B ∈ (tr.state x i).fg.tree,
      (tr.state x i).fg.Anc (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) B)
    (hheight : ∀ B C, (tr.state x i).fg.Anc B C →
      ((tr.state x i).fg.σ B.root).h ≤ ((tr.state x i).fg.σ C.root).h)
    {X W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hshared : X ∈ (tr.state x i).fg.tree →
      (tr.state z c).fg.σ X.root = (tr.state x i).fg.σ X.root)
    (hwit : M - 1 ≤ ((tr.state z c).fg.σ X.root).h ∧
      (isTop → ((tr.state z c).fg.σ X.root).h = M - 1 → Anc (tr.HonestBlocksAt H) J X))
    (hW : W ∈ (tr.state x i).fg.tree) (hXW : Anc (tr.HonestBlocksAt H) X W) :
    Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F W := by
  have hM := hframe.M_eq y j hy hjlo hjhi
  have htop := hframe.top_iff y j hy hjlo hjhi
  have hsub : (tr.state y j).fg.tree ⊆ tr.HonestBlocksAt H := fun B hB =>
    ⟨y, j, tr.time j, hrun.time_nonneg j, fun k hk => hrun.time_mono hk.le, hy, hB⟩
  by_cases hcase : isTop ∧ ((tr.state z c).fg.σ X.root).h = M - 1
  · rw [hframe.root_eq y j hy hjlo hjhi hcase.1] at hFJ
    exact (hFJ.mono hsub).trans
      ((hwit.2 hcase.1 hcase.2).trans hXW)
  · have hWh := floor_le_of_shared_replay hcoh
      (fun B hB => ⟨x, i, tr.time i, hrun.time_nonneg i,
        fun k hk => hrun.time_mono hk.le, hx, hB⟩) hroot hheight hshared hW hXW
    apply Growing.finalized_below_of_hj_lt_atWith facts crossing hrun hinput hcoh hy hx
      hjh hih hb₁ hb₂ hF hcarrier hW
    by_cases ht : isTop
    · have hX' : M ≤ ((tr.state z c).fg.σ X.root).h := by
        have := hwit.1
        by_contra hlt
        exact hcase ⟨ht, by omega⟩
      have := htop.2 ht
      omega
    · have := mt htop.1 ht
      have := hwit.1
      omega

/-- **The frame geometry of a held witness at a reader's cut**: for a reader honest at its call
holding a descendant `Q` of `X` with `F ⪯ Q` and `Q` P-U viable in its store, either `X` is below
its finalized tip, or `X` and `Q` are in its frame above `F` with `Q` a P-U viable head. -/
theorem witness_frame_of_held_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i)) {ell : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt y i ell)
    {X Q : AC.Blk sp.n (List (FG.Att sp.n))} (hQt : Q ∈ ell.frame.tree)
    (hvQ : Q ∈ ell.frame.viableHeads)
    (hFQ : Anc (tr.HonestBlocksAt H) ell.frame.F Q)
    (hXQ : Anc (tr.HonestBlocksAt H) X Q) :
    Anc (tr.HonestBlocksAt H) X ell.frame.F ∨
      (Anc (tr.HonestBlocksAt H) ell.frame.F X ∧ X ∈ ell.frame.tree ∧
        ell.frame.Anc ell.frame.F X ∧ Q ∈ ell.frame.tree ∧ Q ∈ ell.frame.viableHeads ∧
        ell.frame.Anc X Q) := by
  have hr := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  have hc' := (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  have hΦ := (AC.frameIn_of_callAt hr hy hc').1
  have hsub := (AC.frameIn_of_callAt hr hy hc').2
  have hU := hac.localRun.coherent
  rcases AC.anc_total hU hFQ hXQ with hFX | hXF
  swap
  · exact Or.inl hXF
  have hXt := AC.frame_mem_of_between sp hU hΦ hsub hQt hXQ hFX
  have hXQf := ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hsub hXt hXQ hQt
  have hFt : ell.frame.F ∈ ell.frame.tree := hΦ.rooted.1
  refine Or.inr ⟨hFX, hXt, ?_, hQt, hvQ, hXQf⟩
  apply ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hsub hFt _ hXt
  exact hFX

/-- The stock call frame instantiates native held-witness geometry. -/
theorem witness_frame_of_held
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i)) {ell : ACLabel (goldilocksNode sp)}
    (hc : tr.projAC.CallAt y i ell)
    {X Q : AC.Blk sp.n (List (FG.Att sp.n))} (hQy : Q ∈ (tr.state y i).fg.tree)
    (hFQ : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F Q)
    (hv : (tr.state y i).fg.IsViable Q)
    (hXQ : Anc (tr.HonestBlocksAt H) X Q) :
    Anc (tr.HonestBlocksAt H) X ell.frame.F ∨
      (Anc (tr.HonestBlocksAt H) ell.frame.F X ∧ X ∈ ell.frame.tree ∧
        ell.frame.Anc ell.frame.F X ∧ Q ∈ ell.frame.tree ∧ Q ∈ ell.frame.viableHeads ∧
        ell.frame.Anc X Q) := by
  have ht := hrun.time_nonneg i
  have hb : ∀ q < i, tr.time q ≤ tr.time i := fun _ hq => hrun.time_mono hq.le
  have hFs := Growing.store_anc_of_honest_anc_at hrun hnc ht hb hy hFQ hQy
  have hframe := Compose.Growing.frame_of_projAC_at hrun hy hc
  apply witness_frame_of_held_atWith (Compose.Growing.goldilocks_ac_projection_from hrun hnc)
    hy hc (Q := Q)
  · rw [hframe, Node.frame_eq, Store.toFrame_tree]
    exact ⟨hQy, hFs⟩
  · rw [hframe, Node.frame_eq, Store.toFrame_viableHeads]
    exact ⟨hQy, hFs, hv⟩
  · simpa only [hframe, Node.frame_eq, Store.toFrame_F] using hFQ
  · exact hXQ

/-- In a `Generic.FrameWindow`, a held block carrying the P-U witness clause at the reader is P-U
viable in the reader's store. -/
private theorem isViable_of_frameWindow
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {lo hi : Time} {M : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))} (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i)) (hlo : lo ≤ tr.time i)
    (hhi : tr.time i ≤ hi) {Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hQy : Q ∈ (tr.state y i).fg.tree)
    (hwit : M - 1 ≤ ((tr.state y i).fg.σ Q.root).h ∧
      (isTop → ((tr.state y i).fg.σ Q.root).h = M - 1 → Anc (tr.HonestBlocksAt H) J Q)) :
    (tr.state y i).fg.IsViable Q := by
  have ht := hrun.time_nonneg i
  have hb : ∀ q < i, tr.time q ≤ tr.time i := fun _ hq => hrun.time_mono hq.le
  have hr := Compose.Growing.reachable_at hrun ht hy hb
  rw [Store.isViable_iff, hframe.M_eq y i hy hlo hhi]
  have hjm := Healing.Store.hj_lt_hmax_of_reachable hr
  have hM := hframe.M_eq y i hy hlo hhi
  have htop := hframe.top_iff y i hy hlo hhi
  rcases Nat.lt_or_ge ((tr.state y i).fg.σ Q.root).h M with hlt | hge
  · have he : ((tr.state y i).fg.σ Q.root).h = M - 1 := by have := hwit.1; omega
    refine Or.inr ⟨by omega, ?_⟩
    by_cases ht' : isTop
    · right
      have hJQ := Growing.store_anc_of_honest_anc_at hrun hnc ht hb hy (hwit.2 ht' he) hQy
      rwa [hframe.root_eq y i hy hlo hhi ht']
    · left
      have := mt htop.1 ht'
      omega
  · exact Or.inl hge

/-- Native replay geometry gives viability from the frame-window witness,
without imposing the stock transition on the projected store. -/
private theorem isViable_of_frameWindowWith
    (htime : Monotone tr.time) (hzero : ∀ i, 0 ≤ tr.time i)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {lo hi : Time} {M : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))} (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    (hlo : lo ≤ tr.time i) (hhi : tr.time i ≤ hi)
    (hj : (tr.state y i).fg.hj < (tr.state y i).fg.hmax)
    (hroot : ∀ B ∈ (tr.state y i).fg.tree,
      (tr.state y i).fg.Anc (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) B)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hQ : Q ∈ (tr.state y i).fg.tree)
    (hwit : M - 1 ≤ ((tr.state y i).fg.σ Q.root).h ∧
      (isTop → ((tr.state y i).fg.σ Q.root).h = M - 1 → Anc (tr.HonestBlocksAt H) J Q)) :
    (tr.state y i).fg.IsViable Q := by
  rw [Store.isViable_iff, hframe.M_eq y i hy hlo hhi]
  have hM := hframe.M_eq y i hy hlo hhi
  have htop := hframe.top_iff y i hy hlo hhi
  rcases Nat.lt_or_ge ((tr.state y i).fg.σ Q.root).h M with hlt | hge
  · have he : ((tr.state y i).fg.σ Q.root).h = M - 1 := by have := hwit.1; omega
    refine Or.inr ⟨by omega, ?_⟩
    by_cases ht : isTop
    · right
      rw [hframe.root_eq y i hy hlo hhi ht]
      apply store_anc_of_rooted_replay hcoh
        (fun B hB => ⟨y, i, tr.time i, hzero i, fun k hk => htime hk.le, hy, hB⟩)
        hroot hQ (hwit.2 ht he)
    · left
      have := mt htop.1 ht
      omega
  · exact Or.inl hge

/-- A selected-budget window witness. Budgets cover only certificates counted
by the actual reader. The conclusion has no population-count margin. -/
theorem windowWitness_of_frameWindowWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {lo hi : Time} {M : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → lo ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg S root k, facts.Counted y j cfg S root k → facts.LiveBudget cfg (tr.time j))
    (hcache : ∀ y j, y ∈ H (tr.time j) → lo ≤ tr.time j → tr.time j ≤ hi →
      (tr.state y j).fg.F ∈ (tr.state y j).fg.tree ∧
      (tr.state y j).fg.Anc (tr.state y j).fg.F (tr.state y j).fg.J ∧
      (tr.state y j).fg.hj < (tr.state y j).fg.hmax ∧
      ∃ B ∈ (tr.state y j).fg.tree,
        ((tr.state y j).fg.σ B.root).F = (tr.state y j).fg.F.root ∧
        ((tr.state y j).fg.σ B.root).hF ≤ (tr.state y j).fg.hj)
    (hroot : ∀ y j, y ∈ H (tr.time j) → ∀ B ∈ (tr.state y j).fg.tree,
      (tr.state y j).fg.Anc (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) B)
    (hheight : ∀ y j, y ∈ H (tr.time j) → ∀ B C, (tr.state y j).fg.Anc B C →
      ((tr.state y j).fg.σ B.root).h ≤ ((tr.state y j).fg.σ C.root).h)
    {z : Fin sp.n} {c : Nat} {Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hshared : ∀ y j, y ∈ H (tr.time j) → Q ∈ (tr.state y j).fg.tree →
      (tr.state z c).fg.σ Q.root = (tr.state y j).fg.σ Q.root)
    (hwit : M - 1 ≤ ((tr.state z c).fg.σ Q.root).h ∧
      (isTop → ((tr.state z c).fg.σ Q.root).h = M - 1 → Anc (tr.HonestBlocksAt H) J Q)) :
    ∀ y j, y ∈ H (tr.time j) → lo ≤ tr.time j → tr.time j ≤ hi →
      Q ∈ (tr.state y j).fg.tree →
      Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F Q ∧ (tr.state y j).fg.IsViable Q := by
  intro y j hy hlo hhi hQ
  have hwy : M - 1 ≤ ((tr.state y j).fg.σ Q.root).h ∧
      (isTop → ((tr.state y j).fg.σ Q.root).h = M - 1 → Anc (tr.HonestBlocksAt H) J Q) := by
    rwa [← hshared y j hy hQ]
  obtain ⟨hF, hFJ, hj, hcarrier⟩ := hcache y j hy hlo hhi
  have hb : ∀ cfg S root k, facts.Counted y j cfg S root k →
      facts.LiveBudget cfg (max (tr.time j) (tr.time j)) := by
    simpa only [max_self] using hbudget y j hy hlo hhi
  refine ⟨?_, isViable_of_frameWindowWith hrun.time_mono hrun.time_nonneg hcoh
    hframe hy hlo hhi hj (hroot y j hy) hQ hwy⟩
  have hjh : ∀ horizon ∈ tr.observationHorizon, tr.time j ≤ horizon :=
    fun _ hh => hhi.trans (hhorizon _ hh)
  exact hframe.finalized_below_descendant_atWith facts crossing hrun hinput hcoh hy hy hjh hjh hb hb
    hlo hhi hF hFJ hj hcarrier (hroot y j hy) (hheight y j hy)
    (fun _ => rfl) hwy hQ .refl

/-- A viable head at an earlier call persists through a selected frame window.
Receiving finality follows from counted certificates, not from an ancestry supplier. -/
theorem viableHead_persists_of_window_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {lo hi : Time} {M : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → lo ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg S root k, facts.Counted y j cfg S root k → facts.LiveBudget cfg (tr.time j))
    {y : Fin sp.n} {a i : Nat} (hy : y ∈ H (tr.time i)) (hai : a ≤ i)
    (halo : lo ≤ tr.time a) (hihi : tr.time i ≤ hi)
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y a ell)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hv : Q ∈ ell.frame.viableHeads) :
    Q ∈ (Node.frame (tr.state y i)).tree ∧
      (Node.frame (tr.state y i)).Anc (Node.frame (tr.state y i)).F Q ∧
      Q ∈ (Node.frame (tr.state y i)).viableHeads := by
  have htime := hrun.time_mono hai
  have hya := hrun.antitone htime hy
  have hfr := (hrun.cutLaw y a _ (Compose.projAC_callAt.mp hc) hya).1
  have hQa : Q ∈ (tr.state y a).fg.tree := by
    have h := hv
    rw [hfr, Node.frame_eq, Store.toFrame_viableHeads] at h
    exact h.1
  have hQi := geometry.tree_mono y i (tr.time i) (hrun.time_nonneg i) hihi
    (fun k hk => hrun.time_mono hk.le) hy a hai hQa
  have hwit := Growing.early_witness_viable_atWith hrun.time_mono hrun.time_nonneg hframe
    hya halo (htime.trans hihi) hfr hv
  have hshared := geometry.shared_state y a (tr.time a) y i (tr.time i)
    (hrun.time_nonneg a) (htime.trans hihi) (fun k hk => hrun.time_mono hk.le) hya
    (hrun.time_nonneg i) hihi (fun k hk => hrun.time_mono hk.le) hy Q hQa hQi
  have hwy := hwit
  rw [hshared] at hwy
  obtain ⟨hF, _, hFJ, _, _, _, hcarrier⟩ := geometry.cache y i (tr.time i)
    (hrun.time_nonneg i) hihi (fun k hk => hrun.time_mono hk.le) hy
  have hj := geometry.hj_lt_hmax y i (tr.time i) (hrun.time_nonneg i) hihi
    (fun k hk => hrun.time_mono hk.le) hy
  have hroot := (geometry.genesis y i (tr.time i) (hrun.time_nonneg i) hihi
    (fun k hk => hrun.time_mono hk.le) hy).2.2.2.2
  have hheight := fun B C hBC => (geometry.height y i (tr.time i)
    (hrun.time_nonneg i) hihi (fun k hk => hrun.time_mono hk.le) hy B C hBC).1
  have hb : ∀ cfg S root k, facts.Counted y i cfg S root k →
      facts.LiveBudget cfg (max (tr.time i) (tr.time i)) := by
    simpa only [max_self] using hbudget y i hy (halo.trans htime) hihi
  have hih : ∀ horizon ∈ tr.observationHorizon, tr.time i ≤ horizon :=
    fun _ hh => hihi.trans (hhorizon _ hh)
  have hFQ := hframe.finalized_below_descendant_atWith facts crossing hrun hinput hcoh
    hy hy hih hih hb hb (halo.trans htime) hihi hF hFJ hj hcarrier hroot hheight
    (fun _ => rfl) hwy hQi .refl
  have hvi := isViable_of_frameWindowWith hrun.time_mono hrun.time_nonneg hcoh
    hframe hy (halo.trans htime) hihi hj hroot hQi hwy
  have hlocal := geometry.lift_anc y i (tr.time i) (hrun.time_nonneg i) hihi
    (fun k hk => hrun.time_mono hk.le) hy _ _ hFQ hQi
  simp only [Node.frame_eq, Store.toFrame_tree, Store.toFrame_F,
    Store.toFrame_viableHeads]
  exact ⟨⟨hQi, hlocal⟩, Anc.restrict .refl hlocal, hQi, hlocal, hvi⟩

/-- Earlier viable frame heads enter the receiving voter tree before freeze.
The restart bound is checked at the receiving vote, with no stock FG transition. -/
theorem root_witness_of_earlier_viable_call_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {lo hi : Time} {M : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → lo ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg S root k, facts.Counted y j cfg S root k → facts.LiveBudget cfg (tr.time j))
    {y : Fin sp.n} {a i : Nat} (hy : y ∈ H (tr.time i)) (hai : a ≤ i)
    (halo : lo ≤ tr.time a) (hihi : tr.time i ≤ hi)
    {ell₀ ell : ACLabel (goldilocksNode sp)} (ha : tr.projAC.CallAt y a ell₀)
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ell e)
    (hat : tr.time a < AC.freeze sp e.msg.slot)
    (hrs : ∀ r ≤ i, tr.projAC.RestartAt y r → tr.time r < AC.freeze sp e.msg.slot)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hv : Q ∈ ell₀.frame.viableHeads) :
    Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot ∧
      Q ∈ ell.frame.viableHeads ∧ ell.frame.Anc ell.frame.F Q := by
  obtain ⟨hQi, hFQ, hvi⟩ := viableHead_persists_of_window_atWith facts crossing hrun hinput
    hcoh hframe geometry hhorizon hbudget hy hai halo hihi ha hv
  have hfr := (hrun.cutLaw y i _ (Compose.projAC_callAt.mp hc.1) hy).1
  rw [← hfr] at hQi hFQ hvi
  have hr := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  have ha' := (Trace.upTo_callAt _).mpr ⟨hac.localRun.time_mono hai, ha⟩
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hQt := (AC.frameIn_of_callAt hr hy ha').1.viableHeads_subset hv
  refine ⟨⟨hQi, Or.inl ?_⟩, hvi, hFQ⟩
  exact AC.readPoint_blockStamp_lt_of_earlier_frame hr hac.vstart hy ha' hc' hQt hQi hat
    (fun r hr hrestart => hrs r hr (ACTrace.upTo_restartAt.mp hrestart).2)

/-- Native store geometry and selected crossing discharge old-lock receiving witnesses.
The AC prefix is retained at the actual receiving vote. -/
theorem live_old_lock_witness_of_window_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {s₀ : Nat} {hi : Time} {M : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → sp.ts s₀ ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg S root k, facts.Counted y j cfg S root k → facts.LiveBudget cfg (tr.time j))
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hihi : tr.time i ≤ hi)
    (hrs : ∀ r ≤ i, tr.projAC.RestartAt y r → tr.time r < AC.freeze sp e.msg.slot)
    (hwarm : s₀ + sp.k ≤ e.msg.slot) (hpos : 0 < e.msg.slot)
    {l : AC.Lock} (hl : l ∈ AC.liveLocks sp e.readPoint.locks ell.frame (tr.time i))
    (hold : l.slot < e.msg.slot)
    {L : AC.Blk sp.n (List (FG.Att sp.n))} (hL : L ∈ ell.frame.tree)
    (hLr : L.root = l.block) (hstrict : ¬ Anc (tr.HonestBlocksAt H) L ell.frame.F) :
    ∃ Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
      Q ∈ ell.frame.viableHeads ∧ ell.frame.Anc L Q := by
  have hr := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  rw [← RunTrace.upTo_projAC] at hr hc'
  have hfr := (hrun.cutLaw y i _ (Compose.projAC_callAt.mp hc.1) hy).1
  refine PU.live_old_lock_witness_withPersistence hr hac.vstart hy hc' ?_ ?_ ?_
    hwarm hpos hl hold hL hLr hstrict
  · intro a hai ell₀ ha
    rw [RunTrace.upTo_projAC] at ha
    have ha' := (Trace.upTo_callAt _).mp ha
    have hya := hrun.antitone (hrun.time_mono hai) hy
    have hfa := (hrun.cutLaw y a _ (Compose.projAC_callAt.mp ha'.2) hya).1
    rw [hfa, hfr, Node.frame_eq, Node.frame_eq, Store.toFrame_F, Store.toFrame_F]
    exact geometry.F_mono y i (tr.time i) (hrun.time_nonneg i) hihi
      (fun k hk => hrun.time_mono hk.le) hy a hai
  · intro a hai ell₀ ha halo Q hv
    rw [RunTrace.upTo_projAC] at ha
    obtain ⟨hQt, -, hvQ⟩ := viableHead_persists_of_window_atWith facts crossing hrun hinput
      hcoh hframe geometry hhorizon hbudget hy hai halo hihi
      ((Trace.upTo_callAt _).mp ha).2 hv
    rw [← hfr] at hQt hvQ
    exact ⟨hQt, hvQ⟩
  · intro r hri hrestart
    rw [RunTrace.upTo_projAC] at hrestart
    exact hrs r hri (ACTrace.upTo_restartAt.mp hrestart).2

/-- **A witness of a window**: every honest reader of the window holding `Q`, with the fault
margin at its cut, has `F ⪯ Q` and `Q` P-U viable in its store. Supplied by the P-U window and
witness (`windowWitness_of_frameWindow'`) and by the stock window and witness
(`windowWitness_of_stock`); the early-witness family reads only this. -/
structure WindowWitness (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (lo hi : Time) (Q : AC.Blk sp.n (List (FG.Att sp.n))) : Prop where
  held : ∀ y j, y ∈ H (tr.time j) → lo ≤ tr.time j → tr.time j ≤ hi →
    (H (tr.time j))ᶜ.ncard < 2 * sp.toParams.fg.q - sp.n → Q ∈ (tr.state y j).fg.tree →
    Anc (tr.HonestBlocksAt H) (tr.state y j).fg.F Q ∧ (tr.state y j).fg.IsViable Q

/-- Restricting the interval keeps a window witness. -/
theorem WindowWitness.mono {lo hi lo' hi' : Time} {Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : WindowWitness tr H lo hi Q) (hl : lo ≤ lo') (hh : hi' ≤ hi) :
    WindowWitness tr H lo' hi' Q :=
  ⟨fun y j hy h₁ h₂ => h.held y j hy (hl.trans h₁) (h₂.trans hh)⟩

/-- The P-U witness clause of a held block is a witness of a `Generic.FrameWindow`. -/
theorem windowWitness_of_frameWindow
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {lo hi : Time} {M : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))} (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    {z : Fin sp.n} {c : Nat} (hz : z ∈ H (tr.time c)) {Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hQ : Q ∈ (tr.state z c).fg.tree)
    (hwit : M - 1 ≤ ((tr.state z c).fg.σ Q.root).h ∧
      (isTop → ((tr.state z c).fg.σ Q.root).h = M - 1 → Anc (tr.HonestBlocksAt H) J Q)) :
    WindowWitness tr H lo hi Q := by
  refine ⟨fun y j hy hlo hhi hm hQy => ?_⟩
  have hwy : M - 1 ≤ ((tr.state y j).fg.σ Q.root).h ∧
      (isTop → ((tr.state y j).fg.σ Q.root).h = M - 1 → Anc (tr.HonestBlocksAt H) J Q) := by
    rwa [← Growing.σ_eq_honest_at hrun hnc (hrun.time_nonneg c)
      (fun _ hq => hrun.time_mono hq.le) hz (hrun.time_nonneg j)
      (fun _ hq => hrun.time_mono hq.le) hy hQ hQy]
  exact ⟨hframe.finalized_below_descendant_at hrun hnc hy hy hy (by rwa [max_self]) hlo hhi
      hQy hwy hQy .refl,
    isViable_of_frameWindow hrun hnc hframe hy hlo hhi hQy hwy⟩

end Consensus.Goldilocks.Healing

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)
open Consensus.Goldilocks.Healing.Growing (ResetService CatchRun NoRestartAfter
  CommitteeHalfUpTo)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State} {hold : Time}

/-- A retained viable witness propagates a previous-slot vote batch through
native casts independently of the certificate rule supplying the witness. -/
theorem unanimous_next_votes_of_windowWitness_atWith
    {acini : Fin sp.n → AC.ACState sp.n} {K : AC.CommitteeDict sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {g b : Time} {m : Nat}
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts m + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < gbar g + 2 * sp.Δ)
    (hg : gbar g ≤ sp.ts m)
    (hPK : AC.CommitteePAt K tr.projAC H) (hTK : AC.CommitteeTAt K tr.projAC H)
    (hsize : ∀ s, (K.committee s).ncard = sp.committeeSize)
    {X Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hXQ : Anc (tr.HonestBlocksAt H) X Q)
    (hheld : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = m + 1 → tr.time i ≤ b →
      Q ∈ ell.frame.viableHeads ∧ Anc (tr.HonestBlocksAt H) ell.frame.F Q ∧
        e.readPoint.blockStamp Q.root < AC.ETime.of (AC.freeze sp (m + 1)))
    (hG : ∀ x j e, x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j e →
      tr.time j ≤ b → e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X)
    (hbatch : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = m + 1 → tr.time i ≤ b →
      (∀ x ∈ K.committee m ∩ H (tr.time i), ∃ q e',
        AC.VoteAt tr.projAC x q e' ∧ e'.msg.slot = m ∧ tr.time q ≤ sp.ts m + sp.Δ) ∧
      AC.FaultBoundK K m tr.projAC (H (tr.time i)) (tr.time i) ∧
      2 * (K.committee (m + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize) :
    ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
      e.msg.slot = m + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X := by
  apply UnanimousStep.next_votes_extend_of_viable_atWith hac
  · intro y i ell e hy hc hs hib _
    obtain ⟨hvQ, hFQ, hstamp⟩ := hheld y i ell e hy hc hs hib
    have hr := hac.upTo (hac.localRun.time_nonneg i)
    have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
    have hframe := (AC.frameIn_of_callAt hr.localRun hy hc'.1).1
    rcases Healing.witness_frame_of_held_atWith hac hy hc.1
      (hframe.viableHeads_subset hvQ) hvQ hFQ hXQ with hXF | ⟨hFX, -, hrootX, hQt, _, hXQf⟩
    · exact Or.inl hXF
    have hQdom : Q ∈ AC.voterBlockTree sp e.readPoint ell.frame (m + 1) :=
      ⟨hQt, Or.inl hstamp⟩
    have hdom := AC.voterBlockTree_ancU hr.localRun.toU hr.vstart hy hc'
    rw [hs] at hdom
    exact Or.inr ⟨hFX, Or.inl (Frame.mem_viableTree_iff.mpr
      ⟨hdom Q hQdom X hXQf, hrootX, Q, hQdom, hvQ, hXQf⟩)⟩
  · intro y i ell e hy hc hs hib hFX hV ih
    obtain ⟨hvotes, hf, hf1⟩ := hbatch y i ell e hy hc hs hib
    exact UnanimousStep.next_vote_of_batch_atWith hac hsync hcatch hG hg hPK hTK hsize
      hy hc hs hib hvotes hf hf1 hFX hV ih

/-- Prior votes extending a prefix propagate through a window witness to the next slot's votes. -/
theorem unanimous_next_votes_of_windowWitness_at {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time}
    (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ sp.n - 1)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    {m : Nat} (hm : gbar g + 4 * sp.Δ ≤ sp.ts m)
    (hmb : sp.ts (m + 1 : Nat) + sp.Δ ≤ b)
    {X Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hW : Healing.WindowWitness tr H (sp.ts m) (sp.ts (m + 1 : Nat) + sp.Δ) Q)
    (hXQ : Anc (tr.HonestBlocksAt H) X Q)
    (hheld : ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e →
      e.msg.slot = m + 1 → Q ∈ (tr.state y i).fg.tree ∧
        e.readPoint.blockStamp Q.root < AC.ETime.of (AC.freeze sp (m + 1)))
    (hG : ∀ x i e, x ∈ H (tr.time i) → AC.VoteAt tr.projAC x i e →
      e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X)
    (hK : CommitteeHalfUpTo tr H K g b) :
    ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e →
      e.msg.slot = m + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X := by
  have hΔ := sp.toParams.hΔ
  have ht := AC.ts_succ (sp := sp) m
  have hgm : gbar g ≤ sp.ts m := by linarith
  have htime {y i ell e} (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ell e)
      (hs : e.msg.slot = m + 1) : sp.ts (m + 1 : Nat) ≤ tr.time i ∧
      tr.time i ≤ sp.ts (m + 1 : Nat) + sp.Δ := by
    refine ⟨(AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).2
      (by rw [← (Compose.Growing.castAt_spec_at hrun hnc hy hc).2.1, hs]), ?_⟩
    simpa only [hs] using (Compose.Growing.cast_head_fcRoot_at hrun hnc hy hc).2
  have hnext := unanimous_next_votes_of_windowWitness_atWith
    (Compose.Growing.goldilocks_ac_projection_from hrun hnc)
    (KernelProof.service_syncACAt hrun hsvc le_rfl)
    (fun _ _ _ hw ha ht _ _ _ hy hc hi hanc =>
      KernelProof.service_catch_at hrun hcatch hw ha ht hy hc hi hanc)
    hgm hK.facts.hP (hK.facts.committeeTAt hrun hnc) hK.facts.hsize hXQ
    (hheld := fun y i ell e hy hc hs hib => by
      obtain ⟨hlo, hhi⟩ := htime hy hc hs
      obtain ⟨hQy, hstamp⟩ := hheld y i e hy ⟨ell, hc⟩ hs
      have hmargin := sp.toParams.fg.faults_lt_quorum_margin (hf _ (hrun.time_nonneg i) hib)
      obtain ⟨hFQ, hvy⟩ := hW.held y i hy (by linarith) hhi hmargin hQy
      have hframe := Compose.Growing.frame_of_projAC_at hrun hy hc.1
      refine ⟨?_, ?_, hstamp⟩
      · rw [hframe, Node.frame_eq, Store.toFrame_viableHeads]
        exact ⟨hQy, Growing.store_anc_of_honest_anc_at hrun hnc (hrun.time_nonneg i)
          (fun _ hq => hrun.time_mono hq.le) hy hFQ hQy, hvy⟩
      · simpa only [hframe, Node.frame_eq, Store.toFrame_F] using hFQ)
    (hG := fun x j e hx hv _ hs => hG x j e hx hv hs)
    (hbatch := fun y i ell e hy hc hs hib => by
      have h0 := hrun.time_nonneg i
      have hlo := (htime hy hc hs).1
      have hS := hK.healthy_base_before_at hrun hnc hsvc hawake hf hcatch h0 hib
      refine ⟨?_, ?_, hK.cs2 (m + 1) (by linarith) (by linarith) _ h0 hib⟩
      · intro x hx
        obtain ⟨j, e', hv, hj, htj⟩ := AC.honest_votes_in_slot_before hS hm (by linarith)
          (fun z hz r _ hrs => by
            obtain ⟨hrd, hrs⟩ := (ACTrace.upTo_restartAt (A := AC.goldilocksAC sp _)).mp hrs
            rw [AC.ts_sub_one]
            exact (hnr z r (hrun.antitone hrd hz) (Compose.projAC_restartAt.mp hrs)).trans
              (by linarith)) x hx.2 hx.1
        exact ⟨j, e', (AC.upTo_voteAt.mp hv).2, hj, htj⟩
      · refine Healing.Growing.KernelProof.faultBoundK_of_service_at hK hrun hawake hnr hgm
          (by linarith) h0 ?_ hib
        rw [← (Compose.Growing.castAt_spec_at hrun hnc hy hc).2.1, hs]
        simpa using hgm)
  intro y i e hy hv hs
  obtain ⟨ell, hc⟩ := hv
  exact hnext y i e hy ⟨ell, hc⟩ ((htime hy hc hs).2.trans hmb) hs

/-- A native proposal reads the retained viable witness and delivered honest batch. -/
theorem
    _root_.Consensus.Goldilocks.Shadow.PU.Growing.unanimous_next_proposal_of_windowWitness_atWith
    {acini : Fin sp.n → AC.ACState sp.n} {K : AC.CommitteeDict sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {m : Nat} {X Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hXQ : Anc (tr.HonestBlocksAt H) X Q)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hti : tr.time i = sp.ts (m + 1 : Nat))
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay))
    (hvQ : Q ∈ ell.frame.viableHeads)
    (hFQ : Anc (tr.HonestBlocksAt H) ell.frame.F Q)
    (hf : 2 * (K.committee m ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hhalf : sp.committeeSize ≤ 2 * {x | x ∈ H (tr.time i) ∧ ∃ j e,
      AC.VoteAt (tr.projAC.upTo (tr.time i)) x j e ∧ e.msg.slot = m}.ncard)
    (hG : ∀ x j e, x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j e →
      tr.time j ≤ tr.time i → e.msg.slot = m →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg X)
    (hK : ∀ v ∈ (tr.projAC.state y i).pool m, v.val ∈ K.committee m)
    (hP : ∀ x ∈ H (tr.time i), ∀ j e, AC.VoteAt tr.projAC x j e →
      tr.time j ≤ tr.time i → e.msg.slot = m → ∀ head ∈ tr.HonestBlocksAt H,
      head.root = e.msg.head → Anc (tr.HonestBlocksAt H) ell.frame.F head →
      AC.HeldAtProposal (tr.projAC.state y i) ell.frame m e.msg)
    (hhigh : AC.HighLocksCompatible (tr.HonestBlocksAt H)
      (tr.projAC.state y i) (tr.time i) m X) :
    Anc (tr.HonestBlocksAt H) X d.head := by
  have hr : AC.ACRun proposer (tr.projAC.upTo (tr.time i)) (H (tr.time i))
      (tr.HonestBlocksAt H) acini := hac.upTo (hac.localRun.time_nonneg i)
  have hc' : (tr.projAC.upTo (tr.time i)).CallAt y i ell :=
    (Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩
  have hstate : (tr.projAC.upTo (tr.time i)).state y i = tr.projAC.state y i :=
    Trace.upTo_state tr.projAC y fun _ hk => hac.localRun.time_mono hk.le
  have hframe := (AC.frameIn_of_callAt hr.localRun hy hc').1
  rcases Healing.witness_frame_of_held_atWith hac hy hc
    (hframe.viableHeads_subset hvQ) hvQ hFQ hXQ with hXF | ⟨hFX, hXt, hrootX, hQt, _, hXQf⟩
  · exact hXF.trans (UnanimousStep.proposal_extends_finalized_atWith hac hy hc hd)
  apply AC.batch_proposal hr hf hhalf (B := X)
    (fun x hx j e hv hs => by
      obtain ⟨hji, hv⟩ := AC.upTo_voteAt.mp hv
      exact hG x j e (hac.localRun.antitone hji hx) hv hji hs)
    hy hc' (by rwa [hstate]) (AC.proposal_slot hti)
    (by change (AC.acProposal sp ((tr.projAC.upTo (tr.time i)).state y i)
          ell.frame (tr.time i)).2 = some (d, pay)
        rwa [hstate])
    ⟨hXt, Or.inl (Frame.mem_viableTree_iff.mpr ⟨hXt, hrootX, Q, hQt, hvQ, hXQf⟩)⟩
  · intro x hx j e hv hs
    obtain ⟨hji, hv⟩ := AC.upTo_voteAt.mp hv
    rw [hstate]
    obtain ⟨head, hh, hr, hXHead⟩ := hG x j e (hac.localRun.antitone hji hx) hv hji hs
    exact hP x hx j e hv hji hs head hh hr (hFX.trans hXHead)
  · change AC.HighLocksCompatible (tr.HonestBlocksAt H)
      ((tr.projAC.upTo (tr.time i)).state y i) (tr.time i) m X
    rwa [hstate]

/-- The same prefix reaches an actual next-slot proposal head through a window witness. -/
theorem _root_.Consensus.Goldilocks.Shadow.PU.Growing.unanimous_next_proposal_of_windowWitness_at
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time}
    (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ sp.n - 1)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    {m : Nat} (hm : gbar g + 4 * sp.Δ ≤ sp.ts m)
    (hmb : sp.ts (m + 1 : Nat) + sp.Δ ≤ b)
    {X Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hW : Healing.WindowWitness tr H (sp.ts m) (sp.ts (m + 1 : Nat) + sp.Δ) Q)
    (hXQ : Anc (tr.HonestBlocksAt H) X Q)
    (hG : ∀ x j e, x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j e →
      e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hcall : ell.call = .proposal) (hti : tr.time i = sp.ts (m + 1 : Nat))
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay))
    (hQy : Q ∈ (tr.state y i).fg.tree) (hK : CommitteeHalfUpTo tr H K g b) :
    Anc (tr.HonestBlocksAt H) X d.head := by
  have hmono := hrun.time_mono
  have hΔ := sp.toParams.hΔ
  have hts : sp.ts (m + 1 : Nat) = sp.ts m + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hgm : gbar g ≤ sp.ts m := by linarith
  have ht0 := hrun.time_nonneg i
  have hib : tr.time i ≤ b := by linarith
  have hlo : sp.ts m ≤ tr.time i := by linarith
  have hhi : tr.time i ≤ sp.ts (m + 1 : Nat) + sp.Δ := by linarith
  have subU := RunTrace.honestBlocks_upTo_subset hmono (H := H) ht0
  have hS := hK.healthy_base_before_at hrun hnc hsvc hawake hf hcatch ht0 hib
  have hr := hS.run.localRun
  have hcp : (tr.projAC.upTo (tr.time i)).CallAt y i ell :=
    (Trace.upTo_callAt tr.projAC).mpr ⟨le_rfl, hc⟩
  have hst : (tr.projAC.upTo (tr.time i)).state y i = tr.projAC.state y i :=
    Trace.upTo_state tr.projAC y fun _ hk => hmono hk.le
  have hdp : (AC.acProposal sp ((tr.projAC.upTo (tr.time i)).state y i) ell.frame
      ((tr.projAC.upTo (tr.time i)).time i)).2 = some (d, pay) := by
    rw [hst]; exact hd
  have hmargin := sp.toParams.fg.faults_lt_quorum_margin (hf _ ht0 hib)
  obtain ⟨hFQy, hvy⟩ := hW.held y i hy hlo hhi hmargin hQy
  rcases Healing.witness_frame_of_held hrun hnc hy hc hQy hFQy hvy hXQ
    with hXF | ⟨hFX, hXt, hrootX, hQt, hvQ, hXQf⟩
  · exact hXF.trans (UnanimousStep.proposal_extends_finalized_at hrun hnc hy hc hd)
  have hG' : ∀ x ∈ H (tr.time i), ∀ j e', AC.VoteAt (tr.projAC.upTo (tr.time i)) x j e' →
      e'.msg.slot = m → AC.VoteExtends ((tr.upTo (tr.time i)).HonestBlocks (H (tr.time i)))
        e'.msg X := by
    intro x hx j e' hv' hs'
    obtain ⟨hjd, hv''⟩ := AC.upTo_voteAt.mp hv'
    exact Compose.Growing.voteExtends_upTo hrun hnc ht0 hx
      (by simpa only [RunTrace.upTo_projAC] using hv')
      (hG x j e' (hrun.antitone hjd hx) hv'' hs')
  have hrelay : ∀ x ∈ H (tr.time i), ∀ k ev, AC.VoteAt (tr.projAC.upTo (tr.time i)) x k ev →
      ev.msg.slot = m → ∀ B ∈ (tr.upTo (tr.time i)).HonestBlocks (H (tr.time i)),
        B.root = ev.msg.head →
        Anc ((tr.upTo (tr.time i)).HonestBlocks (H (tr.time i))) ell.frame.F B := by
    intro x hx k ev hv' hs' B hB hBr
    obtain ⟨W, hW, hWr, hXW⟩ := hG' x hx k ev hv' hs'
    obtain rfl : B = W := hr.coherent.1 hB hW (hBr.trans hWr.symm)
    exact RunTrace.anc_upTo_of_right hrun.toLocalRun hnc ht0 hB (hFX.trans (hXW.mono subU))
  have hrestart : ∀ k, ACTrace.RestartAt (tr.projAC.upTo (tr.time i)) y k →
      tr.time k ≤ gbar g := by
    intro k hk
    obtain ⟨hkd, hk⟩ := (ACTrace.upTo_restartAt (A := AC.goldilocksAC sp _)).mp hk
    exact hnr y k (hrun.antitone hkd hy) (Compose.projAC_restartAt.mp hk)
  have hdl : ∀ k ≤ i, ∀ t, gbar g ≤ t →
      ACTrace.deadline (A := AC.goldilocksAC sp _) (tr.projAC.upTo (tr.time i)) y k t ≤
        max t (sp.ts m) + sp.Δ :=
    fun _ _ t _ => Compose.ac_deadline_le_of_restarts (a := sp.ts m)
      (fun r _ hrs => (hrestart r hrs).trans hgm) t
  have hrs : ∀ k ≤ i, ACTrace.RestartAt (tr.projAC.upTo (tr.time i)) y k →
      (tr.projAC.upTo (tr.time i)).time k < sp.ts m :=
    fun k _ hk => (hrestart k hk).trans_lt (by linarith)
  have hhalf := AC.honest_voters_half_before hS hm (show sp.ts m + sp.Δ ≤ tr.time i by linarith)
    (fun x hx r _ hrest => by
      obtain ⟨hrd, hrest⟩ := (ACTrace.upTo_restartAt (A := AC.goldilocksAC sp _)).mp hrest
      rw [AC.ts_sub_one]
      exact (hnr x r (hrun.antitone hrd hx) (Compose.projAC_restartAt.mp hrest)).trans
        (by linarith))
  have hhalf' : sp.committeeSize ≤ 2 * {x | x ∈ H (tr.time i) ∧ ∃ j e',
      AC.VoteAt (tr.projAC.upTo (tr.time i)) x j e' ∧ e'.msg.slot = m}.ncard := by
    have hle := Set.ncard_le_ncard (s := {x | x ∈ H (tr.time i) ∧ ∃ j e',
      AC.VoteAt (tr.projAC.upTo (tr.time i)) x j e' ∧ e'.msg.slot = m ∧
        (tr.projAC.upTo (tr.time i)).time j ≤ sp.ts m + sp.Δ})
      (t := {x | x ∈ H (tr.time i) ∧ ∃ j e',
        AC.VoteAt (tr.projAC.upTo (tr.time i)) x j e' ∧ e'.msg.slot = m})
      (by rintro x ⟨hx, j, e', hv', hs', _⟩; exact ⟨hx, j, e', hv', hs'⟩)
    omega
  have hpre := hrun.upTo ht0
  refine (AC.batch_proposal hS.run (K := K) (hS.cs2 m hgm (by linarith)) hhalf' hG' hy hcp
    (fun v hv => hS.hP.1 y hy i m v hv) (AC.proposal_slot hti) hdp
    ⟨hXt, Or.inl (Frame.mem_viableTree_iff.mpr ⟨hXt, hrootX, Q, hQt, hvQ, hXQf⟩)⟩
    ?_ ?_).mono subU
  · intro x hx k e hv hs
    obtain ⟨W, hW, hWr, -, hp, -, hb⟩ := AC.late_vote_held_of_frame_before hS hy hcp hm
      (show sp.ts m + 2 * sp.Δ ≤ tr.time i by linarith) le_rfl hdl hrs hx hv hs
      (hrelay x hx k e hv hs)
    exact AC.heldAtProposal_iff.mpr ⟨Or.inl hp, W, hW, hWr, hWr ▸ lt_trans hb
      (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))⟩
  · apply AC.highLocksCompatible_iff.mpr
    intro l hl _ hlm L hL hLr
    have hl' : l ∈ ((tr.upTo (tr.time i)).state y i).ac.locks := by
      have h := Compose.projAC_state hpre.toLocalRun hy i
      rw [RunTrace.upTo_projAC] at h
      rwa [h] at hl
    have hls := Compose.proposal_locks_slot_of hpre (hnc.upTo _) hy
      (by rw [RunTrace.upTo_projAC]; exact hcp) hcall
      (by rw [RunTrace.upTo_projAC]; exact hdp) hti (by rw [RunTrace.upTo_projAC]; exact hS.hP)
      (hS.cs2 (m + 1) (by linarith) (by linarith)) l hl'
    have heq : l.slot = m := by omega
    obtain ⟨O, hLO, a, CV, hopt⟩ := AC.proposal_high_lockU hr.toU hS.run.vstart hy hti hl hlm hL hLr
    rw [heq] at hopt
    rcases AC.optimisticLock_compatibleU hS.run.toU K hS.hP hy hopt (hS.cs2 m hgm (by linarith))
        hG' with hOX | hXO
    · exact Or.inl (hLO.trans hOX)
    · exact AC.anc_total hr.coherent hLO hXO

/-- Native service propagates a viable window witness through successive vote batches.
All receiving observations use their own historical honesty and committee budget. -/
theorem _root_.Consensus.Goldilocks.Shadow.PU.Growing.later_heads_of_windowWitness_atWith
    {acini : Fin sp.n → AC.ACState sp.n} {K : AC.CommitteeDict sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt K tr.projAC H) (hTK : AC.CommitteeTAt K tr.projAC H)
    (hsize : ∀ s, (K.committee s).ncard = sp.committeeSize)
    {g b : Time} {s N : Nat} {X Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hg : gbar g ≤ sp.ts s) (hXQ : Anc (tr.HonestBlocksAt H) X Q)
    (hsync : ∀ m, s + 1 ≤ m → m + 1 ≤ N →
      SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
        g (sp.ts m + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < gbar g + 2 * sp.Δ)
    (hbase : ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
      e.msg.slot = s + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X)
    (hheld : ∀ m, s + 1 ≤ m → m + 1 ≤ N → ∀ y i ell e,
      y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e → e.msg.slot = m + 1 →
      tr.time i ≤ b → Q ∈ ell.frame.viableHeads ∧
        Anc (tr.HonestBlocksAt H) ell.frame.F Q ∧
        e.readPoint.blockStamp Q.root < AC.ETime.of (AC.freeze sp (m + 1)))
    (hbatch : ∀ m, s + 1 ≤ m → m + 1 ≤ N → ∀ y i ell e,
      y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e → e.msg.slot = m + 1 →
      tr.time i ≤ b →
      (∀ x ∈ K.committee m ∩ H (tr.time i), ∃ q e',
        AC.VoteAt tr.projAC x q e' ∧ e'.msg.slot = m ∧ tr.time q ≤ sp.ts m + sp.Δ) ∧
      AC.FaultBoundK K m tr.projAC (H (tr.time i)) (tr.time i) ∧
      2 * (K.committee (m + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hproposal : ∀ m, s + 1 ≤ m → m + 1 ≤ N → ∀ y i ell,
      y ∈ H (tr.time i) → tr.projAC.CallAt y i ell → ell.call = .proposal →
      tr.time i = sp.ts (m + 1 : Nat) → tr.time i ≤ b →
      Q ∈ ell.frame.viableHeads ∧ Anc (tr.HonestBlocksAt H) ell.frame.F Q ∧
      (∀ k < i, ∀ C CV, ¬ AC.OptimisticLockAt tr.projAC y k (m + 1) C CV) ∧
      2 * (K.committee m ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize ∧
      sp.committeeSize ≤ 2 * {x | x ∈ H (tr.time i) ∧ ∃ j e,
        AC.VoteAt (tr.projAC.upTo (tr.time i)) x j e ∧ e.msg.slot = m}.ncard ∧
      (∀ v ∈ (tr.projAC.state y i).pool m, v.val ∈ K.committee m) ∧
      (∀ x ∈ H (tr.time i), ∀ j e, AC.VoteAt tr.projAC x j e →
        tr.time j ≤ tr.time i → e.msg.slot = m →
        AC.HeldAtProposal (tr.projAC.state y i) ell.frame m e.msg)) :
    ∀ r, s + 1 ≤ r → r ≤ N →
      (∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ b →
        e.msg.slot = r → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X) ∧
      (s + 2 ≤ r → ∀ y i ell, y ∈ H (tr.time i) → tr.projAC.CallAt y i ell →
        ell.call = .proposal → tr.time i = sp.ts r → tr.time i ≤ b → ∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
          Anc (tr.HonestBlocksAt H) X d.head) := by
  apply UnanimousStep.later_heads_of_step hbase
  intro m hsm hmN hprior
  have hgm : gbar g ≤ sp.ts m := hg.trans ((AC.ts_le_iff sp).mpr (by omega))
  have hv := unanimous_next_votes_of_windowWitness_atWith hac (hsync m hsm hmN) hcatch hgm
    hPK hTK hsize hXQ (hheld m hsm hmN) hprior (hbatch m hsm hmN)
  refine ⟨hv, ?_⟩
  intro y i ell hy hc hcall hti hib d pay hd
  obtain ⟨hvQ, hFQ, hno, hf, hhalf, hpool, hP⟩ :=
    hproposal m hsm hmN y i ell hy hc hcall hti hib
  have hG : ∀ x j e, x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j e →
      tr.time j ≤ tr.time i → e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X :=
    fun x j e hx hv hj hs => hprior x j e hx hv (hj.trans hib) hs
  exact Shadow.PU.Growing.unanimous_next_proposal_of_windowWitness_atWith hac hXQ hy hc hti
    hd hvQ hFQ hf hhalf hG hpool (fun x hx j e hv hj hs _ _ _ _ => hP x hx j e hv hj hs)
    (UnanimousStep.proposal_high_locks_compatible_atWith hac hPK hy hti hno hf hG)

/-- An early window witness propagates its prefix to later honest calls, from a window witness
and the finalized tips below the witness. -/
theorem _root_.Consensus.Goldilocks.Shadow.PU.Growing.later_heads_of_windowWitness_at
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time}
    (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ sp.n - 1)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    {s N : Nat} (hm : gbar g ≤ sp.ts s) (hmb : sp.ts N + sp.Δ ≤ b)
    {X Q : AC.Blk sp.n (List (FG.Att sp.n))}
    {w : Fin sp.n} {a : Nat} (hw : w ∈ H (tr.time a)) (hat : tr.time a < sp.ts s + 2 * sp.Δ)
    {ellw : ACLabel (goldilocksNode sp)} (hcw : tr.projAC.CallAt w a ellw)
    (hQw : Q ∈ ellw.frame.tree)
    (hW : Healing.WindowWitness tr H (sp.ts s) (sp.ts N + sp.Δ) Q)
    (hfin : ∀ y i, y ∈ H (tr.time i) → sp.ts s ≤ tr.time i → tr.time i ≤ sp.ts N + sp.Δ →
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F Q)
    (hXQ : Anc (tr.HonestBlocksAt H) X Q)
    (hbase : ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e →
      e.msg.slot = s + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X)
    (hK : CommitteeHalfUpTo tr H K g b) :
    ∀ r, s + 1 ≤ r → r ≤ N →
      (∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → e.msg.slot = r →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg X) ∧
      (s + 2 ≤ r → ∀ y i ell, y ∈ H (tr.time i) → tr.projAC.CallAt y i ell →
        ell.call = .proposal → tr.time i = sp.ts r → ∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
          Anc (tr.HonestBlocksAt H) X d.head) := by
  have hΔ := sp.toParams.hΔ
  have hts {p q : Nat} (hpq : p ≤ q) : sp.ts p ≤ sp.ts q :=
    (AC.ts_le_iff sp).2 (by exact_mod_cast hpq)
  have hsstep := AC.ts_succ s (sp := sp)
  have hFst {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
      {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell) :
      ell.frame.F = (tr.state y i).fg.F := by
    rw [Compose.Growing.frame_of_projAC_at hrun hy hc, Node.frame_eq, Store.toFrame_F]
  have hQ : Q ∈ (tr.state w a).fg.tree := by
    rw [Compose.Growing.frame_of_projAC_at hrun hw hcw, Node.frame_eq, Store.toFrame_tree] at hQw
    exact hQw.1
  have hvt {y : Fin sp.n} {i : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
      (hy : y ∈ H (tr.time i)) (hv : AC.VoteAt tr.projAC y i e) :
      tr.time i ≤ sp.ts e.msg.slot + sp.Δ := by
    obtain ⟨ell, hc⟩ := hv
    simpa only using (Compose.Growing.cast_head_fcRoot_at hrun hnc hy hc).2
  have hstep := Healing.Growing.UnanimousStep.later_heads_of_step (s := s + 1) (N := N)
    (b := sp.ts N + sp.Δ) (P := X) (fun y i e hy hv _ hs => hbase y i e hy hv hs)
    (fun m hsm hmN hprior => by
      have ht := hts (show m + 1 ≤ N by omega)
      have hms := hts (show s ≤ m by omega)
      have hwarm : gbar g + 4 * sp.Δ ≤ sp.ts m := by
        have := hts (show s + 1 ≤ m by omega)
        linarith only [hm, this, hsstep]
      have hprior' : ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e →
          e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X :=
        fun y i e hy hv hs => hprior y i e hy hv
          (by have h := hvt hy hv; rw [hs] at h; linarith only [h, hts (show m ≤ N by omega)])
          hs
      have hwin := hW.mono (hts (show s ≤ m by omega))
        (show sp.ts (m + 1 : Nat) + sp.Δ ≤ sp.ts N + sp.Δ by linarith only [ht])
      have hfinal {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
          (hlo : sp.ts s ≤ tr.time i) (hhi : tr.time i ≤ sp.ts N + sp.Δ) :
          Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F Q := hfin y i hy hlo hhi
      have hvotes := unanimous_next_votes_of_windowWitness_at hrun hnc hsvc hawake hf hcatch hnr
        hwarm (by linarith only [ht, hmb]) hwin hXQ ?_ hprior' hK
      · refine ⟨fun y i e hy hv _ hs => hvotes y i e hy hv hs, ?_⟩
        intro y i ell hy hc hcall hti _ d pay hd
        have hlo : sp.ts s ≤ tr.time i := by rw [hti]; exact hts (by omega)
        have hhi : tr.time i ≤ sp.ts N + sp.Δ := by rw [hti]; linarith only [ht, hΔ]
        have hmstep := AC.ts_succ m (sp := sp)
        have hQt := frame_relay_before_at hrun hnc hsvc hcatch hw hy
          (fun r hr' hrs => hnr _ r (hrun.antitone (hrun.time_mono hr') hy) hrs) hcw hc hQw
          (by rw [hti]; linarith only [hwarm, hmstep, hΔ])
          (by rw [hti]; linarith only [hat, hms, hsstep, hmstep, hΔ])
          ((hFst hy hc) ▸ hfinal hy hlo hhi)
        rw [Compose.Growing.frame_of_projAC_at hrun hy hc, Node.frame_eq, Store.toFrame_tree] at hQt
        exact Shadow.PU.Growing.unanimous_next_proposal_of_windowWitness_at
          hrun hnc hsvc hawake hf hcatch hnr hwarm (by linarith only [ht, hmb])
          hwin hXQ hprior' hy hc hcall hti hd hQt.1 hK
      · intro y i e hy hv hes
        obtain ⟨ell, hc⟩ := hv
        have hr := (Compose.goldilocks_ac_projection_from (hrun.upTo (hrun.time_nonneg i))
          (hnc.upTo _)).localRun
        rw [RunTrace.upTo_projAC] at hr
        have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
        have hs : sp.slot (tr.time i) = m + 1 :=
          (AC.castAt_specU hr.toU hy hc').2.1.symm.trans hes
        have hlo : sp.ts s ≤ tr.time i :=
          (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).2 (by
            rw [hs]; exact_mod_cast (by omega : s ≤ m + 1))
        have hhi : tr.time i ≤ sp.ts N + sp.Δ := by
          have h := hvt hy ⟨ell, hc⟩
          rw [hes] at h
          linarith only [h, ht]
        exact frame_witness_readPoint_stamp_at hrun hnc hsvc hcatch hnr hw hy hcw hc hes hwarm
          (by linarith only [hat, hms, hsstep, hΔ]) hQw ((hFst hy hc.1) ▸ hfinal hy hlo hhi))
  intro r hr hrN
  obtain ⟨hv, hp⟩ := hstep r hr hrN
  refine ⟨fun y i e hy hve hs => hv y i e hy hve ?_ hs, fun h2 y i ell hy hc hcall hti d pay hd =>
    hp (by omega) y i ell hy hc hcall hti (by rw [hti]; linarith only [hts hrN, hΔ]) d pay hd⟩
  have h := hvt hy hve
  rw [hs] at h
  linarith only [h, hts hrN]

/-- **A next-vote base propagates through later labels** inside a frame window, from a viable
head `Q` of an early call's frame (`hvQ`, read inside the window): the frame-window entry point
to `later_heads_of_windowWitness_at`. -/
theorem _root_.Consensus.Goldilocks.Shadow.PU.Growing.later_heads_of_frameWindow_at
    {K : AC.CommitteeDict sp.n}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K))
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time}
    (hsvc : ResetService tr H g ΔF b hold)
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ sp.n - 1)
    (hcatch : CatchRun tr H g (2 * sp.Δ)) (hnr : NoRestartAfter tr H (gbar g))
    {s N M : Nat} (hm : gbar g ≤ sp.ts s) (hmb : sp.ts N + sp.Δ ≤ b)
    {isTop : Prop} {J X Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s) (sp.ts N + sp.Δ) M isTop J)
    {w : Fin sp.n} {a : Nat} (hw : w ∈ H (tr.time a))
    (halo : sp.ts s ≤ tr.time a) (hat : tr.time a < sp.ts s + 2 * sp.Δ)
    {ellw : ACLabel (goldilocksNode sp)} (hcw : tr.projAC.CallAt w a ellw)
    (hQw : Q ∈ ellw.frame.tree) (hvQ : Q ∈ ellw.frame.viableHeads)
    (hXQ : Anc (tr.HonestBlocksAt H) X Q)
    (hbase : ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e →
      e.msg.slot = s + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X)
    (hK : CommitteeHalfUpTo tr H K g b) :
    ∀ r, s + 1 ≤ r → r ≤ N →
      (∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → e.msg.slot = r →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg X) ∧
      (s + 2 ≤ r → ∀ y i ell, y ∈ H (tr.time i) → tr.projAC.CallAt y i ell →
        ell.call = .proposal → tr.time i = sp.ts r → ∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
          Anc (tr.HonestBlocksAt H) X d.head) := by
  intro r hrlo hrN
  have hΔ := sp.toParams.hΔ
  have hsstep := AC.ts_succ s (sp := sp)
  have hsN : sp.ts (s + 1 : Nat) ≤ sp.ts N := (AC.ts_le_iff sp).2 (by exact_mod_cast hrlo.trans hrN)
  have hahi : tr.time a ≤ sp.ts N + sp.Δ := by linarith only [hat, hsstep, hsN, hΔ]
  have hQ : Q ∈ (tr.state w a).fg.tree := by
    have h := hQw
    rw [Compose.Growing.frame_of_projAC_at hrun hw hcw, Node.frame_eq, Store.toFrame_tree] at h
    exact h.1
  have hwit := early_witness_viable hrun hframe hw halo hahi hcw hvQ
  exact Shadow.PU.Growing.later_heads_of_windowWitness_at hrun hnc hsvc hawake hf hcatch hnr
    hm hmb hw hat hcw hQw (Healing.windowWitness_of_frameWindow hrun hnc hframe hw hQ hwit)
    (fun y i hy hlo hhi => hframe.finalized_below_descendant_at hrun hnc hy hw hw
      (sp.toParams.fg.faults_lt_quorum_margin
        (hf _ ((hrun.time_nonneg i).trans (le_max_left _ _)) (max_le (hhi.trans hmb)
          (hahi.trans hmb)))) hlo hhi hQ hwit hQ .refl) hXQ hbase hK r hrlo hrN

/-- A window witness propagates its prefix to next-slot votes, with the lock-specific transfer
supplied by the caller. -/
theorem next_votes_of_windowWitness_at
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) {g ΔF b : Time} (hsvc : ResetService tr H g ΔF b hold)
    (_hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hf : ∀ t, 0 ≤ t → t ≤ b → 3 * (H t)ᶜ.ncard ≤ sp.n - 1)
    (hcatch : CatchRun tr H g (2 * sp.Δ))
    {s : Nat} {hi : Time} (hm : gbar g ≤ sp.ts s)
    (hnext : sp.ts (s + 1 : Nat) + sp.Δ ≤ hi) (hmb : hi ≤ b)
    {X Q : AC.Blk sp.n (List (FG.Att sp.n))}
    {w : Fin sp.n} {a : Nat} (hw : w ∈ H (tr.time a)) (hat : tr.time a < sp.ts s + 2 * sp.Δ)
    {ellw : ACLabel (goldilocksNode sp)} (hcw : tr.projAC.CallAt w a ellw)
    (hQw : Q ∈ ellw.frame.tree)
    (hW : Healing.WindowWitness tr H (sp.ts s) hi Q)
    (hfin : ∀ y i, y ∈ H (tr.time i) → sp.ts s ≤ tr.time i → tr.time i ≤ hi →
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F Q)
    (hXQ : Anc (tr.HonestBlocksAt H) X Q)
    (htransfer : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = s + 1 → tr.time i ≤ hi →
      Anc (tr.HonestBlocksAt H) (Node.frame (tr.state y i)).F X →
      AC.ViableAtVote ell e (s + 1) X →
      (∀ z k ev, k < i → z ∈ H (tr.time k) → AC.VoteAt tr.projAC z k ev →
        ev.msg.slot = s + 1 → AC.VoteExtends (tr.HonestBlocksAt H) ev.msg X) →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg X) :
    ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → e.msg.slot = s + 1 →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg X := by
  have hU := Compose.Growing.honestBlocksAt_coherent hrun hnc
  have htime {y i ell e} (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ell e)
      (hs : e.msg.slot = s + 1) : sp.ts s ≤ tr.time i ∧ tr.time i ≤ hi := by
    have ht0 := hrun.time_nonneg i
    have hti : sp.ts (s + 1 : Nat) ≤ tr.time i := (AC.ts_le_iff_le_slot sp ht0 _).2
      (by rw [← (Compose.Growing.castAt_spec_at hrun hnc hy hc).2.1, hs])
    have hts := AC.ts_succ s (sp := sp)
    refine ⟨by linarith only [hti, hts, sp.toParams.hΔ], ?_⟩
    have ht := (Compose.Growing.cast_head_fcRoot_at hrun hnc hy hc).2
    rw [hs] at ht
    exact ht.trans hnext
  have hkernel := Healing.Growing.UnanimousStep.next_votes_extend_of_viable
    (m := s) (P := X) (b := hi) hrun hnc
    (hviable := fun y i ell e hy hcast hs _ _ => by
      obtain ⟨hlo, hhi⟩ := htime hy hcast hs
      have hfr := Compose.Growing.frame_of_projAC_at hrun hy hcast.1
      have hmargin : (H (tr.time i))ᶜ.ncard < 2 * sp.toParams.fg.q - sp.n :=
        sp.toParams.fg.faults_lt_quorum_margin (hf _ (hrun.time_nonneg i) (hhi.trans hmb))
      have hFQ := hfin y i hy hlo hhi
      have hFe : ell.frame.F = (tr.state y i).fg.F := by
        rw [hfr, Node.frame_eq, Store.toFrame_F]
      rcases AC.anc_total hU hFQ hXQ with hFX | hXF
      swap
      · exact Or.inl (hFe ▸ hXF)
      have hdom := witness_voterBlockTree_at hrun hnc hsvc hcatch hm hw hy hcw hat hQw
        hcast hs (hFe ▸ hFX.trans hXQ)
      have hQy : Q ∈ (tr.state y i).fg.tree := by
        have ht := hdom.1
        rw [hfr, Node.frame_eq, Store.toFrame_tree] at ht
        exact ht.1
      obtain ⟨hFQy, hvy⟩ := hW.held y i hy hlo hhi hmargin hQy
      rcases Healing.witness_frame_of_held hrun hnc hy hcast.1 hQy hFQy hvy hXQ with
        hXF | ⟨-, -, hroot, -, hvQ, hXQf⟩
      · exact Or.inl hXF
      have hr := (Compose.Growing.acRun_upTo hrun hnc (hrun.time_nonneg i)).localRun
      have hdomA := AC.voterBlockTree_ancU hr.toU hrun.vstart hy
        (AC.upTo_castAt.mpr ⟨le_rfl, hcast⟩)
      rw [hs] at hdomA
      exact Or.inr ⟨hFe ▸ hFX, Or.inl (Frame.mem_viableTree_iff.mpr
        ⟨hdomA Q hdom X hXQf, hroot, Q, hdom, hvQ, hXQf⟩)⟩)
    (htransfer := fun y i ell e hy hcast hs hib hFX hV hearlier =>
      htransfer y i ell e hy hcast hs hib
        (by rw [← Compose.Growing.frame_of_projAC_at hrun hy hcast.1]; exact hFX) hV
        (fun z k ev hki hz hv hes => hearlier z k hki hz ev hv hes))
  intro y i e hy hv hs
  obtain ⟨ell, hc⟩ := hv
  exact hkernel y i e hy ⟨ell, hc⟩ (htime hy hc hs).2 hs

end Consensus.Goldilocks.Healing.Growing

end
