module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalUpdateSelection
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHealedVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProposalPasses
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalUpdate
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A post-drain anchor is below a high origin

The honest slot-`u` update after the anchor's proposal fast-selects the anchor
(`final_post_drain_update_selection`) and so writes a fast lock on it. That lock
makes the anchor a healed member, hence compatible with every bounded high
origin and member, hence viable at the update; the stored lock is then the
anchor itself, a high origin written at `t_u + 6Δ`. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- **An honest post-drain update fast-locks the slot's honest proposal.** The
update selection of `final_post_drain_update_selection` makes `B` the deepest
fast candidate that conflicts with no lock. -/
theorem final_post_drain_fast_update (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline)
    {B : AsChainShape.Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)} (hup : AC.UpdateAt Q.trace.projAC y j u ell) :
    B ∈ ell.frame.tree ∧ AC.FastUpdateAt Q.trace.projAC y j u B
      (AC.fastCounted Q.params (Q.trace.projAC.state y j) ell.frame u B) := by
  obtain ⟨hBt, hconf, hnc, hfast, -⟩ :=
    final_post_drain_update_selection Q hreset hcover hR hgu hTb hBs ho hta hdes hz hy hup
  refine ⟨hBt, ell, B, hup, hconf, ?_, rfl⟩
  apply Obligations.UpTo.deepest_of_subset hfast
  · exact fun X hX => ⟨hX.1, hX.2.2⟩
  · exact ⟨(AC.deepest_mem hfast).1.1, hnc, (AC.deepest_mem hfast).1.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The proposal is a healed member at every honest post-drain update.** The
update's fast lock on `B` has label `u` at or above the reset's lock floor. -/
theorem final_post_drain_healed_update (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline)
    {B : AsChainShape.Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)} (hup : AC.UpdateAt Q.trace.projAC y j u ell) :
    Compose.Growing.HealedOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
      (Healing.Growing.healedLockFloor Q.params a)
      (Healing.Growing.healedOriginFloor Q.params a) B u Q.deadline := by
  obtain ⟨-, hfu⟩ :=
    final_post_drain_fast_update Q hreset hcover hR hgu hTb hBs ho hta hdes hz hy hup
  have hjt : Q.trace.time j = Q.params.ts u + 6 * Q.params.Δ := hup.2.2.1
  have hlu : Healing.Growing.healedLockFloor Q.params a ≤ u := by
    rw [Healing.drainTime_eq] at hR
    have h : Q.params.slot a + 2 * Q.params.k + 5 ≤ u := by
      exact_mod_cast (AC.ts_le_iff Q.params).mp hR
    change Healing.cleanLabel Q.params a + Q.params.k + 2 ≤ u
    rw [Healing.cleanLabel_eq]
    omega
  exact Compose.Growing.HealedOrigin.of_lock hlu
    (Compose.Growing.lockWithin_iff.2 ⟨y, j, hy, hjt ▸ hTb, Or.inl ⟨_, Or.inl hfu⟩⟩)

set_option backward.isDefEq.respectTransparency false in
/-- **A post-drain anchor is below a high origin written before the next anchor.**
The honest slot-`u` proposal `B`, high at some honest store, is the stored fast
lock of an honest slot-`u` update at `t_u + 6Δ`, which precedes every later slot
`x ≥ u + 2`. -/
theorem final_anchor_high_origin (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline)
    {B : AsChainShape.Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    {w : Fin (Fintype.card V)} {c : Nat}
    (hw : Q.run.2.key w ∉ Q.run.2.faultyAt (Q.trace.time c))
    (hcb : Q.trace.time c ≤ Q.deadline) (hBw : B ∈ (Q.trace.state w c).fg.tree)
    (hhigh : Healing.Growing.HZ Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst + 1 ≤ ((Q.trace.state w c).fg.σ B.root).h)
    {x : Nat} (hx : u + 2 ≤ x) :
    ∃ y r l O, Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst y r l O ∧
      Q.trace.time r < Q.params.ts x ∧
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B O := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  obtain ⟨_, hz0, hzd, c₀, hsnap⟩ := final_cutZ_snapshot Q
  have hΔ := Q.params.toParams.hΔ
  set tj := Q.params.ts u + 6 * Q.params.Δ with htj
  obtain ⟨_, _, _, hawake, hfrac, _⟩ := final_native_regime Q hTb
  -- an honest updater at `t_u + 6Δ`
  have hgz := Healing.lt_cutZ Q.params Q.gst
  have hg0 := AC.gbar_nonneg Q.gst
  obtain ⟨y, hy⟩ : ∃ y, Q.run.2.key y ∉ Q.run.2.faultyAt tj := by
    by_contra hnone
    have hall : ({y | Q.run.2.key y ∉ Q.run.2.faultyAt tj}ᶜ :
        Set (Fin (Fintype.card V))) = Set.univ :=
      Set.eq_univ_of_forall fun v hv => hnone ⟨v, hv⟩
    have h := hfrac tj (by linarith) le_rfl
    rw [hall, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    have := Q.hn
    omega
  obtain ⟨j, ell, hup⟩ := Simulation.projectedTrace_update_of_awake S policy Q.run.2 Q.hn
    Q.valid Q.noCollision (b := AC.gbar Q.gst) hy (by linarith) (fun t hgt htt =>
      hawake y t (fun hf => hy (Q.run.2.faultyAt_mono htt hf)) hgt htt)
  have hjt : Q.trace.time j = tj := hup.2.2.1
  have hyj : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) := hjt ▸ hy
  have hjb : Q.trace.time j ≤ Q.deadline := hjt ▸ hTb
  -- the update's fast lock on `B`
  obtain ⟨hBt, hfu⟩ :=
    final_post_drain_fast_update Q hreset hcover hR hgu hTb hBs ho hta hdes hz hyj hup
  have hfl : AC.FastLockAt Q.trace.projAC y j u B _ := Or.inl hfu
  -- the reset precedes the update, and its healed floor is below `u`
  have hab : a ≤ Q.deadline := by
    have ha0 : 0 ≤ a := by
      obtain ⟨_, k', _, _, _, _, hk'⟩ := hreset.1
      exact hk' ▸ hrun.time_nonneg k'
    linarith [Healing.lt_drainTime (sp := Q.params) ha0]
  have hca := Generic.selected_cutZ_lt_reset_of_geometry G src hrun.toLocalRun hz0 hzd hsnap
    hreset hab
  change Healing.cutZ Q.params.toParams Q.gst < a at hca
  have ha0 : 0 ≤ a := by linarith
  have hzj : Healing.cutZ Q.params.toParams Q.gst ≤ Q.trace.time j := by
    linarith [Healing.lt_drainTime (sp := Q.params) ha0]
  have hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a := fun D hD => by
    rcases hcover with hq | hc
    · linarith [hq D hD]
    · linarith [hc.drain_le D hD, Healing.lt_drainTime (sp := Q.params) ha0]
  have hfloor := final_reset_slot_floor Q hreset hab hqa
  have hBm := final_post_drain_healed_update Q hreset hcover hR hgu hTb hBs ho hta hdes hz
    hyj hup
  have cmp := fun {C C' : Blk Q.params} {l l' : Nat} =>
    final_healed_compatible_of_cover (B := C) (C := C') (s := l) (u := l') Q hz0 hzd hsnap
      hreset hab hqa hfloor hcover
  -- `B` is high at the updater
  have hpre : ∀ q' < j, Q.trace.time q' ≤ Q.trace.time j := fun _ h => hrun.time_mono h.le
  have hfr := src.frame y j ell hyj hjb (Compose.projAC_callAt.mp hup.1)
  have hBj : B ∈ (Q.trace.state y j).fg.tree := by
    have h := hBt
    rw [hfr, Goldilocks.Node.frame_eq, Store.toFrame_tree] at h
    exact h.1
  have hhj : Healing.Growing.HZ Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst + 1 ≤ ((Q.trace.state y j).fg.σ B.root).h := by
    rw [G.shared_state y j _ w c _ (hrun.time_nonneg j) hjb hpre hyj (hrun.time_nonneg c) hcb
      (fun _ h => hrun.time_mono h.le) hw B hBj hBw]
    exact hhigh
  -- hence viable at the update, and the stored lock is `B` itself
  have hvi := final_held_origin_viable Q hcover hyj hup.1 hjb
    (fun _ _ _ _ hO' hr' => cmp (Compose.Growing.HealedOrigin.of_high hr' hO') hBm)
    (fun _ _ _ hC => cmp hC hBm) (fun _ => hhj) hBt
  have hPhi : FrameOK ell.frame :=
    hfr ▸ G.frameOK y j (Q.trace.time j) (hrun.time_nonneg j) hjb hpre hyj
  have hself : ell.frame.viableAncestor B = B := AC.viableAncestor_self hPhi hBt hvi
  refine ⟨y, j, u, B, ⟨hrun.antitone (max_le hzj le_rfl) hyj,
    Generic.selected_joinedAt_of_fastLockAt hrun.toLocalRun hac.localRun hyj hfl,
    ⟨_, ell, B, hup.1, hfl, hself.symm⟩, hhj⟩, ?_, .refl⟩
  have h2 : Q.params.ts ((u + 2 : Nat) : Int) ≤ Q.params.ts x :=
    (AC.ts_le_iff Q.params).mpr (by exact_mod_cast hx)
  have h3 : Q.params.ts ((u + 2 : Nat) : Int) = Q.params.ts u + 8 * Q.params.Δ := by
    simp only [AC.ACParams.ts]; push_cast; ring
  rw [hjt]
  linarith

end Consensus.Goldilocks.Dynasty.FinalProgress
end
