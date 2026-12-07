module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalCommittee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProposalLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ChainAccountability
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftHonestRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.BoundedHighVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SelectedEventLaws
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSync
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeHealthyPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalUpdate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedCounts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedHighRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OriginSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.LockWriter
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Healing.Proposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ProposalCore
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Earlier high origins below a bounded post-drain proposal head -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- Honest nodes are awake from GST through the run horizon. -/
private theorem final_awake_horizon (Q : FinalQueryAt S A V cfg M) :
    ∀ y t, y ∈ (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) t →
      AC.gbar Q.gst ≤ t → t ≤ Q.run.2.horizon → Q.trace.awake y t := by
  intro y t hy hgt htb
  rw [projectedTrace_awake, Simulation.nativeTrace_awake_iff]
  exact ⟨Q.healthy.2.1.2 _ t hgt htb hy, (le_max_right Q.gst 0).trans hgt, htb⟩

set_option backward.isDefEq.respectTransparency false in
/-- The final query has a positive committee and an actual first cut after `c_z`
before its deadline. -/
private theorem final_snapshot (Q : FinalQueryAt S A V cfg M) :
    0 < Q.params.committeeSize ∧ 0 ≤ Healing.cutZ Q.params.toParams Q.gst ∧
      Healing.cutZ Q.params.toParams Q.gst ≤ Q.deadline ∧
      ∃ c, Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  classical
  have hlo := Healing.lt_cutZ Q.params Q.gst
  have hz := Healing.cutZ_le Q.params Q.gst
  have hg := AC.gbar_nonneg Q.gst
  have hΔ := Q.params.toParams.hΔ
  have hdl : Healing.cutZ Q.params.toParams Q.gst + 6 * Q.params.Δ ≤ Q.deadline := by
    have hs := final_query_after_ready Q
    have hd := Q.latency_bounded
    have hb : Q.start ≤ Q.query := (le_max_left Q.start 0).trans hs
    have hq : Q.query ≤ Q.deadline := by
      have hn : (0 : Time) ≤
          ((goldilocksContract A (contract_coefficients S A)).params.latency
            .final Q.index : Nat) := Nat.cast_nonneg _
      nlinarith [Q.run.1.ΔAC_pos]
    change AC.gbar Q.gst + 19 * Q.run.1.ΔAC + 1 ≤ Q.query at hb
    change Healing.cutZ Q.params.toParams Q.gst ≤ AC.gbar Q.gst + 12 * Q.run.1.ΔAC at hz
    change _ + 6 * Q.run.1.ΔAC ≤ _
    linarith
  have hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst := by linarith
  have hzd : Healing.cutZ Q.params.toParams Q.gst ≤ Q.deadline := by linarith
  obtain ⟨-, -, -, hawake, hf, hcs, -, -⟩ := final_native_regime Q hdl
  have hcz := Healing.cutZ_eq (sp := Q.params) Q.gst
  have hpos : 0 < Q.params.committeeSize := by
    have := hcs _ hz0 (by linarith) (Q.params.slot (AC.gbar Q.gst) + 3)
      (by rw [← hcz]; linarith) (by rw [← hcz])
    omega
  refine ⟨hpos, hz0, hzd, ?_⟩
  -- an honest node at `c_z + 6Δ` updates there, after `c_z`
  have hne : ∃ y, Q.run.2.key y ∉
      Q.run.2.faultyAt (Healing.cutZ Q.params.toParams Q.gst + 6 * Q.params.Δ) := by
    by_contra hn
    push Not at hn
    have h3 := hf (Healing.cutZ Q.params.toParams Q.gst + 6 * Q.params.Δ) (by linarith) le_rfl
    have huniv : ({y | Q.run.2.key y ∉ Q.run.2.faultyAt
        (Healing.cutZ Q.params.toParams Q.gst + 6 * Q.params.Δ)}ᶜ :
          Set (Fin (Fintype.card V))) = Set.univ := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_univ, iff_true]
      exact hn y
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h3
    have := Q.hn
    omega
  obtain ⟨y, hy⟩ := hne
  obtain ⟨k, l, hu⟩ := Simulation.projectedTrace_update_of_awake S policy Q.run.2 Q.hn
    Q.valid Q.noCollision (r := Q.params.slot (AC.gbar Q.gst) + 3) (b := AC.gbar Q.gst)
    (by rw [← hcz]; exact hy) (by rw [← hcz]; linarith) (by
      intro t hlo' hhi'
      rw [← hcz] at hhi'
      exact hawake y t (fun h => hy (Q.run.2.faultyAt_mono hhi' h)) hlo' hhi')
  have ht : Q.trace.time k = Q.params.ts (Q.params.slot (AC.gbar Q.gst) + 3 : Nat) +
      6 * Q.params.Δ := hu.2.2.1
  have hex : ∃ k, Healing.cutZ Q.params.toParams Q.gst < Q.trace.time k :=
    ⟨k, by rw [ht, ← hcz]; linarith⟩
  exact ⟨Nat.find hex, fun k hk => not_lt.1 (Nat.find_min hex hk), Nat.find_spec hex⟩

set_option backward.isDefEq.respectTransparency false in
/-- R2: an honest cast of a later label extends each bounded high origin. Inside
the deep quarantine by bounded native induction; under the cover by S2. -/
private theorem final_origin_votes (Q : FinalQueryAt S A V cfg M) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline) :
    ∀ k, Q.trace.time k ≤ Q.deadline → ∀ x i j B,
      Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x i j B →
      Q.trace.time i ≤ Q.deadline → ∀ y ell e,
      y ∈ (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) (Q.trace.time k) →
      AC.CastAt Q.trace.projAC y k ell e → j < e.msg.slot →
      AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg B := by
  rcases hcover with hq | hc
  · let policy := fun n => (cfg.policies M n).toFGPolicy
    obtain ⟨hpos, hz0, hzd, c, hsnap⟩ := final_snapshot Q
    obtain ⟨hK, hcf⟩ := final_committee_faults Q
    have hnet : Q.run.2.log.PSync Q.run.2.point Q.gst := (final_native_regime Q le_rfl).2.1
    have hsync := Simulation.nativeACTrace_syncACAt S policy Q.run.2 Q.hn Q.valid
      Q.noCollision hnet
    rw [← projectedTrace_projAC] at hsync
    exact native_high_origin_votes_before S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
      Q.observationBudget.1 Q.observationBudget Q.gst Q.deadline Q.deadline_bounded _ _ _ _ _ _
      (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
        Q.noCollision).toLocalRun
      (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
      (Simulation.projectedTrace_selectedEventLaws S policy Q.run.2 Q.hn Q.valid _ _ _)
      (Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn Q.valid _ _ _)
      _ (1 / 2) (projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision)
      hK hcf le_rfl hpos (final_awake_horizon Q) c hz0 hzd hsnap hq hsync
  · intro k hkb x i j B ho hib y ell e hy hc' hj
    exact hc.s2 B j (Compose.Growing.HealedOrigin.of_high hib ho) y k e
      (Compose.Growing.hVoteAt_iff.2 ⟨hy, ell, hc'⟩) hkb hj

set_option backward.isDefEq.respectTransparency false in
/-- R1: bounded high origins are pairwise compatible. Inside the deep quarantine
by the selected origin comparison with R2; under the cover by S1. -/
private theorem final_origins_compatible (Q : FinalQueryAt S A V cfg M) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {x z : Fin (Fintype.card V)} {i j r l : Nat} {B O : Blk Q.params}
    (ho : Healing.Growing.HighOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x i j B)
    (hib : Q.trace.time i ≤ Q.deadline)
    (hO : Healing.Growing.HighOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O)
    (hrb : Q.trace.time r ≤ Q.deadline) :
    Compatible (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B O := by
  have hvotes := final_origin_votes Q hcover
  rcases hcover with hq | hc
  · let policy := fun n => (cfg.policies M n).toFGPolicy
    obtain ⟨hpos, hz0, hzd, c, hsnap⟩ := final_snapshot Q
    obtain ⟨hK, hcf⟩ := final_committee_faults Q
    have hnet : Q.run.2.log.PSync Q.run.2.point Q.gst := (final_native_regime Q le_rfl).2.1
    have hsync := Simulation.nativeACTrace_syncACAt S policy Q.run.2 Q.hn Q.valid
      Q.noCollision hnet
    rw [← projectedTrace_projAC] at hsync
    have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
      Q.noCollision).toLocalRun
    have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
    have hbh := Q.deadline_bounded
    have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
    have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
    have Gall := heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid
      Q.noCollision
    have srcAll := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
    have count : ∀ x q s B, Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x q s B →
        Q.trace.time q ≤ Q.deadline → ∀ t, 0 ≤ t → t ≤ Q.deadline →
        2 * ((Generic.dictOfTime Q.params
          (NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2)).committee s ∩
          ({y | Q.run.2.key y ∉ Q.run.2.faultyAt t})ᶜ).ncard < Q.params.committeeSize := by
      intro x q s B hB hqb t ht htb
      exact Generic.selected_high_origin_committee_count_geometry Gall srcAll hrun hac
        hcf le_rfl hpos hK.hsize hB (hqb.trans hbh) hz0 (hzd.trans hbh) hsnap ht
        (htb.trans hbh)
    exact Generic.selected_origins_compatible_before_geometry G src hrun hac hK
      (fun x q s B hB hqb => count x q s B hB hqb _ (hrun.time_nonneg q) hqb)
      (fun x q s B hB hqb => count x q s B hB hqb _ (hz0.trans hzd) le_rfl)
      (fun x q s B hB hqb => projectedTrace_syncACAt_window S policy Q.run.2 Q.hn Q.valid
        _ hsync ((AC.le_gbar Q.gst).trans (Healing.gbar_le_of_cutZ_le Q.params
          (Generic.selected_origin_cutZ_le_label_geometry G src hrun hac hpos hB hqb
            hz0 hzd hsnap))))
      (k := max i r + 1)
      (fun x q s B hB hqb w k e _ hw hkb hve hs => by
        obtain ⟨ell, he⟩ := hve
        exact hvotes k hkb x q s B hB hqb w ell e hw he hs)
      ho hib (Or.inl (by omega)) hO hrb (by omega)
  · exact hc.s1 B j O l (Compose.Growing.HealedOrigin.of_high hib ho)
      (Compose.Growing.HealedOrigin.of_high hrb hO)

set_option backward.isDefEq.respectTransparency false in
/-- A high self-naming left entry of a bounded honest reader is compatible with
every bounded high origin. Inside the deep quarantine the entry is below the
signer's high origin (R1); after it, below a healed member of the cover (S1). -/
private theorem final_entry_compatible (Q : FinalQueryAt S A V cfg M) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {y : Fin (Fintype.card V)} {k : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ Q.deadline)
    (hle : ∀ q < k, Q.trace.time q ≤ t) (hy : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    {E W : Blk Q.params} (hE : E ∈ (Q.trace.state y k).fg.tree)
    (hW : W ∈ (Q.trace.state y k).fg.tree) (hEW : (Q.trace.state y k).fg.Anc E W)
    (hET : ((Q.trace.state y k).fg.σ E.root).Th = E.root)
    (hEh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y k).fg.σ E.root).h)
    (hlt : ((Q.trace.state y k).fg.σ E.root).h < ((Q.trace.state y k).fg.σ W.root).h)
    {z : Fin (Fintype.card V)} {r l : Nat} {O : Blk Q.params}
    (hO : Healing.Growing.HighOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O)
    (hrb : Q.trace.time r ≤ Q.deadline) :
    Compatible (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) E O := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  classical
  obtain ⟨hpos, hz0, hzd, c, hsnap⟩ := final_snapshot Q
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := Simulation.projectedTrace_honest_blocks_coherent S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have srcAll := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  have pairing := Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn Q.trace
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
  obtain ⟨X, hX, att, ha, hav, hah, haT⟩ := native_left_honest_row S (cfg.policies M) Q.run
    Q.hn Q.valid Q.observationBudget.1 y k t ht
    (fun q hq => by simpa only [projectedTrace_time] using hle q hq) hy hW hEW hlt
  have havt : Q.run.2.key att.val ∉ Q.run.2.faultyAt t :=
    fun hf => hav (Q.run.2.faultyAt_mono (htb.trans hbh) hf)
  by_cases hqt : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst t
  · have havz : att.val ∈ (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        (max (Healing.cutZ Q.params.toParams Q.gst) t) :=
      fun hf => hav (Q.run.2.faultyAt_mono (max_le (hzd.trans hbh) (htb.trans hbh)) hf)
    obtain ⟨_, _, _, _, d, hdk, _, _, _, r', hr'd, l', O', ho', hEO'⟩ :=
      Generic.selected_left_entry_origin_of_rows_geometry Gall srcAll pairing hrun hU
        hac.localRun hac.vstart ht (htb.trans hbh) hle hy hz0 (hzd.trans hbh) hsnap hqt
        hE hET hEh ⟨X, hX, att, ha, havz, hah, haT⟩
    have hr't := (hle r' (hr'd.trans hdk)).trans htb
    exact Compose.Growing.compatible_of_anc_left hU hEO'
      (final_origins_compatible Q hcover ho' hr't hO hrb)
  · have hq' := hqt
    simp only [Healing.Growing.ResetPremisesUpTo.InQuarantine, not_forall] at hq'
    obtain ⟨D, hD, hDt⟩ := hq'
    have hc : Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline := by
      rcases hcover with hq | hc
      · exact absurd ((htb.trans (hq D hD))) hDt
      · exact hc
    have hzt : Healing.cutZ Q.params.toParams Q.gst ≤ t := by
      have := Q.params.toParams.hΔ
      have hD0 : (0 : Time) ≤ D := Nat.cast_nonneg _
      have : (0 : Time) ≤ 4 * D * Q.params.Δ := by positivity
      linarith [not_le.mp hDt]
    obtain ⟨m, hmk, -, k', hk'm, -, D', ⟨q, hqk', hD', hD'T⟩, w, hwk', C, l', O', OV, hC, -,
        hD'C, -⟩ :=
      native_high_row_member S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
        Q.observationBudget.1 Q.gst _ _ _ _ _ _ hrun pairing _ hac.localRun hac.vstart a
        (Healing.cutZ Q.params.toParams Q.gst + 4 * D * Q.params.Δ) t c ht (htb.trans hbh)
        hzt hz0 hsnap
        (fun k _ D' hD' => by
          obtain rfl : D' = D := Option.some.inj (hD'.symm.trans hD)
          assumption)
        (by have := hc.drain_le D hD; linarith [Q.params.toParams.hΔ])
        y k hle hy X hX att ha havt (hah ▸ hEh)
    have hqt : ∀ j < q, Q.trace.time j ≤ t := fun j hj => hle j (by omega)
    have hED' : Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) E D' :=
      Compose.Growing.selected_source_link_of_geometry Gall hU ht hle hy ht (htb.trans hbh)
        hqt havt hE hD' (hD'T.trans (haT.trans hET))
    have hwt : Q.trace.time w ≤ Q.deadline := (hle w (by omega)).trans htb
    exact Compose.Growing.compatible_of_anc_left hU (hED'.trans hD'C)
      (hc.s1 C l' O l (hC.mono hwt) (Compose.Growing.HealedOrigin.of_high hrb hO))

set_option backward.isDefEq.respectTransparency false in
/-- The finalized cache of a bounded honest reader compares with every bounded
high origin: a low cache is below it, a high one is below the justified entry. -/
private theorem final_finalized_compatible (Q : FinalQueryAt S A V cfg M) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {z : Fin (Fintype.card V)} {c : Nat}
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time c))
    (hcb : Q.trace.time c ≤ Q.deadline)
    {x : Fin (Fintype.card V)} {r l : Nat} {O : Blk Q.params}
    (hO : Healing.Growing.HighOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x r l O)
    (hrb : Q.trace.time r ≤ Q.deadline) :
    Compatible (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) (Q.trace.state z c).fg.F O := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hU := Simulation.projectedTrace_honest_blocks_coherent S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have srcAll := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  have ht := hrun.time_nonneg c
  have hle : ∀ q < c, Q.trace.time q ≤ Q.trace.time c := fun _ hq => hrun.time_mono hq.le
  have hcb' := hcb.trans hbh
  have hsub : (Q.trace.state z c).fg.tree ⊆ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    fun _ h => ⟨z, c, Q.trace.time c, ht, hle, hz, h⟩
  by_cases hh : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        (Q.trace.state z c).fg.hj
  · obtain ⟨-, hJm, hFJ, ⟨C, hC, hCJ, hChj⟩, -⟩ := Gall.cache z c _ ht hcb' hle hz
    rcases Gall.J_self_entry z c _ ht hcb' hle hz with ⟨-, h0⟩ | ⟨hJh, hJT⟩
    · omega
    obtain ⟨X, hX, hXr, hXC, -⟩ := Gall.J_entry z c _ ht hcb' hle hz C hC
    obtain rfl : X = (Q.trace.state z c).fg.J := hU.1 (hsub hX) (hsub hJm) (hXr.trans hCJ)
    have hCh := (Gall.chain z c _ ht hcb' hle hz C hC).2.1
    exact Compose.Growing.compatible_of_anc_left hU (hFJ.mono hsub)
      (final_entry_compatible Q hcover ht hcb hle hz hJm hC hXC hJT (by omega)
        (by omega) hO hrb)
  · exact Or.inl (Generic.selected_low_finalized_below_origin_geometry Gall srcAll hrun
      (nativeChainAccountabilityFacts S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
        Q.observationBudget _) ht hcb' hle hz (by omega) hO (hrb.trans hbh))

set_option backward.isDefEq.respectTransparency false in
/-- A held bounded high origin is viable at a bounded honest call, or below its
finalized root. Held left entries above it are compared by the entry lemma. -/
private theorem final_held_origin_viable (Q : FinalQueryAt S A V cfg M) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {p : Fin (Fintype.card V)} {c : Nat}
    (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time c))
    {ell : ACLabel (goldilocksNode Q.params)} (hc : Q.trace.projAC.CallAt p c ell)
    (hcb : Q.trace.time c ≤ Q.deadline) {x : Fin (Fintype.card V)} {i j : Nat}
    {B : Blk Q.params}
    (ho : Healing.Growing.HighOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x i j B)
    (hib : Q.trace.time i ≤ Q.deadline) (hBt : B ∈ ell.frame.tree) :
    B ∈ ell.frame.viableTree ell.frame.tree ∨ ell.frame.Anc B ell.frame.F := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := Simulation.projectedTrace_honest_blocks_coherent S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S policy Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have srcAll := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  have ht := hrun.time_nonneg c
  have hle : ∀ q < c, Q.trace.time q ≤ Q.trace.time c := fun _ hq => hrun.time_mono hq.le
  have hcb' := hcb.trans hbh
  have hsub : (Q.trace.state p c).fg.tree ⊆ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    fun _ h => ⟨p, c, Q.trace.time c, ht, hle, hpH, h⟩
  have hanc : ∀ {X Y : Blk Q.params}, Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) X Y →
      Y ∈ (Q.trace.state p c).fg.tree → (Q.trace.state p c).fg.Anc X Y :=
    fun h hY => Gall.lift_anc p c _ ht hcb' hle hpH _ _ h hY
  have hfr := srcAll.frame p c ell hpH hcb' (Compose.projAC_callAt.mp hc)
  have hBf : B ∈ (Node.frame (Q.trace.state p c)).tree := hfr ▸ hBt
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt (hac.upTo ht).localRun hpH
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩)
  have hBs : B ∈ (Q.trace.state p c).fg.tree := hBf.1
  have hFB : (Q.trace.state p c).fg.Anc (Q.trace.state p c).fg.F B := hBf.2
  have hBh := Generic.selected_high_of_ancestor_geometry Gall srcAll hrun ho (hib.trans hbh)
    ht hcb' hle hpH hBs .refl
  obtain ⟨-, hJm, hFJ, ⟨Bj, hBj, hBjJ, hBjhj⟩, -, ⟨C, hC, hCh⟩, -⟩ :=
    Gall.cache p c _ ht hcb' hle hpH
  have hjm := Gall.hj_lt_hmax p c _ ht hcb' hle hpH
  have hcmp : ∀ {E W : Blk Q.params}, E ∈ (Q.trace.state p c).fg.tree →
      W ∈ (Q.trace.state p c).fg.tree →
      ((Q.trace.state p c).fg.σ E.root).Th = E.root →
      Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
          ((Q.trace.state p c).fg.σ E.root).h →
      (Q.trace.state p c).fg.Anc E W →
      ((Q.trace.state p c).fg.σ E.root).h < ((Q.trace.state p c).fg.σ W.root).h →
      Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) E B :=
    fun hE hW hET hEh hEW hlt =>
      final_entry_compatible Q hcover ht hcb hle hpH hE hW hEW hET hEh hlt ho hib
  have hdesc : ∃ W ∈ (Q.trace.state p c).fg.tree, (Q.trace.state p c).fg.Anc B W ∧
      (Q.trace.state p c).fg.IsViable W := by
    by_cases hm : (Q.trace.state p c).fg.hmax ≤ ((Q.trace.state p c).fg.σ B.root).h
    · exact ⟨B, hBs, .refl, Or.inl hm⟩
    by_cases hlow : ((Q.trace.state p c).fg.σ B.root).h + 2 ≤ (Q.trace.state p c).fg.hmax
    · obtain ⟨E, hE, hEC, hEh, hET⟩ := Gall.entry_at_height p c _ ht hcb' hle hpH C hC
        ((Q.trace.state p c).fg.hmax - 1) (by omega) (by omega)
      have hBE : Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B E := by
        rcases hcmp hE hC hET (by omega) hEC (by omega) with h | h
        · have := (Gall.height p c _ ht hcb' hle hpH E B (hanc h hBs)).1
          omega
        · exact h
      exact ⟨C, hC, (hanc hBE hE).trans hEC, Or.inl hCh.ge⟩
    have hBm : ((Q.trace.state p c).fg.σ B.root).h + 1 = (Q.trace.state p c).fg.hmax := by
      omega
    by_cases hgap : (Q.trace.state p c).fg.hj + 1 < (Q.trace.state p c).fg.hmax
    · exact ⟨B, hBs, .refl, Or.inr ⟨hBm, Or.inl hgap⟩⟩
    obtain ⟨EJ, hEJ, hEJr, hEJB, hcase⟩ := Gall.J_entry p c _ ht hcb' hle hpH Bj hBj
    obtain rfl : EJ = (Q.trace.state p c).fg.J :=
      hU.1 (hsub hEJ) (hsub hJm) (hEJr.trans hBjJ)
    rcases hcase with ⟨hg, -⟩ | ⟨hJh, hJT⟩
    · refine ⟨B, hBs, .refl, Or.inr ⟨hBm, Or.inr ?_⟩⟩
      rw [hg]
      exact (Gall.genesis p c _ ht hcb' hle hpH).2.2.2.2 B hBs
    have hJlt : ((Q.trace.state p c).fg.σ (Q.trace.state p c).fg.J.root).h <
        ((Q.trace.state p c).fg.σ Bj.root).h := by
      have := (Gall.chain p c _ ht hcb' hle hpH Bj hBj).2.1
      omega
    rcases hcmp hJm hBj hJT (by omega) hEJB hJlt with h | h
    · exact ⟨B, hBs, .refl, Or.inr ⟨hBm, Or.inr (hanc h hBs)⟩⟩
    · exact ⟨(Q.trace.state p c).fg.J, hJm, hanc h hJm, Or.inr ⟨by omega, Or.inr .refl⟩⟩
  obtain ⟨W, hW, hBW, hvW⟩ := hdesc
  have hfB : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) ell.frame.F B := by
    rw [hfr]
    exact hFB.mono hsub
  have hfB' := ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi hPhiU hPhi.rooted.1 hfB hBt
  have hWf : W ∈ (Node.frame (Q.trace.state p c)).tree := ⟨hW, hFB.trans hBW⟩
  have hWt : W ∈ ell.frame.tree := hfr ▸ hWf
  have hWv : W ∈ ell.frame.viableHeads := by
    rw [hfr]
    exact ⟨hW, hWf.2, hvW⟩
  exact Or.inl (Frame.mem_viableTree_iff.mpr ⟨hBt, hfB', W, hWt, hWv,
    ProtocolBlocks.Frame.anc_tree_of_anc_U hU hPhi hPhiU hBt (hBW.mono hsub) hWt⟩)

set_option backward.isDefEq.respectTransparency false in
/-- At an honest proposal of slot `s + 1`, every stored high lock is the proposer's
own slot-`s` optimistic lock, which compares with an honest slot-`s` optimistic
lock on a descendant `D` of `O`. -/
private theorem final_optimistic_high_locks (Q : FinalQueryAt S A V cfg M)
    {p : Fin (Fintype.card V)} {i s : Nat}
    (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i))
    {ell : ACLabel (goldilocksNode Q.params)} (hci : Q.trace.projAC.CallAt p i ell)
    (hcall : ell.call = .proposal) (hti : Q.trace.time i = Q.params.ts (s + 1 : Nat))
    (hib : Q.trace.time i ≤ Q.deadline) (hgs : AC.gbar Q.gst ≤ Q.params.ts s)
    {x : Fin (Fintype.card V)} {r : Nat} {D O : Blk Q.params}
    {CV : Set (AC.Vote (Fintype.card V))}
    (hx : Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r)) (hri : r < i)
    (hop : AC.OptimisticLockAt Q.trace.projAC x r s D CV)
    (hOD : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O D) :
    AC.HighLocksCompatible (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
      (Q.trace.projAC.state p i) (Q.trace.time i) s O := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hm := hac.localRun.time_mono
  have hU := hac.localRun.coherent
  have hPK := Simulation.projectedTrace_committeePAt S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have hsize := voteK_ncard S policy Q.run.2 Q.hn Q.valid
  have ht0 := hac.localRun.time_nonneg i
  have hΔ := Q.params.toParams.hΔ
  obtain ⟨-, -, -, -, -, hcs, -, -⟩ := final_native_regime Q hib
  have hsucc := AC.ts_succ s (sp := Q.params)
  have hr := hac.upTo ht0
  have hstate : (Q.trace.projAC.upTo (Q.trace.time i)).state p i =
      Q.trace.projAC.state p i := Trace.upTo_state _ p fun _ hk => hm hk.le
  apply AC.highLocksCompatible_iff.mpr
  intro lk hl _ hsl L hL hLr
  have hls := projected_proposal_locks_slot S policy Q.run.2 Q.hn Q.valid
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot) hac hPK hpH hci hcall hti
    (hcs _ ht0 le_rfl (s + 1) (by linarith) hti.ge) lk hl
  have heq : lk.slot = s := by omega
  rw [← hstate] at hl
  obtain ⟨O', hLO', k, CV', hopt⟩ := AC.proposal_high_lockU hr.localRun.toU hac.vstart hpH
    hti hl hsl hL hLr
  obtain ⟨hki, hopt⟩ := (AC.upTo_optimisticLockAt hm).mp hopt
  rw [heq] at hopt
  have hpk := hac.localRun.antitone hki hpH
  have hrt : Q.params.ts s ≤ Q.trace.time r := by
    obtain ⟨_, _, _, hslr, _⟩ := hop
    exact (AC.ts_le_iff_le_slot Q.params (hac.localRun.time_nonneg r) (s : Int)).mpr
      (by exact_mod_cast hslr.ge)
  have hmax : max (Q.trace.time k) (Q.trace.time r) ≤ Q.trace.time i :=
    max_le hki (hm hri.le)
  have hcmp := Compose.Growing.SleepyKernel.optimistic_sources_compatible_at hac hPK hsize
    hpk hx (hcs _ ((hac.localRun.time_nonneg r).trans (le_max_right _ _))
      hmax s hgs (hrt.trans (le_max_right _ _))) hopt hop
  rcases hcmp with h | h
  · exact AC.anc_total hU (hLO'.trans h) hOD
  · exact AC.anc_total hU hLO' (hOD.trans h)

/-- Every earlier bounded high origin is below a bounded post-drain honest proposal
head, natively and without a frame window. R1 and R2 come from the quarantine or
the high-source cover; the remaining steps use selected and native suppliers. -/
theorem final_high_origin_below_proposal_head_of_cover (Q : FinalQueryAt S A V cfg M) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {p : Fin (Fintype.card V)} {i u : Nat}
    (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    {ell : ACLabel (goldilocksNode Q.params)}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))}
    {pay : AC.Payload (Fintype.card V)}
    (hci : Q.trace.projAC.CallAt p i ell) (hcall : ell.call = .proposal)
    (hd : (AC.acProposal Q.params (Q.trace.projAC.state p i) ell.frame
      (Q.trace.time i)).2 = some (d, pay))
    (hti : Q.trace.time i = Q.params.ts u) (hib : Q.trace.time i ≤ Q.deadline) :
    ∀ O, (∃ x r l, Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x r l O ∧
        Q.trace.time r < Q.params.ts u) →
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
        O d.head := by
  -- Native proposal chronology replaces the drain-protected lock sources, so
  -- neither the reset nor the drain bound is consumed here.
  have _ := ha
  have _ := hR
  rintro O ⟨x, r, l, ho, hrt⟩
  have hbh := Q.deadline_bounded
  have hrun := (Simulation.projectedTrace_goldilocksRun S _ Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hm := hrun.time_mono
  have ht0 := hrun.time_nonneg i
  have hac := projectedTrace_acRun S _ Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac.localRun.coherent
  have hPK := Simulation.projectedTrace_committeePAt S _ Q.run.2 Q.hn Q.valid Q.noCollision
  have hΔ := Q.params.toParams.hΔ
  obtain ⟨hpos, hz0, hzd, c, hsnap⟩ := final_snapshot Q
  have Gall : Generic.HeldStoreGeometry Q.run.2.horizon Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) :=
    heldStoreGeometry S _ Q.run.2 Q.hn Q.run.2.horizon Q.valid Q.noCollision
  have srcAll := Simulation.projectedTrace_sourceCalls S _ Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.run.2.horizon
  obtain ⟨hhor, hnet, hboot, hawake, hf, hcs, hnr, -⟩ := final_native_regime Q hib
  have hfK : ∀ m : Nat, AC.gbar Q.gst ≤ Q.params.ts m → Q.params.ts m ≤ Q.trace.time i →
      2 * ((voteK S _ Q.run.2).committee m ∩
        {y | Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i)}ᶜ).ncard <
        Q.params.committeeSize :=
    fun m h1 h2 => hcs _ ht0 le_rfl m h1 h2
  have hri : r < i := by
    by_contra hn
    have ht := hm (Nat.le_of_not_gt hn)
    rw [hti] at ht
    exact (not_lt_of_ge ht) hrt
  have hrb : Q.trace.time r ≤ Q.deadline := (hm hri.le).trans hib
  have hcutl := Generic.selected_origin_cutZ_le_label_geometry Gall srcAll hrun hac hpos ho
    (hrb.trans hbh) hz0 (hzd.trans hbh) hsnap
  have hgl : AC.gbar Q.gst ≤ Q.params.ts l := Healing.gbar_le_of_cutZ_le Q.params hcutl
  obtain ⟨ellx, D, CV, -, hfl, hOD⟩ := Generic.selected_highOrigin_raw_head_at Gall srcAll hrun
    ho (hrb.trans hbh)
  have hx : Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r) :=
    hrun.antitone (le_max_right _ _) ho.1
  -- the origin label is before the proposal's slot
  have hlu : l < u := by
    rcases hfl with ⟨ellR, C, ⟨-, -, htR, -⟩, -⟩ | hop
    · have htR' : Q.trace.time r = Q.params.ts l + 6 * Q.params.Δ := htR
      exact_mod_cast (AC.ts_lt_iff Q.params).mp
        (show Q.params.ts l < Q.params.ts u by linarith)
    · obtain ⟨-, -, -, hsl, -⟩ := id hop
      change Q.params.slot (Q.trace.time r) = l at hsl
      have hts : Q.params.ts l ≤ Q.trace.time r :=
        (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg r) l).mpr (by exact_mod_cast hsl.ge)
      have hle : l ≤ u := by
        exact_mod_cast (AC.ts_le_iff Q.params).mp (hts.trans (hrt.le))
      rcases hle.lt_or_eq with h | rfl
      · exact h
      · exact (projected_proposal_no_optimistic S _ Q.run.2 Q.hn Q.valid
          (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
          (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot) hac hPK hci hcall hti
          (hfK l hgl hti.ge) x r hx hri D CV hop).elim
  obtain ⟨s, rfl⟩ : ∃ s, u = s + 1 := ⟨u - 1, by omega⟩
  have hsucc := AC.ts_succ s (sp := Q.params)
  have hcut : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts s :=
    hcutl.trans ((AC.ts_le_iff Q.params).mpr (by omega))
  have hsg : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s := by
    have := Healing.lt_cutZ Q.params Q.gst
    linarith
  have hgs : AC.gbar Q.gst ≤ Q.params.ts s := by linarith
  have hsi : Q.params.ts s ≤ Q.trace.time i := by rw [hti, hsucc]; linarith
  -- the proposal frame and its finalized root
  have hcp := (Trace.upTo_callAt Q.trace.projAC).mpr ⟨le_rfl, hci⟩
  obtain ⟨hPhi, hPhiU⟩ := AC.frameIn_of_callAt (hac.upTo ht0).localRun hpH hcp
  have hfr := srcAll.frame p i ell hpH (hib.trans hbh) (Compose.projAC_callAt.mp hci)
  have hF : ell.frame.F = (Q.trace.state p i).fg.F := by rw [hfr]; rfl
  have hFd : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) ell.frame.F d.head := by
    obtain ⟨hs, hh⟩ := Compose.acProposal_start_anc_head hPhi hd
    exact Anc.mono hPhiU ((hPhi.rooted.2 _ hs).trans hh)
  have hFOc := final_finalized_compatible Q hcover hpH hib ho hrb
  rw [← hF] at hFOc
  rcases hFOc with hFO | hOF
  swap
  · exact hOF.trans hFd
  -- a held head above `O` places `O` in the proposal frame
  have hmem : ∀ R ∈ ell.frame.tree, Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O R → O ∈ ell.frame.tree :=
    fun R hRt hOR => Compose.mem_between hU hPhi hPhiU hPhi.rooted.1 hRt hFO hOR
  have hheldmem : ∀ v, AC.HeldAtProposal (Q.trace.projAC.state p i) ell.frame s v →
      ∀ R ∈ Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}),
      R.root = v.head → Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O R → O ∈ ell.frame.tree := by
    intro v hv R hRU hRr hOR
    obtain ⟨-, R', hR't, hR'r, -⟩ := AC.heldAtProposal_iff.mp hv
    obtain rfl : R' = R := hU.1 (hPhiU hR't) hRU (hR'r.trans hRr.symm)
    exact hmem R' hR't hOR
  have hviable : O ∈ ell.frame.tree → O ∈ ell.frame.viableTree ell.frame.tree ∨
      Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O d.head := by
    intro hOt
    rcases final_held_origin_viable Q hcover hpH hci hib ho hrb hOt with hV | hOF
    · exact Or.inl hV
    · exact Or.inr ((hOF.mono hPhiU).trans hFd)
  have hti' : Q.trace.time i = Q.params.ts (s + 1 : Nat) := hti
  by_cases hls : l < s
  · -- slot-`s` honest votes extend `O`: the batch argument
    have votes : ∀ z j e, Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time j) →
        AC.VoteAt Q.trace.projAC z j e → Q.trace.time j ≤ Q.deadline → e.msg.slot = s →
        AC.VoteExtends (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg O := by
      intro z j e hz hv hjb hes
      obtain ⟨ellz, hcz⟩ := hv
      exact final_origin_votes Q hcover j hjb x r l O ho hrb z ellz e hz hcz (by omega)
    obtain ⟨hhalf, hpool, hheld⟩ := Simulation.projectedTrace_proposal_receiving_services S
      _ Q.run.2 Q.hn Q.valid Q.noCollision hnet hhor hboot hawake hf hcs hnr hsg hpH
      hci hcall hti' le_rfl
    have hheldO : ∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time i) → ∀ j e,
        AC.VoteAt Q.trace.projAC z j e → Q.trace.time j ≤ Q.trace.time i → e.msg.slot = s →
        AC.HeldAtProposal (Q.trace.projAC.state p i) ell.frame s e.msg ∧
        AC.VoteExtends (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg O := by
      intro z hz j e hv hji hes
      have hext := votes z j e (hrun.antitone hji hz) hv (hji.trans hib) hes
      obtain ⟨R, hRU, hRr, hOR⟩ := id hext
      exact ⟨hheld d pay hd z hz j e hv hji hes R hRU hRr (hFO.trans hOR), hext⟩
    -- one honest slot-`s` vote is held, so `O` is in the frame
    have hOt : O ∈ ell.frame.tree := by
      have hpos' : 0 < (S.params (Model.pubOf Q.run.1) Q.hn).committeeSize := hpos
      obtain ⟨z, hz, j, e, hv, hes⟩ : Set.Nonempty _ :=
        Set.nonempty_of_ncard_ne_zero (fun h0 => by rw [h0] at hhalf; omega)
      obtain ⟨hji, hv⟩ := AC.upTo_voteAt.mp hv
      obtain ⟨hhv, R, hRU, hRr, hOR⟩ := hheldO z hz j e hv hji hes
      exact hheldmem _ hhv R hRU hRr hOR
    rcases hviable hOt with hV | hdone
    swap
    · exact hdone
    have hhigh := projected_proposal_high_locks_compatible S _ Q.run.2 Q.hn Q.valid
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
      (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot) hac hPK hpH hci hcall hti'
      (hfK s hgs hsi) (hfK (s + 1) (by linarith) hti'.ge)
      (fun z j e hz hv hji hes => votes z j e hz hv (hji.trans hib) hes)
    have hs : (Q.trace.projAC.upTo (Q.trace.time i)).state p i = Q.trace.projAC.state p i :=
      Trace.upTo_state Q.trace.projAC p fun _ hk => hm hk.le
    have hdp : (AC.acProposal Q.params ((Q.trace.projAC.upTo (Q.trace.time i)).state p i)
        ell.frame ((Q.trace.projAC.upTo (Q.trace.time i)).time i)).2 = some (d, pay) := by
      rw [hs]
      exact hd
    refine AC.batch_proposal (hac.upTo ht0) (hfK s hgs hsi) hhalf ?_ hpH hcp
      (by rw [hs]; exact hpool) (AC.proposal_slot hti') hdp ⟨hOt, Or.inl hV⟩ ?_
      (by rw [hs]; exact hhigh)
    · intro z hz j e hv hes
      obtain ⟨hji, hv⟩ := AC.upTo_voteAt.mp hv
      exact (hheldO z hz j e hv hji hes).2
    · intro z hz j e hv hes
      obtain ⟨hji, hv⟩ := AC.upTo_voteAt.mp hv
      rw [hs]
      exact (hheldO z hz j e hv hji hes).1
  · -- the adjacent optimistic origin of slot `s`
    have hls : l = s := by omega
    subst hls
    obtain hop : AC.OptimisticLockAt Q.trace.projAC x r l D CV := by
      rcases hfl with ⟨ellR, C, ⟨-, -, htR, -⟩, -⟩ | hop
      · have htR' : Q.trace.time r = Q.params.ts l + 6 * Q.params.Δ := htR
        rw [hsucc] at hrt
        linarith
      · exact hop
    have hP : ∀ v ∈ CV, AC.HeldAtProposal (Q.trace.projAC.state p i) ell.frame l v ∧
        ∃ B ∈ Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}),
          B.root = v.head ∧ Anc (Q.trace.HonestBlocksAt
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) O B := by
      intro v hv
      obtain ⟨hvs, ⟨k, hxk, hsend, hlo, hhi⟩, B, hB, hBr, hDB, hacc⟩ :=
        Healing.Growing.fastLock_writer_at hac.localRun hac.vstart hx (Or.inr hop) v hv
      refine ⟨Simulation.projectedTrace_heldAtProposal_of_historical_vote S _ Q.run.2
        Q.hn Q.valid Q.noCollision hnet hboot hgs (by linarith) hpH hci hcall hti' hd hvs
        hxk hsend hlo hhi hB hBr (hFO.trans (hOD.trans hDB)) ?_, B, hB, hBr, hOD.trans hDB⟩
      rcases hacc with hg | ⟨q, hq, hacc, hqt⟩
      · exact Or.inl hg
      · exact Or.inr ⟨x, q, hq, hacc, hqt⟩
    have hOt : O ∈ ell.frame.tree := by
      obtain ⟨v, hv⟩ := Healing.fastLock_counted_nonempty hpos (Or.inr hop)
      obtain ⟨hhv, B, hB, hBr, hOB⟩ := hP v hv
      exact hheldmem v hhv B hB hBr hOB
    rcases hviable hOt with hV | hdone
    swap
    · exact hdone
    exact AC.Growing.ProposalSources.optimistic_first_proposal_anc_at hac hPK
      (voteK_ncard S _ Q.run.2 Q.hn Q.valid l) (hfK l hgs hsi) hx hop hOD hpH hci
      (AC.proposal_slot hti') hd ⟨hOt, Or.inl hV⟩ (fun v hv => (hP v hv).1)
      (final_optimistic_high_locks Q hpH hci hcall hti' hib hgs hx hri hop hOD)

end Consensus.Goldilocks.Dynasty.FinalProgress
end
