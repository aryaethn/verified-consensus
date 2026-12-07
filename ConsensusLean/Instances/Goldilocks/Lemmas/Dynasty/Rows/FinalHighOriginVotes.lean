module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeSeedSuppliers
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSync
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalUpdate
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedCounts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Bounded high origins at the final query

The two facts every post-drain persistence argument reads about high origins: later
honest casts extend them (R2) and they are pairwise compatible (R1), up to the final
query's deadline, from the deep cover (`InQuarantine` or `HighSourceCover`). -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- The final query has a positive committee and an actual first cut after `c_z`
before its deadline. -/
theorem final_cutZ_snapshot (Q : FinalQueryAt S A V cfg M) :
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
  · obtain ⟨-, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
    exact final_high_origin_votes_before Q le_rfl hz0 hzd hsnap hq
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
    obtain ⟨hpos, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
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
/-- **The bounded high origins at the final query, from the deep cover.** Every honest
cast of a later label extends each high origin written by `Q.deadline` (R2), and any two
such origins are compatible (R1). Inside the deep quarantine both follow from the bounded
native induction; under the high-source cover from S2 and S1. -/
theorem final_high_origin_votes_of_cover (Q : FinalQueryAt S A V cfg M) {a : Time}
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline) :
    (∀ k, Q.trace.time k ≤ Q.deadline → ∀ x i j B,
      Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x i j B →
      Q.trace.time i ≤ Q.deadline → ∀ y ell e,
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time k) →
      AC.CastAt Q.trace.projAC y k ell e → j < e.msg.slot →
      AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg B) ∧
    (∀ {x z : Fin (Fintype.card V)} {i j r l : Nat} {B O : Blk Q.params},
      Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x i j B →
      Q.trace.time i ≤ Q.deadline →
      Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O →
      Q.trace.time r ≤ Q.deadline →
      Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B O) :=
  ⟨final_origin_votes Q hcover, fun ho hib hO hrb =>
    final_origins_compatible Q hcover ho hib hO hrb⟩

set_option backward.isDefEq.respectTransparency false in
/-- A bounded reset in quarantine has the slot floor required by healed-source votes. -/
theorem final_reset_slot_floor (Q : FinalQueryAt S A V cfg M) {a : Time}
    (reset : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hab : a ≤ Q.deadline)
    (hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a) :
    Q.params.slot (AC.gbar Q.gst) + 3 ≤ Q.params.slot a := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  obtain ⟨hpos, hz0, hzb, c, hsnap⟩ := final_cutZ_snapshot Q
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  obtain ⟨x, r, m, O, ho, hrb, hma⟩ := Generic.selected_reset_seed_of_geometry G src
    (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
    hr.toLocalRun hac.localRun hac.vstart hz0 hzb hsnap reset hab hqa
  have hcut := Generic.selected_origin_cutZ_le_label_geometry G src hr.toLocalRun hac
    hpos ho (hrb.trans hab) hz0 hzb hsnap
  rw [Healing.cutZ_eq] at hcut
  have hslot := (AC.ts_le_iff Q.params).mp hcut
  have hslot' : Q.params.slot (AC.gbar Q.gst) + 3 ≤ m := by exact_mod_cast hslot
  change m ≤ Q.params.slot a at hma
  omega

end Consensus.Goldilocks.Dynasty.FinalProgress
end
