module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalSeedRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeSeedSuppliers
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SelectedEventLaws
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalClientInputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedOriginSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.ChainAccountability
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.LeftEntryOrigin
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The bounded native frontier at the final-query seed -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- The reset's healed family has both frontier rows throughout the seed interval.
Admission supplies quarantine only through the drain window, not the run horizon.
The original projected trace and historical honest-block universe are retained. -/
theorem final_seed_frontier (Q : HealthyQueryAt S A V cfg M cap) {a T : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (haT : a ≤ T) (hTd : T ≤ Q.deadline)
    (hT : T ≤ Healing.drainTime Q.params a + 4 * Q.params.Δ) (s : Nat) :
    Compose.Growing.HealedOriginsBelow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
      (Healing.Growing.healedLockFloor Q.params a)
      (Healing.Growing.healedOriginFloor Q.params a) s T ∧
    Compose.Growing.HealedVotesBelow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
      (Healing.Growing.healedLockFloor Q.params a)
      (Healing.Growing.healedOriginFloor Q.params a) s T := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have pairing := Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn Q.trace
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Simulation.dgOf Q.run.2.hash S.genesisRoot)
  have events := Simulation.projectedTrace_selectedEventLaws S policy Q.run.2 Q.hn
    Q.valid (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
    (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Simulation.dgOf Q.run.2.hash S.genesisRoot)
  have calendar := Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn
    Q.valid Q.trace (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Simulation.dgOf Q.run.2.hash S.genesisRoot)
  have G := heldStoreGeometry S policy Q.run.2 Q.hn T Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) T
  obtain ⟨hpos, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  obtain ⟨hK, hcf₀⟩ := final_committee_faults Q
  have hTh : T ≤ Q.run.2.horizon := hTd.trans Q.deadline_bounded
  have hcf : Generic.CommitteeFaultsUpTo (P := Q.params.toParams) (1 / 2)
      (NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2)
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst T :=
    fun t d h₁ h₂ h₃ h₄ h₅ => hcf₀ t d h₁ (h₂.trans hTh) h₃ (h₄.trans hTh) h₅
  obtain ⟨_, hnet, hboot, hawake, _⟩ := final_native_regime Q hTd
  have hqa := final_quarantine_through_drain Q ha (haT.trans hT)
  have Gall := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have srcAll := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  obtain ⟨x, r, m, O, ho, hra, hma⟩ := Generic.selected_reset_seed_of_geometry Gall srcAll
    pairing hr.toLocalRun hac.localRun hac.vstart hz0 hzd hsnap ha (haT.trans hTd) hqa
  have hcut := Generic.selected_origin_cutZ_le_label_geometry Gall srcAll hr.toLocalRun hac
    hpos ho (hra.trans (haT.trans hTd)) hz0 hzd hsnap
  have hfloor : Q.params.slot (AC.gbar Q.gst) + 3 ≤ Q.params.slot a := by
    change Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts m at hcut
    rw [Healing.cutZ_eq] at hcut
    have := (AC.ts_le_iff Q.params).mp hcut
    change m ≤ Q.params.slot a at hma
    omega
  have hzT : Healing.cutZ Q.params.toParams Q.gst ≤ T := by
    have hma' : Q.params.ts m ≤ a :=
      (AC.ts_le_iff_le_slot Q.params ((hr.time_nonneg r).trans hra) (m : Int)).mpr
        (by exact_mod_cast hma)
    exact hcut.trans (hma'.trans haT)
  have hq := final_quarantine_through_drain Q ha hT
  have highVotes := final_high_origin_votes_before Q hTd hz0 hzT hsnap hq
  have hsync := final_syncACAt Q (hi := T) le_rfl
  have facts := nativeChainAccountabilityFacts S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget T
  have votes : ∀ B j, Compose.Growing.HealedOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
      (Healing.Growing.healedLockFloor Q.params a)
      (Healing.Growing.healedOriginFloor Q.params a) B j T →
      ∀ y i e, Compose.Growing.HVoteAt Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) y i e →
        Q.trace.time i ≤ T → j < e.msg.slot →
        AC.VoteExtends (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg B := by
    intro B j hB
    apply Generic.selected_healed_votes_of_reset G src hr.toLocalRun pairing calendar hac
      hK hcf le_rfl hpos hawake hsync (by
        intro x q D hx hq hqt y i ell hy hc hgt hF
        exact Simulation.projectedTrace_historical_ac_catch S policy Q.run.2 Q.hn
          Q.valid Q.noCollision hnet hboot hx hq hqt hy hc hgt hF)
      facts hz0 hzT hsnap ?_ ?_ ha haT hqa hfloor hB
    · intro z q l W hW hqT y i e hy hiT he hli
      obtain ⟨ell, hc⟩ := he
      exact highVotes i hiT z q l W hW hqT y ell e hy hc hli
    · intro y i ell e hy hiT hc E D hE hET hEh hED hlt
      have hD := (Anc.mem hED (fun h => by subst D; omega)).2
      exact native_left_entry_vote_origin S (cfg.policies M) Q.run Q.hn Q.valid
        Q.noCollision Q.observationBudget.1 Q.gst hz0
        (hzT.trans (hTd.trans Q.deadline_bounded)) _ _ _ _ _ _ hr.toLocalRun
        pairing events calendar _ _ hac hK y i c hy
        (hiT.trans (hTd.trans Q.deadline_bounded)) hsnap
        (final_quarantine_through_drain Q ha (hiT.trans hT)) hc hD hE hET hEh hED hlt
  have high : ∀ x i j B x' i' j' B', Healing.Growing.HighOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x i j B →
      Q.trace.time i ≤ T → Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x' i' j' B' →
      Q.trace.time i' ≤ T → Compatible (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B B' := by
    intro x i j B x' i' j' B' hB hiT hB' hi'T
    apply Generic.selected_high_origins_compatible_geometry G src hr.toLocalRun hac hK
      ?_ ?_ ?_ ?_ hB hiT hB' hi'T
    · intro z q l W hW hqT
      exact Generic.selected_high_origin_committee_count_geometry G src hr.toLocalRun hac
        hcf le_rfl hpos hK.hsize hW hqT hz0 hzT hsnap (hr.time_nonneg q) hqT
    · intro z q l W hW hqT
      exact Generic.selected_high_origin_committee_count_geometry G src hr.toLocalRun hac
        hcf le_rfl hpos hK.hsize hW hqT hz0 hzT hsnap (hz0.trans hzT) le_rfl
    · intro z q l W hW hqT
      apply final_syncACAt Q
      exact (AC.le_gbar Q.gst).trans (Healing.gbar_le_of_cutZ_le Q.params
        (Generic.selected_origin_cutZ_le_label_geometry G src hr.toLocalRun hac hpos
          hW hqT hz0 hzT hsnap))
    · intro z q l W hW hqT y i e hy hiT he hli
      obtain ⟨ell, hc⟩ := he
      exact highVotes i hiT z q l W hW hqT y ell e hy hc hli
  constructor
  · apply Compose.Growing.healedOriginsBelow_iff.mpr
    intro B j B' j' _ _ hB hB'
    exact Generic.selected_healed_compatible_of_votes G src hr.toLocalRun calendar hac
      hK hcf le_rfl hpos hawake hsync hfloor votes high hB hB'
  · exact Compose.Growing.healedVotesBelow_iff.mpr
      (fun B j hB y i e hv hiT hj _ => votes B j hB y i e hv hiT hj)

end Consensus.Goldilocks.Dynasty.FinalProgress
end
