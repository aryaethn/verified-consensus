module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalClientInputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.BoundedHighVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SelectedEventLaws
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedCover

public section

/-! # Deadline-scoped votes for healed sources

The selected healed-source theorem is instantiated at the query deadline, not at
the later run horizon. The cover arm uses its existing source-vote clause.
-/

namespace Consensus.Goldilocks.Dynasty.FinalProgress

open Shape Goldilocks.AsChainShape

variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- Every healed source written by the deadline is extended by a later honest cast. -/
theorem final_healed_votes_of_cover (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    {c : Nat} (hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst)
    (hzb : Healing.cutZ Q.params.toParams Q.gst ≤ Q.deadline)
    (hsnap : Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst))
    (reset : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hab : a ≤ Q.deadline)
    (hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a)
    (hfloor : Q.params.slot (AC.gbar Q.gst) + 3 ≤ Q.params.slot a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {B : Blk Q.params} {s : Nat}
    (hB : Compose.Growing.HealedOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
      (Healing.Growing.healedLockFloor Q.params a)
      (Healing.Growing.healedOriginFloor Q.params a) B s Q.deadline) :
    ∀ y i e, Compose.Growing.HVoteAt Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) y i e →
      Q.trace.time i ≤ Q.deadline → s < e.msg.slot →
      AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg B := by
  rcases hcover with hq | hc
  swap
  · exact hc.s2 B s hB
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨hK, hcf⟩ := final_committee_faults Q
  obtain ⟨_, hnet, _, hawake, _⟩ := final_native_regime Q (hi := Q.deadline) le_rfl
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  have hsync := final_syncACAt Q (hi := Q.deadline) le_rfl
  apply Generic.selected_healed_votes_of_reset G src hr.toLocalRun
    (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
    (Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn Q.valid _ _ _)
    hac hK
    (fun t d ht hthi hd hdhi hne => hcf t d ht
      (hthi.trans Q.deadline_bounded) hd (hdhi.trans Q.deadline_bounded) hne)
    le_rfl (S.committeeSize_pos _ Q.hn) hawake
    hsync
    ?_ (nativeChainAccountabilityFacts S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget Q.deadline) hz0 hzb hsnap ?_ ?_ reset hab hqa hfloor hB
  · intro x q D hx ha hqg y i ell hy hc htime hFD
    exact Simulation.projectedTrace_historical_ac_catch S policy Q.run.2 Q.hn
      Q.valid Q.noCollision hnet
      (final_native_regime Q (hi := Q.deadline) le_rfl).2.2.1
      hx ha hqg hy hc htime hFD
  · intro x r m O ho hrb y i e hy hib hv hms
    obtain ⟨ell, hc⟩ := hv
    exact native_high_origin_votes_before S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget.1 Q.observationBudget Q.gst Q.deadline
      Q.deadline_bounded _ _ _ _ _ _ hr.toLocalRun
      (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
      (Simulation.projectedTrace_selectedEventLaws S policy Q.run.2 Q.hn Q.valid _ _ _)
      (Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn Q.valid _ _ _)
      (NodeAsChainShape.CanonicalTrace.runCommittee Q.run.2) (1 / 2) hac hK
      (fun t d ht hthi hd hdhi hne => hcf t d ht
        (hthi.trans Q.deadline_bounded) hd (hdhi.trans Q.deadline_bounded) hne)
      le_rfl (S.committeeSize_pos _ Q.hn) hawake c hz0 hzb hsnap hq
      (final_syncACAt Q (hi := Q.run.2.horizon) le_rfl) i hib x r m O ho hrb y ell e hy hc hms
  · intro y i ell e hy hib hc E D hE hET hEh hED hlt
    have hD := (Anc.mem hED (fun h => by subst D; omega)).2
    exact native_left_entry_vote_origin S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
      Q.observationBudget.1 Q.gst hz0 (hzb.trans Q.deadline_bounded)
      _ _ _ _ _ _ hr.toLocalRun
      (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
      (Simulation.projectedTrace_selectedEventLaws S policy Q.run.2 Q.hn Q.valid _ _ _)
      (Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn Q.valid _ _ _)
      _ _ hac hK y i c hy (hib.trans Q.deadline_bounded) hsnap
      (fun D hD => hib.trans (hq D hD)) hc hD hE hET hEh hED hlt

set_option backward.isDefEq.respectTransparency false in
/-- Healed sources written by the deadline are compatible, also inside quarantine. -/
theorem final_healed_compatible_of_cover (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    {c : Nat} (hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst)
    (hzb : Healing.cutZ Q.params.toParams Q.gst ≤ Q.deadline)
    (hsnap : Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst))
    (reset : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hab : a ≤ Q.deadline)
    (hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a)
    (hfloor : Q.params.slot (AC.gbar Q.gst) + 3 ≤ Q.params.slot a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {B C : Blk Q.params} {s u : Nat}
    (hB : Compose.Growing.HealedOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
      (Healing.Growing.healedLockFloor Q.params a)
      (Healing.Growing.healedOriginFloor Q.params a) B s Q.deadline)
    (hC : Compose.Growing.HealedOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
      (Healing.Growing.healedLockFloor Q.params a)
      (Healing.Growing.healedOriginFloor Q.params a) C u Q.deadline) :
    Compatible (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C := by
  have votes := fun {C s} => final_healed_votes_of_cover Q hz0 hzb hsnap reset hab hqa
    hfloor hcover (B := C) (s := s)
  have high := final_high_origin_votes_of_cover Q hcover
  rcases hcover with hq | hc
  swap
  · exact hc.s1 B s C u hB hC
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨hK, hcf⟩ := final_committee_faults Q
  obtain ⟨_, _, _, hawake, _⟩ := final_native_regime Q (hi := Q.deadline) le_rfl
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  apply Generic.selected_healed_compatible_of_votes G src hr.toLocalRun
    (Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn Q.valid _ _ _)
    hac hK
    (fun t d ht hthi hd hdhi hne => hcf t d ht
      (hthi.trans Q.deadline_bounded) hd (hdhi.trans Q.deadline_bounded) hne)
    le_rfl (S.committeeSize_pos _ Q.hn) hawake
    (final_syncACAt Q (hi := Q.deadline) le_rfl) hfloor
    (fun C s hC => votes hC) ?_ hB hC
  intro x i s C x' i' s' C' ho hib ho' hib'
  exact high.2 ho hib ho' hib'

end Consensus.Goldilocks.Dynasty.FinalProgress

end
