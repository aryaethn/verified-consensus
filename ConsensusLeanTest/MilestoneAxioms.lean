module
public import ConsensusLean.ProtocolBlocks.Proofs.FGSafety.Main
public import ConsensusLean.ProtocolBlocks.Proofs.FGStore.Main
public import ConsensusLean.Instances.Goldilocks.Proofs.ACBase.Main
public import ConsensusLean.ProtocolBlocks.Proofs.ComposeAnyAC.Main
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Induction
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.Continuation.Main
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.SleepyGrowth.Main
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.OptimisticInclusion.Main
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.ForwardSecure.Main
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.CacheAcceptance
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Compose.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.HeadViability.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.LaterProposalRejectsUnavailableFull.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.NextProposalFullAvailable.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.PaymentNonInterference.Main
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.WaitingNoReleaseNoCharge.Main

@[expose] public section

/-! # Proved Goldilocks milestones (not certified)

The finished Goldilocks milestones other than the obligations endpoint, each a theorem whose
statement is the milestone definition itself (`Instances/Goldilocks/Milestones/Statements`),
proved by its milestone proof. They are not Challenge statements and not on the trusted surface
(`docs/decisions.md` §"Trusted surface and Challenge scope"). These named theorems keep each one
proved: check.sh step 3b gates their closure (no unfinished proof, no other axiom), and the pins
below fail on a new axiom. -/

-- `#guard_msgs in #print axioms` puts the command off column 0; the pinned messages are longer
-- than 100 columns.
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- Goldilocks M₁, FG safety. -/
theorem Consensus.Goldilocks.FG.fGSafety : Consensus.Goldilocks.FG.FGSafety :=
  Consensus.ProtocolBlocks.FG.fg_safety

/-- Goldilocks FGStore, part 1: one FG store. -/
theorem Consensus.Goldilocks.Store.fGStoreLocal : Consensus.Goldilocks.Store.FGStoreLocal :=
  Consensus.ProtocolBlocks.Store.fg_store_local

/-- Goldilocks ACBase, the AC interface and the AC's foundations. -/
theorem Consensus.Goldilocks.AC.aCBase : Consensus.Goldilocks.AC.ACBase :=
  Consensus.Goldilocks.AC.acBase

/-- Goldilocks ACBase: the AC trace contract gives reachable states. -/
theorem Consensus.Goldilocks.localRunReachable : Consensus.Goldilocks.LocalRunReachable :=
  fun _ _ _ _ _ _ h => Consensus.Goldilocks.localRun_reachable h

/-- Goldilocks Compose/AnyAC: the interface statements (C0.1, C0.3), for any AC. -/
theorem Consensus.Goldilocks.Compose.composeInterfaceStatements :
    Consensus.Goldilocks.Compose.ComposeInterfaceStatements :=
  fun P FGP A => Consensus.ProtocolBlocks.Compose.compose_interface_statements P FGP A .beacon

/-- Goldilocks Compose/AnyAC: the node statements (C0.2, C0.4, C0.5), for any AC. -/
theorem Consensus.Goldilocks.Compose.composeNodeStatements :
    Consensus.Goldilocks.Compose.ComposeNodeStatements :=
  fun P A proposer dg self =>
    Consensus.ProtocolBlocks.Compose.compose_node_statements P A proposer dg self .beacon

/-! Goldilocks Persist: part 1, the run statements (Compose/Run), and part 2, C1.1 and its
corollary (Compose/Persist). -/

/-- Goldilocks Persist: `EventOrder`. -/
theorem Consensus.Goldilocks.Compose.eventOrder : Consensus.Goldilocks.Compose.EventOrder :=
  Consensus.Goldilocks.Compose.event_order

/-- Goldilocks Persist: `ReadyImpliesJoined`. -/
theorem Consensus.Goldilocks.Compose.readyImpliesJoined :
    Consensus.Goldilocks.Compose.ReadyImpliesJoined :=
  Consensus.Goldilocks.Compose.ready_implies_joined

/-- Goldilocks Persist: `ACProjection`. -/
theorem Consensus.Goldilocks.Compose.aCProjection : Consensus.Goldilocks.Compose.ACProjection :=
  Consensus.Goldilocks.Compose.ac_projection

/-- Goldilocks Persist: `FGProjection`. -/
theorem Consensus.Goldilocks.Compose.fGProjection : Consensus.Goldilocks.Compose.FGProjection :=
  Consensus.Goldilocks.Compose.fg_projection

/-- Goldilocks Persist: `GoldilocksACProjection`. -/
theorem Consensus.Goldilocks.Compose.goldilocksACProjection :
    Consensus.Goldilocks.Compose.GoldilocksACProjection :=
  Consensus.Goldilocks.Compose.goldilocks_ac_projection

/-- Goldilocks Persist: `GroupStatesReachable`. -/
theorem Consensus.Goldilocks.Compose.groupStatesReachable :
    Consensus.Goldilocks.Compose.GroupStatesReachable :=
  Consensus.Goldilocks.Compose.group_states_reachable

/-- Goldilocks Persist: `SyncProjection`. -/
theorem Consensus.Goldilocks.Compose.syncProjection : Consensus.Goldilocks.Compose.SyncProjection :=
  Consensus.Goldilocks.Compose.sync_projection

/-- Goldilocks Persist: `JoinedProjection`. -/
theorem Consensus.Goldilocks.Compose.joinedProjection :
    Consensus.Goldilocks.Compose.JoinedProjection :=
  Consensus.Goldilocks.Compose.joined_projection

/-! Goldilocks Regimes: sleepy strict growth (R.2) at a committee, under growing faults
(`Results/Statements/SleepyGrowth`). -/

/-- Goldilocks Regimes: `Growing.GrowSleepy`. -/
theorem Consensus.Goldilocks.Regimes.Growing.growSleepy :
    Consensus.Goldilocks.Regimes.Growing.GrowSleepy :=
  Consensus.Goldilocks.Regimes.Growing.grow_sleepy

/-- Goldilocks Regimes: `Obligations.Growing.SleepyGrowFinite`, the finite engine growth row. -/
theorem Consensus.Goldilocks.Obligations.Growing.sleepyGrowFinite :
    Consensus.Goldilocks.Obligations.Growing.SleepyGrowFinite :=
  Consensus.Goldilocks.Obligations.Growing.sleepy_grow_finite_at

/-! Goldilocks Regimes: optimistic inclusion at a committee, under growing faults
(`Results/Statements/OptimisticInclusion`), an internal result on confirmation speed. -/

/-- Goldilocks Regimes: `Growing.OptimisticInclusion`. -/
theorem Consensus.Goldilocks.Regimes.Growing.optimisticInclusion :
    Consensus.Goldilocks.Regimes.Growing.OptimisticInclusion :=
  Consensus.Goldilocks.Regimes.Growing.optimistic_inclusion

/-! Goldilocks Regimes: forward-secure vote keys
(`Results/Statements/OptimisticInclusionForwardSecure`), internal results. -/

/-- Goldilocks Regimes: `Growing.OptimisticInclusionForwardSecure`. -/
theorem Consensus.Goldilocks.Regimes.Growing.optimisticInclusionForwardSecure :
    Consensus.Goldilocks.Regimes.Growing.OptimisticInclusionForwardSecure :=
  Consensus.Goldilocks.Regimes.Growing.optimistic_inclusion_forward_secure

/-- Goldilocks Regimes: `Growing.HonestVotesByDeadline`. -/
theorem Consensus.Goldilocks.Regimes.Growing.honestVotesByDeadline :
    Consensus.Goldilocks.Regimes.Growing.HonestVotesByDeadline :=
  Consensus.Goldilocks.Regimes.Growing.honest_votes_by_deadline

/-! Goldilocks Healing: G1.9 (b), cache acceptance, under growing faults
(`Healing/Growing/Run`, the growing form of HR.5). -/

/-- Goldilocks Healing: `Growing.CacheAcceptance` (G1.9 (b)). -/
theorem Consensus.Goldilocks.Healing.Growing.cacheAcceptance :
    Consensus.Goldilocks.Healing.Growing.CacheAcceptance :=
  Consensus.Goldilocks.Healing.Growing.cache_acceptance

/-! ## Axiom pins -/

/-- info: 'Consensus.Goldilocks.FG.fGSafety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.FG.fGSafety

/-- info: 'Consensus.Goldilocks.Store.fGStoreLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Store.fGStoreLocal

/-- info: 'Consensus.Goldilocks.AC.aCBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.AC.aCBase

/-- info: 'Consensus.Goldilocks.localRunReachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.localRunReachable

/-- info: 'Consensus.Goldilocks.Compose.composeInterfaceStatements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.composeInterfaceStatements

/-- info: 'Consensus.Goldilocks.Compose.composeNodeStatements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.composeNodeStatements

/-- info: 'Consensus.Goldilocks.Compose.eventOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.eventOrder

/-- info: 'Consensus.Goldilocks.Compose.readyImpliesJoined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.readyImpliesJoined

/-- info: 'Consensus.Goldilocks.Compose.aCProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.aCProjection

/-- info: 'Consensus.Goldilocks.Compose.fGProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.fGProjection

/-- info: 'Consensus.Goldilocks.Compose.goldilocksACProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.goldilocksACProjection

/-- info: 'Consensus.Goldilocks.Compose.groupStatesReachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.groupStatesReachable

/-- info: 'Consensus.Goldilocks.Compose.syncProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.syncProjection

/-- info: 'Consensus.Goldilocks.Compose.joinedProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.Compose.joinedProjection

/--
info: 'Consensus.Goldilocks.Regimes.Growing.growSleepy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Goldilocks.Regimes.Growing.growSleepy

/--
info: 'Consensus.Goldilocks.Obligations.Growing.sleepyGrowFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Goldilocks.Obligations.Growing.sleepyGrowFinite

/--
info: 'Consensus.Goldilocks.Regimes.Growing.optimisticInclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Goldilocks.Regimes.Growing.optimisticInclusion

/--
info: 'Consensus.Goldilocks.Regimes.Growing.optimisticInclusionForwardSecure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Goldilocks.Regimes.Growing.optimisticInclusionForwardSecure

/--
info: 'Consensus.Goldilocks.Regimes.Growing.honestVotesByDeadline' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Goldilocks.Regimes.Growing.honestVotesByDeadline

/--
info: 'Consensus.Goldilocks.Healing.Growing.cacheAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Goldilocks.Healing.Growing.cacheAcceptance

/-- info: 'Consensus.Goldilocks.goldilocks_continues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.Goldilocks.goldilocks_continues

/-- info: 'Consensus.EpbsGoldilocks.reqHeads_epbsAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.reqHeads_epbsAC

/-- info: 'Consensus.EpbsGoldilocks.requirements_epbsAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.requirements_epbsAC

/-- info: 'Consensus.EpbsGoldilocks.requirements_from_epbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.requirements_from_epbs

/-- info: 'Consensus.EpbsGoldilocks.fg_projection_epbsAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.fg_projection_epbsAC

/-- info: 'Consensus.EpbsGoldilocks.compose_interface_epbsAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.compose_interface_epbsAC

/-- info: 'Consensus.EpbsGoldilocks.compose_node_epbsAC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.compose_node_epbsAC

-- ePBS Goldilocks G4(a), finalized-output safety and accountability.
/-- info: 'Consensus.EpbsGoldilocks.Correct.finalMonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.Correct.finalMonotone

/-- info: 'Consensus.EpbsGoldilocks.Correct.nonFraming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.Correct.nonFraming

/-- info: 'Consensus.EpbsGoldilocks.Correct.finalAccountable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.Correct.finalAccountable

-- ePBS Goldilocks G4(a), correctness with the network service premise proved.
/-- info: 'Consensus.EpbsGoldilocks.Correct.correct_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.Correct.correct_of_valid

-- ePBS Goldilocks G4(c), payment erasure: a protected statement, proved directly.
/-- info: 'Consensus.EpbsGoldilocks.payment_non_interference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.payment_non_interference

/-- info: 'Consensus.EpbsGoldilocks.nextProposalFullAvailable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.nextProposalFullAvailable

/--
info: 'Consensus.EpbsGoldilocks.laterProposalRejectsUnavailableFull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.laterProposalRejectsUnavailableFull

/-- info: 'Consensus.EpbsGoldilocks.waiting_no_release_no_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Consensus.EpbsGoldilocks.waiting_no_release_no_charge

end
