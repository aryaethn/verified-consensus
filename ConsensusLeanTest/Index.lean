module
public import ConsensusLeanTest.Blocks.Basic
public import ConsensusLeanTest.Fixtures.Common
public import ConsensusLeanTest.Shape.Controls
public import ConsensusLeanTest.Gaps
public import ConsensusLeanTest.Goldilocks.Refinement.Obligations
public import ConsensusLeanTest.Goldilocks.Refinement.Simulation
public import ConsensusLeanTest.Goldilocks.Regimes.ProposerHold
public import ConsensusLeanTest.Goldilocks.Regimes.OptimisticInclusionForwardSecureRun
public import ConsensusLeanTest.Goldilocks.Regimes.ForwardSecureModel
public import ConsensusLeanTest.Goldilocks.Run.LateRelease
public import ConsensusLeanTest.Problem.Continuation
public import ConsensusLeanTest.Problem.CorrectProtocol
public import ConsensusLeanTest.Shape.Leaks
public import ConsensusLeanTest.Model.Lift
public import ConsensusLeanTest.Model.Basic
public import ConsensusLeanTest.Problem.Network
public import ConsensusLeanTest.Problem.Properties
public import ConsensusLeanTest.Shape.Realizable
public import ConsensusLeanTest.Problem.Regimes
public import ConsensusLeanTest.Shape.Basic
public import ConsensusLeanTest.Fixtures.Support
public import ConsensusLeanTest.Shape.Vacuity
public import ConsensusLeanTest.Valset.Controls
public import ConsensusLean
public import Solution

/-! # Name index

Every name a reviewer or the docs rely on, checked to exist by the build:
`example := ``X` is a resolved name literal, which fails unless `X` is a declaration
(`example := @X` would also accept a field projection of a constant, e.g. `@c.field`).
This checks **existence only**, not strength: what a test
proves is its own statement (compiled in the gate). The declaration check
(`scripts/check.sh`, EthLib check-decls) scans every declaration of every module.

Kept here: the endpoint theorems, every theorem of the rejecting-test files
(`Problem`, `Network`, `Regimes`, `CorrectProtocol`, `Continuation`, `Leaks`, `Vacuity`), the
names cited by `Gaps` and the Goldilocks sheet, the former audit list, and every name cited by
the docs that check.sh step 12 checks against this file (`doc_name_files` in
`scripts/boundaries.toml`). -/

/-! ## Endpoints -/

example := ``Consensus.Review.DynamicObligationsSufficient
example := ``Consensus.Review.DynamicObligationsSufficientOn
example := ``Consensus.Review.DynamicRegimesRealizable
example := ``Consensus.Review.DynamicExtractionFaithful
example := ``Consensus.Valset.DynamicCorrect
example := ``Consensus.Valset.DynamicCorrectOn
example := ``Consensus.Valset.CorrectProtocol
example := ``Consensus.Valset.CorrectProtocolOn

example := ``Consensus.Review.ObligationsSufficient
example := ``Consensus.Review.ObligationsSufficientOn
example := ``Consensus.Review.RegimesRealizable
example := ``Consensus.Review.LogFaithful
example := ``Consensus.Review.HeldIffServed
example := ``Consensus.Goldilocks.GoldilocksCorrectWithExcuses
example := ``Consensus.Goldilocks.goldilocksCorrectWithExcuses
example := ``Consensus.Goldilocks.Obligations.Test.Contract.goldilocksCorrectWithExcuses_nonvacuous
example := ``Consensus.Goldilocks.Obligations.Test.Contract.goldilocks_committeeOne
example := ``Consensus.Goldilocks.Obligations.Test.Contract.committeeOne_realizable
example := ``Consensus.Goldilocks.Obligations.Test.Contract.committeeOne_selected_ne_univ
example := ``Consensus.Goldilocks.Obligations.Test.Contract.committeeOne_outage_witness
example := ``Consensus.Goldilocks.Obligations.Test.Contract.committeeOne_sleepy_witness
example := ``Consensus.Review.obligationsSufficient
example := ``Consensus.Review.obligationsSufficientOn
example := ``Consensus.Review.regimesRealizable
example := ``Consensus.Review.logFaithful
example := ``Consensus.Review.heldIffServed
example := ``Consensus.Shape.ShapeObligations.correct
example := ``Consensus.Shape.ShapeObligationsOn.correct
example := ``Consensus.Shape.ShapeObligations.activeService
example := ``Consensus.Shape.refinement
example := ``Consensus.Shape.regimes_realizable
example := ``Consensus.Model.sysOf_adequate

/-! ## L0 (problem and facts) -/

example := ``Consensus.CommLog.Delivers.prefix
example := ``Consensus.CommLog.Delivers.reindex
example := ``Consensus.CommLog.EagerFrom.delivers
example := ``Consensus.CommLog.EagerFrom.psync
example := ``Consensus.CommLog.EagerFrom.syncUntil
example := ``Consensus.CommLog.PSync.mono
example := ``Consensus.CommLog.PSync.syncUntil_zero
example := ``Consensus.EnvPoint.EtaReadyAbove.awakeForm
example := ``Consensus.EnvPoint.EtaReadyAbove.mono
example := ``Consensus.EnvPoint.EtaReadyAbove.readyAbove
example := ``Consensus.EnvPoint.EtaSleepyOn.mono
example := ``Consensus.EnvPoint.EtaSleepyOn.sleepyOn
example := ``Consensus.EnvPoint.HealthyOn.awakeOfAll
example := ``Consensus.EnvPoint.HealthyOn.faultsBelow
example := ``Consensus.EnvPoint.etaReadyAbove_zero
example := ``Consensus.EnvPoint.etaSet_mono
example := ``Consensus.EnvPoint.etaSleepyOn_zero
example := ``Consensus.EnvPoint.readyAbove_iff_union
example := ``Consensus.EnvPoint.readyAt_subset_awakeAt
example := ``Consensus.CorrectProtocol.final_agree
example := ``Consensus.CorrectProtocol.final_safe_healthy
example := ``Consensus.CorrectProtocol.healedSafe_prefix
example := ``Consensus.CorrectProtocol.outage_prefix
example := ``Consensus.CorrectProtocol.persists_final_compatible
example := ``Consensus.CorrectProtocol.served
example := ``Consensus.CorrectProtocol.sleepySafe_prefix
example := ``Consensus.Params.standard_admissible
example := ``Consensus.System.Healthy.of_le
example := ``Consensus.System.Outage.of_le
example := ``Consensus.System.Sleepy.of_le
example := ``Consensus.System.outage_eta_zero
example := ``Consensus.System.cDur_of_catchUp
example := ``Consensus.System.agree_of_accountable
example := ``Consensus.Trace.PrefixOf.endCut_eq
example := ``Consensus.Trace.PrefixOf.protectedReadyUpTo
example := ``Consensus.Trace.PrefixOf.readySafeUpTo
example := ``Consensus.Trace.TxLive.served

example := ``Consensus.System.Sleepy
example := ``Consensus.System.Healthy
example := ``Consensus.System.Outage
example := ``Consensus.System.recoveryAt
example := ``Consensus.System.cDur
example := ``Consensus.System.heal
example := ``Consensus.System.ready
example := ``Consensus.System.lat
example := ``Consensus.Behaviour.healthyLive
example := ``Consensus.Behaviour.finalAccountable
example := ``Consensus.Trace.ReadySafeUpTo
example := ``Consensus.CommLog.SendsFromZero

/-! ## L1 (model and proofs) -/
example := ``Consensus.Model.Run.mem_viewIdx_iff
example := ``Consensus.Model.Run.seen_source
example := ``Consensus.Model.Run.viewIdx_mono

example := ``Consensus.Model.Obj.Contains.trans
example := ``Consensus.Model.Run.SameTrace.log_eq
example := ``Consensus.Model.Run.tick_signer
example := ``Consensus.Model.Run.tick_flat
example := ``Consensus.Model.Run.releases_provenance
example := ``Consensus.Model.Run.credentials_of_causal
example := ``Consensus.Model.Run.held_iff_served
example := ``Consensus.Model.Run.honestNeverSlashed
example := ``Consensus.Model.Run.log_sendsFromZero
example := ``Consensus.Model.Run.not_hashCollision_of_injective
example := ``Consensus.Model.Run.not_slashable_of_causal
example := ``Consensus.Model.Run.rehash_trace
example := ``Consensus.Model.Run.selected_of_observed
example := ``Consensus.Model.Run.signed_seen_released
example := ``Consensus.Model.Run.truncate_prefix
example := ``Consensus.Model.Run.truncate_valid
example := ``Consensus.Model.Run.txHeld_mem_mempool
example := ``Consensus.Model.SelSpec.admits_exists
example := ``Consensus.Model.canonical_run_from
example := ``Consensus.Model.canonical_run_from_causal
example := ``Consensus.Model.holds_of_injective
example := ``Consensus.Model.mem_honestEvidence_iff
example := ``Consensus.Model.protects
example := ``Consensus.Model.protects_iff
example := ``Consensus.Model.releaseAll_noConflict
example := ``Consensus.Model.sysOf_delivers_iff
example := ``Consensus.Model.sysOf_eagerFrom
example := ``Consensus.Model.sysOf_laws
example := ``Consensus.Model.sysOf_log_faithful
example := ``Consensus.Model.sysOf_nonFraming

/-! ## Blocks -/

example := ``Consensus.Blocks.NotReadyOn.mono
example := ``Consensus.Blocks.NotReadyOn.of_card_le
example := ``Consensus.Blocks.NotReadyOn.readyAt_nonempty
example := ``Consensus.Blocks.NotReadyOn.shrink
example := ``Consensus.Blocks.Pattern.range
example := ``Consensus.Blocks.Pattern.span_le
example := ``Consensus.Blocks.Pattern.span_range
example := ``Consensus.Blocks.PatternRecurrence.exists_honest
example := ``Consensus.Blocks.PatternRecurrence.exists_inside
example := ``Consensus.Blocks.PatternRecurrence.mono
example := ``Consensus.Blocks.PatternRecurrence.reads_upTo
example := ``Consensus.Blocks.PatternRecurrence.shrink
example := ``Consensus.Blocks.PatternRecurrence.single_of_zero
example := ``Consensus.Blocks.ledgerOf_prefix
example := ``Consensus.Blocks.patternRecurrence_of_all
example := ``Consensus.Blocks.patternRecurrence_of_periodic
example := ``Consensus.Blocks.Recurrence.exists_bad_slot
example := ``Consensus.Blocks.Recurrence.pattern_good
example := ``Consensus.Blocks.Recurrence.BadSlotSlack

/-! ## L2 (shape) and test values -/

example := ``Consensus.Shape.ShapeObligations.behaviour
example := ``Consensus.Shape.ProgressFits
example := ``Consensus.Shape.ProgressReq.Fits
example := ``Consensus.Shape.ProgressReq.Tolerates
example := ``Consensus.Shape.ProgressTolerant
example := ``Consensus.Shape.ProposalLive.ready
example := ``Consensus.Shape.ProposalLiveReady.of_noReady
example := ``Consensus.Shape.RealizableActive.toRealizable
example := ``Consensus.Shape.BadProposerEvery
example := ``Consensus.Shape.badSlotRole
example := ``Consensus.Shape.badSel
example := ``Consensus.Shape.badSel_admits
example := ``Consensus.Shape.badSel_bad
example := ``Consensus.Shape.badSel_good_mem
example := ``Consensus.Shape.bad_selection
example := ``Consensus.Shape.ShapeClaimsAt
example := ``Consensus.Shape.active_relay
example := ``Consensus.Shape.bftContract_admissible
example := ``Consensus.Shape.coverage
example := ``Consensus.Shape.etaReadyAbove_of_card
example := ``Consensus.Shape.gst_le_heal
example := ``Consensus.Shape.healthy_witness
example := ``Consensus.Shape.healthy_witness_sel
example := ``Consensus.Shape.real_run_sel
example := ``Consensus.Shape.honestProposal_payload
example := ``Consensus.Shape.ledgerTrace
example := ``Consensus.Shape.one_lt_beta_mul_card
example := ``Consensus.Shape.outage_witness
example := ``Consensus.Shape.proposalLive_txLive
example := ``Consensus.Shape.shapeProgress
example := ``Consensus.Shape.sleepyStress_witness
example := ``Consensus.Shape.sleepy_witness
example := ``Consensus.Shape.streamletContract_progressFits
example := ``Consensus.Shape.streamletContract_progressTolerant
example := ``Consensus.Shape.tendermintContract_progressFits
example := ``Consensus.Shape.tendermintContract_progressTolerant

/-! ## Goldilocks FG (milestone M₁) -/

example := ``Consensus.Goldilocks.FG.FGParams
example := ``Consensus.Goldilocks.FG.FGParams.q
example := ``Consensus.Goldilocks.FG.Att
example := ``Consensus.Goldilocks.FG.FGBlock
example := ``Consensus.Goldilocks.FG.ChainState
example := ``Consensus.Goldilocks.FG.ChainState.previousHeightJustified
example := ``Consensus.Goldilocks.FG.Att.WellFormed
example := ``Consensus.Goldilocks.FG.ChainState.validAtt
example := ``Consensus.Goldilocks.FG.ChainState.processAtt
example := ``Consensus.Goldilocks.FG.FGParams.heightEvents
example := ``Consensus.Goldilocks.FG.FGParams.stateTransition
example := ``Consensus.Goldilocks.FG.FGParams.chainState
example := ``Consensus.Goldilocks.FG.Record
example := ``Consensus.Goldilocks.FG.Record.createAtt
example := ``Consensus.Goldilocks.FG.Record.run
example := ``Consensus.Goldilocks.FG.slashable
example := ``Consensus.Goldilocks.FG.QuorumIntersection
example := ``Consensus.Goldilocks.FG.ChainInvariants
example := ``Consensus.Goldilocks.FG.HeightStep
example := ``Consensus.Goldilocks.FG.GatedConsumption
example := ``Consensus.Goldilocks.FG.FinalityBeforeGate
example := ``Consensus.Goldilocks.FG.Retention
example := ``Consensus.Goldilocks.FG.Aggregation
example := ``Consensus.Goldilocks.FG.ClientSafety
example := ``Consensus.Goldilocks.FG.AccountableSafety
example := ``Consensus.Goldilocks.FG.FGSafety

/-! ## Goldilocks Common and Frame

Claim names are preserved in `Lemmas/Common/Claims` and `Lemmas/AC/FrameClaims`, outside the
trusted surface; the frame-sequence vocabulary also lives in the latter. -/

example := ``Consensus.Goldilocks.Anc
example := ``Consensus.Goldilocks.AncAntisymm
example := ``Consensus.Goldilocks.AncTotal
example := ``Consensus.Goldilocks.Block
example := ``Consensus.Goldilocks.Block.RootOk
example := ``Consensus.Goldilocks.Coherent
example := ``Consensus.Goldilocks.CommonStatements
example := ``Consensus.Goldilocks.common_statements
example := ``Consensus.Goldilocks.Compatible
example := ``Consensus.Goldilocks.DeepestCommonAncestor
example := ``Consensus.Goldilocks.Digest
example := ``Consensus.Goldilocks.DigestDeterminesBlock
example := ``Consensus.Goldilocks.FrameEntersOnce
example := ``Consensus.Goldilocks.Frame
example := ``Consensus.Goldilocks.Frame.IsViableAncestor
example := ``Consensus.Goldilocks.Frame.Rooted
example := ``Consensus.Goldilocks.Frame.viableAncestor
example := ``Consensus.Goldilocks.Frame.viableTree
example := ``Consensus.Goldilocks.FrameOK
example := ``Consensus.Goldilocks.FrameSeq
example := ``Consensus.Goldilocks.FrameSeqIn
example := ``Consensus.Goldilocks.FrameStatements
example := ``Consensus.Goldilocks.frame_statements
example := ``Consensus.Goldilocks.FrameStep
example := ``Consensus.Goldilocks.FrameNeverReturns
example := ``Consensus.Goldilocks.Params
example := ``Consensus.Goldilocks.Params.IsPublic
example := ``Consensus.Goldilocks.Params.q
example := ``Consensus.Goldilocks.Params.slotOf
example := ``Consensus.Goldilocks.FrameParentClosed
example := ``Consensus.Goldilocks.ParentIn
example := ``Consensus.Goldilocks.FrameRetention
example := ``Consensus.Goldilocks.SlotOfSpec
example := ``Consensus.Goldilocks.FrameStepAddsBlock
example := ``Consensus.Goldilocks.ViableAncestorExists
example := ``Consensus.Goldilocks.ViableAncestorSelf
example := ``Consensus.Goldilocks.ViableTreeAncestorClosed

/-! ## Goldilocks FGStore (a milestone PR appends here only) -/

example := ``Consensus.Goldilocks.Block.fgView
example := ``Consensus.Goldilocks.NodeBlock
example := ``Consensus.Goldilocks.Params.fg
example := ``Consensus.Goldilocks.Params.genesisBlock
example := ``Consensus.Goldilocks.Store
example := ``Consensus.Goldilocks.Store.AcceptIsFrameStep
example := ``Consensus.Goldilocks.Store.AcceptedTree
example := ``Consensus.Goldilocks.Store.Anc
example := ``Consensus.Goldilocks.Store.CacheInvariants
example := ``Consensus.Goldilocks.Store.ChainStateOfChain
example := ``Consensus.Goldilocks.Store.FGStoreLocal
example := ``Consensus.Goldilocks.Store.FGStoreLocalAt
example := ``Consensus.Goldilocks.Store.FinalizedMonotone
example := ``Consensus.Goldilocks.Store.FrameRealization
example := ``Consensus.Goldilocks.Store.EntryStateOfSource
example := ``Consensus.Goldilocks.FGLabel.Step
example := ``Consensus.Goldilocks.FGLabel.processed
example := ``Consensus.Goldilocks.FGLocalRun
example := ``Consensus.Goldilocks.FGState
example := ``Consensus.Goldilocks.FGTrace
example := ``Consensus.Goldilocks.FGTrace.AcceptAt
example := ``Consensus.Goldilocks.FGTrace.ProcessAt
example := ``Consensus.Goldilocks.FGTrace.SignAt
example := ``Consensus.Goldilocks.Store.Growing.FGStoreTrace
example := ``Consensus.Goldilocks.Store.Growing.FGStoreTraceAt
example := ``Consensus.Goldilocks.Store.IsEntry
example := ``Consensus.Goldilocks.Store.HonestProposal
example := ``Consensus.Goldilocks.Store.GoodWindow
example := ``Consensus.Goldilocks.Store.JustifiesEntry
example := ``Consensus.Goldilocks.Store.PreviousHeightJustifiedEntry
example := ``Consensus.Goldilocks.Store.PreviousHeightNotJustifiedEntry
example := ``Consensus.Goldilocks.Store.Crossing
example := ``Consensus.Goldilocks.Store.Coverage
example := ``Consensus.Goldilocks.Store.afterJustification
example := ``Consensus.Goldilocks.Store.CacheAcceptance
example := ``Consensus.Goldilocks.Store.Growing.FGStoreServiceAt
example := ``Consensus.Goldilocks.Store.Growing.FGStoreService
example := ``Consensus.Goldilocks.Store.FinalizedSafety
example := ``Consensus.Goldilocks.Store.QuorumFreeEntries
example := ``Consensus.Goldilocks.Store.namers
example := ``Consensus.Goldilocks.Store.HasViableDescendant
example := ``Consensus.Goldilocks.Store.IsViable
example := ``Consensus.Goldilocks.Store.LexLt
example := ``Consensus.Goldilocks.Store.LinkedFromGenesis
example := ``Consensus.Goldilocks.Store.OnChain
example := ``Consensus.Goldilocks.Store.Reachable
example := ``Consensus.Goldilocks.Store.Step
example := ``Consensus.Goldilocks.Store.TreeGrows
example := ``Consensus.Goldilocks.Store.addAtts
example := ``Consensus.Goldilocks.Store.attest
example := ``Consensus.Goldilocks.Store.init
example := ``Consensus.Goldilocks.Store.onAttestation
example := ``Consensus.Goldilocks.Store.onBlock
example := ``Consensus.Goldilocks.Store.proposalAttestations
example := ``Consensus.Goldilocks.Store.toFrame
example := ``Consensus.Goldilocks.Store.tree
example := ``Consensus.Goldilocks.Store.updateFinality

/-! ## Goldilocks ACBase (a milestone PR appends here only) -/

example := ``Consensus.Goldilocks.ACInterface
example := ``Consensus.Goldilocks.ACInterface.AtReachable
example := ``Consensus.Goldilocks.ACInterface.Call
example := ``Consensus.Goldilocks.ACInterface.CallOK
example := ``Consensus.Goldilocks.ACInterface.CallStep
example := ``Consensus.Goldilocks.ACInterface.FrameIn
example := ``Consensus.Goldilocks.ACInterface.HeadOK
example := ``Consensus.Goldilocks.ACInterface.InitialFrame
example := ``Consensus.Goldilocks.ACInterface.ReachableAt
example := ``Consensus.Goldilocks.ACInterface.ReqHeads
example := ``Consensus.Goldilocks.ACInterface.ReqOutputs
example := ``Consensus.Goldilocks.ACInterface.ReqPayload
example := ``Consensus.Goldilocks.ACInterface.ReqSource
example := ``Consensus.Goldilocks.ACInterface.Requirements
example := ``Consensus.Goldilocks.ACInterface.step
example := ``Consensus.Goldilocks.ACLabel
example := ``Consensus.Goldilocks.ACLocalRun
example := ``Consensus.Goldilocks.ACTrace
example := ``Consensus.Goldilocks.ACTrace.deadline
example := ``Consensus.Goldilocks.ACTrace.lastWake
example := ``Consensus.Goldilocks.DutyHead
example := ``Consensus.Goldilocks.Emission
example := ``Consensus.Goldilocks.LocalRunReachable
example := ``Consensus.Goldilocks.AC.ACBase
example := ``Consensus.Goldilocks.AC.ACBaseAt
example := ``Consensus.Goldilocks.AC.AdmissionSlots
example := ``Consensus.Goldilocks.AC.BlockAddsOnlyOwnVote
example := ``Consensus.Goldilocks.AC.CandidatesChain
example := ``Consensus.Goldilocks.AC.Carry
example := ``Consensus.Goldilocks.AC.CarryAt
example := ``Consensus.Goldilocks.AC.ETime
example := ``Consensus.Goldilocks.AC.FaultBound
example := ``Consensus.Goldilocks.AC.InTree
example := ``Consensus.Goldilocks.AC.InterfaceRequirements
example := ``Consensus.Goldilocks.AC.JoinedAt
example := ``Consensus.Goldilocks.AC.JoinedAwake
example := ``Consensus.Goldilocks.AC.JoinedFrom
example := ``Consensus.Goldilocks.AC.JoinedKeepsVotes
example := ``Consensus.Goldilocks.AC.LiveLocksChain
example := ``Consensus.Goldilocks.AC.Lock
example := ``Consensus.Goldilocks.AC.LockExpiry
example := ``Consensus.Goldilocks.AC.LockToTip
example := ``Consensus.Goldilocks.AC.LocksMoveBack
example := ``Consensus.Goldilocks.AC.MajorityChain
example := ``Consensus.Goldilocks.AC.MergedOpponents
example := ``Consensus.Goldilocks.AC.MovesBack
example := ``Consensus.Goldilocks.AC.OneVotePerSlot
example := ``Consensus.Goldilocks.AC.OpponentsMonotone
example := ``Consensus.Goldilocks.AC.OptimisticChain
example := ``Consensus.Goldilocks.AC.Payload
example := ``Consensus.Goldilocks.AC.PoolCap
example := ``Consensus.Goldilocks.AC.ProposalPayloadValid
example := ``Consensus.Goldilocks.AC.ResolutionStable
example := ``Consensus.Goldilocks.AC.RestartState
example := ``Consensus.Goldilocks.AC.ACParams
example := ``Consensus.Goldilocks.AC.ACParams.c
example := ``Consensus.Goldilocks.AC.ACParams.ts
example := ``Consensus.Goldilocks.AC.ACState
example := ``Consensus.Goldilocks.AC.ACState.initial
example := ``Consensus.Goldilocks.AC.GTrace
example := ``Consensus.Goldilocks.AC.SlotArithmetic
example := ``Consensus.Goldilocks.AC.StampParent
example := ``Consensus.Goldilocks.AC.StampStable
example := ``Consensus.Goldilocks.AC.SupportInTree
example := ``Consensus.Goldilocks.AC.SupportersAntitone
example := ``Consensus.Goldilocks.AC.UnlockIdempotent
example := ``Consensus.Goldilocks.AC.UnlockNoFallback
example := ``Consensus.Goldilocks.AC.Vote
example := ``Consensus.Goldilocks.AC.acConfirmed
example := ``Consensus.Goldilocks.AC.acHead
example := ``Consensus.Goldilocks.AC.acOnBlock
example := ``Consensus.Goldilocks.AC.acOnMessage
example := ``Consensus.Goldilocks.AC.acOnTick
example := ``Consensus.Goldilocks.AC.acProposal
example := ``Consensus.Goldilocks.AC.acRestart
example := ``Consensus.Goldilocks.AC.acToFG
example := ``Consensus.Goldilocks.AC.addLocks
example := ``Consensus.Goldilocks.AC.admitVote
example := ``Consensus.Goldilocks.AC.conflictsWithLock
example := ``Consensus.Goldilocks.AC.deepest
example := ``Consensus.Goldilocks.AC.equivocators
example := ``Consensus.Goldilocks.AC.getAnchor
example := ``Consensus.Goldilocks.AC.getHead
example := ``Consensus.Goldilocks.AC.ghost
example := ``Consensus.Goldilocks.AC.headScore
example := ``Consensus.Goldilocks.AC.goldilocksAC
example := ``Consensus.Goldilocks.AC.joined
example := ``Consensus.Goldilocks.AC.latestView
example := ``Consensus.Goldilocks.AC.Lock.LiveAt
example := ``Consensus.Goldilocks.AC.fastExpiry
example := ``Consensus.Goldilocks.AC.liveLocks
example := ``Consensus.Goldilocks.AC.lookup
example := ``Consensus.Goldilocks.AC.mergedVoteView
example := ``Consensus.Goldilocks.AC.opponents
example := ``Consensus.Goldilocks.AC.optimisticConfirmation
example := ``Consensus.Goldilocks.AC.resolutionTime
example := ``Consensus.Goldilocks.AC.supporters
example := ``Consensus.Goldilocks.AC.tryVote
example := ``Consensus.Goldilocks.AC.unlock
example := ``Consensus.Goldilocks.AC.updateConfirmation
example := ``Consensus.Goldilocks.AC.validPayload
example := ``Consensus.Goldilocks.AC.voteView
example := ``Consensus.Goldilocks.AC.voterBlockTree
example := ``Consensus.Goldilocks.AC.voteDomain
example := ``Consensus.Goldilocks.SyncAC
example := ``Consensus.Goldilocks.Trace
example := ``Consensus.Goldilocks.Trace.CallAt
example := ``Consensus.Goldilocks.Trace.state
example := ``Consensus.Goldilocks.AC.ACParams.committeeSize
example := ``Consensus.Goldilocks.AC.ACState.mayVote

/-! ## Goldilocks ACSteps (a milestone PR appends here only) -/

example := ``Consensus.Goldilocks.AC.ACRun
example := ``Consensus.Goldilocks.AC.Growing.ACSteps
example := ``Consensus.Goldilocks.AC.Growing.ACStepsAt
example := ``Consensus.Goldilocks.AC.CastAt
example := ``Consensus.Goldilocks.AC.EarlierVotesExtend
example := ``Consensus.Goldilocks.AC.FastLockAt
example := ``Consensus.Goldilocks.AC.FastTest
example := ``Consensus.Goldilocks.AC.FastUpdateAt
example := ``Consensus.Goldilocks.AC.Growing.FirstTransfer
example := ``Consensus.Goldilocks.AC.HonestObjects
example := ``Consensus.Goldilocks.AC.Growing.NextTransfer
example := ``Consensus.Goldilocks.AC.OptimisticLockAt
example := ``Consensus.Goldilocks.AC.Growing.OptimisticNextUpdate
example := ``Consensus.Goldilocks.AC.OptimisticPoint
example := ``Consensus.Goldilocks.AC.Growing.OptimisticTransfer
example := ``Consensus.Goldilocks.AC.ProposalAt
example := ``Consensus.Goldilocks.AC.Growing.ProposerVotersAgree
example := ``Consensus.Goldilocks.AC.ResultAt
example := ``Consensus.Goldilocks.AC.Growing.ResultTransfer
example := ``Consensus.Goldilocks.AC.Growing.SourceAge
example := ``Consensus.Goldilocks.AC.ToFGAt
example := ``Consensus.Goldilocks.AC.UpdateAt
example := ``Consensus.Goldilocks.AC.ViableAtVote
example := ``Consensus.Goldilocks.AC.VoteExtends
example := ``Consensus.Goldilocks.AC.blockReceipt
example := ``Consensus.Goldilocks.AC.confirmationPath
example := ``Consensus.Goldilocks.AC.fastCounted
example := ``Consensus.Goldilocks.AC.fastSelect
example := ``Consensus.Goldilocks.AC.optimisticSelect
example := ``Consensus.Goldilocks.AC.CommitteeDict
example := ``Consensus.Goldilocks.AC.CommitteeDict.full
example := ``Consensus.Goldilocks.AC.CommitteeP
example := ``Consensus.Goldilocks.AC.CommitteeT
example := ``Consensus.Goldilocks.AC.FaultBoundK
example := ``Consensus.Goldilocks.AC.CommitteePAt
example := ``Consensus.Goldilocks.AC.CommitteeTAt

/-! ## Goldilocks Compose/AnyAC (a milestone PR appends here only) -/

example := ``Consensus.Goldilocks.NodeAC
example := ``Consensus.Goldilocks.NodeState
example := ``Consensus.Goldilocks.Node.init
example := ``Consensus.Goldilocks.Node.frame
example := ``Consensus.Goldilocks.FGLabel
example := ``Consensus.Goldilocks.Cut
example := ``Consensus.Goldilocks.Node.acCall
example := ``Consensus.Goldilocks.Node.acProposal
example := ``Consensus.Goldilocks.Node.acToFG
example := ``Consensus.Goldilocks.Node.onBlock
example := ``Consensus.Goldilocks.Node.onMessage
example := ``Consensus.Goldilocks.Node.onAttestation
example := ``Consensus.Goldilocks.Node.restart
example := ``Consensus.Goldilocks.Node.mkBlock
example := ``Consensus.Goldilocks.Node.proposeBlock
example := ``Consensus.Goldilocks.Node.attest
example := ``Consensus.Goldilocks.Node.TickStep
example := ``Consensus.Goldilocks.Node.tickSteps
example := ``Consensus.Goldilocks.Node.Proposes
example := ``Consensus.Goldilocks.Node.tickStep
example := ``Consensus.Goldilocks.Node.runSteps
example := ``Consensus.Goldilocks.Node.onTick
example := ``Consensus.Goldilocks.Node.Event
example := ``Consensus.Goldilocks.Node.exec
example := ``Consensus.Goldilocks.Node.WireOK
example := ``Consensus.Goldilocks.Node.Phase
example := ``Consensus.Goldilocks.Node.Phase.at
example := ``Consensus.Goldilocks.Node.Config
example := ``Consensus.Goldilocks.Node.Config.init
example := ``Consensus.Goldilocks.Node.EventOK
example := ``Consensus.Goldilocks.Node.Event.phaseAfter
example := ``Consensus.Goldilocks.Node.Step
example := ``Consensus.Goldilocks.Node.Reaches
example := ``Consensus.Goldilocks.Node.Reachable
example := ``Consensus.Goldilocks.Node.CutStep
example := ``Consensus.Goldilocks.Node.CutChain
example := ``Consensus.Goldilocks.Compose.createAtt_wellFormed
example := ``Consensus.Goldilocks.Compose.TipsNested
example := ``Consensus.Goldilocks.Compose.ProposalParentHeld
example := ``Consensus.Goldilocks.Compose.SourceHeld
example := ``Consensus.Goldilocks.Compose.DutyHeadsHeld
example := ``Consensus.Goldilocks.Compose.InterfaceStatements
example := ``Consensus.Goldilocks.Compose.ComposeInterfaceStatements
example := ``Consensus.Goldilocks.Compose.FinalizedMonotone
example := ``Consensus.Goldilocks.Compose.RestartKeepsFG
example := ``Consensus.Goldilocks.Compose.NoCollOn
example := ``Consensus.Goldilocks.Compose.HonestBlockAccepted
example := ``Consensus.Goldilocks.Compose.ProposalCuts
example := ``Consensus.Goldilocks.Compose.UpdateCuts
example := ``Consensus.Goldilocks.Compose.TickShape
example := ``Consensus.Goldilocks.Compose.TickOrder
example := ``Consensus.Goldilocks.Compose.SignedOnlyInTicks
example := ``Consensus.Goldilocks.Compose.ACSeesAcceptedBlocks
example := ``Consensus.Goldilocks.Compose.ExecIsCutChain
example := ``Consensus.Goldilocks.Compose.ACStatesReachable
example := ``Consensus.Goldilocks.Compose.FGStatesReachable
example := ``Consensus.Goldilocks.Compose.RecordIsClientRun
example := ``Consensus.Goldilocks.Compose.SourcesHeld
example := ``Consensus.Goldilocks.Compose.NodeStatements
example := ``Consensus.Goldilocks.Compose.ComposeNodeStatements

/-! ## Goldilocks Persist (a milestone PR appends here only) -/

example := ``Consensus.Goldilocks.Witness.LateRelease.release_gap_one
example := ``Consensus.Goldilocks.Witness.LateRelease.denied_proposal_omits_held
example := ``Consensus.Goldilocks.Witness.LateRelease.stock_signing_batch

example := ``Consensus.Goldilocks.RunTrace
example := ``Consensus.Goldilocks.RunTrace.IsCall
example := ``Consensus.Goldilocks.RunTrace.RestartAt
example := ``Consensus.Goldilocks.RunTrace.BlockCallAt
example := ``Consensus.Goldilocks.RunTrace.AcceptAt
example := ``Consensus.Goldilocks.RunTrace.OwnBlockAt
example := ``Consensus.Goldilocks.RunTrace.SignAt
example := ``Consensus.Goldilocks.RunTrace.AttCallAt
example := ``Consensus.Goldilocks.RunTrace.ProcessAttAt
example := ``Consensus.Goldilocks.RunTrace.EmitAt
example := ``Consensus.Goldilocks.RunTrace.MsgCallAt
example := ``Consensus.Goldilocks.RunTrace.ProcessMsgAt
example := ``Consensus.Goldilocks.RunTrace.SendOrAdmitAt
example := ``Consensus.Goldilocks.RunTrace.SendOrAdmitAttAt
example := ``Consensus.Goldilocks.RunTrace.Occurs
example := ``Consensus.Goldilocks.RunTrace.HonestBlocks
example := ``Consensus.Goldilocks.RunTrace.lastWake
example := ``Consensus.Goldilocks.RunTrace.deadline
example := ``Consensus.Goldilocks.RunTrace.FirstCutFrom
example := ``Consensus.Goldilocks.RunTrace.ProposesAt
example := ``Consensus.Goldilocks.RunTrace.InHorizon
example := ``Consensus.Goldilocks.RunTrace.finalizedAt
example := ``Consensus.Goldilocks.RunTrace.confirmedAt
example := ``Consensus.Goldilocks.RunTrace.headAt
example := ``Consensus.Goldilocks.RunTrace.GroupAt
example := ``Consensus.Goldilocks.RunTrace.InGroup
example := ``Consensus.Goldilocks.RunTrace.TickAt
example := ``Consensus.Goldilocks.Node.Event.phase
example := ``Consensus.Goldilocks.Node.LocalRun
example := ``Consensus.Goldilocks.RunTrace.JoinedAt
example := ``Consensus.Goldilocks.RunTrace.honestAwakeJoined
example := ``Consensus.Goldilocks.RunTrace.FaultBound
example := ``Consensus.Goldilocks.RunTrace.MsgDeliveredBy
example := ``Consensus.Goldilocks.RunTrace.BlockDeliveredBy
example := ``Consensus.Goldilocks.RunTrace.BlockAcceptedBy
example := ``Consensus.Goldilocks.RunTrace.AttDeliveredBy
example := ``Consensus.Goldilocks.RunTrace.SyncOn
example := ``Consensus.Goldilocks.RunTrace.SyncRun
example := ``Consensus.Goldilocks.RunTrace.GSTRun
example := ``Consensus.Goldilocks.RunTrace.SleepyRun
example := ``Consensus.Goldilocks.RunTrace.HealthyRun
example := ``Consensus.Goldilocks.goldilocksNode
example := ``Consensus.Goldilocks.GoldilocksTrace
example := ``Consensus.Goldilocks.GoldilocksRun
example := ``Consensus.Goldilocks.RunTrace.acLabel
example := ``Consensus.Goldilocks.RunTrace.fgLabel
example := ``Consensus.Goldilocks.RunTrace.projAC
example := ``Consensus.Goldilocks.RunTrace.projFG
example := ``Consensus.Goldilocks.Compose.NoCollRun
example := ``Consensus.Goldilocks.Compose.RunOrder
example := ``Consensus.Goldilocks.Compose.EventOrder
example := ``Consensus.Goldilocks.Compose.ReadyImpliesJoined
example := ``Consensus.Goldilocks.Compose.ACProjection
example := ``Consensus.Goldilocks.Compose.FGProjection
example := ``Consensus.Goldilocks.Compose.GoldilocksACProjection
example := ``Consensus.Goldilocks.Compose.GroupStatesReachable
example := ``Consensus.Goldilocks.Compose.SyncProjection
example := ``Consensus.Goldilocks.Compose.JoinedProjection
example := ``Consensus.Goldilocks.Compose.honestVotes
example := ``Consensus.Goldilocks.Compose.excludedEntries
example := ``Consensus.Goldilocks.Compose.Clean
example := ``Consensus.Goldilocks.Compose.StoredFastLockAt

/-! ## Goldilocks Service (a milestone PR appends here only) -/

example := ``Consensus.Goldilocks.Compose.RecordAt

/-! ## Goldilocks Healing (a milestone PR appends here only) -/

example := ``Consensus.Goldilocks.Healing.FirstCutAfter
example := ``Consensus.Goldilocks.Healing.cutZ
example := ``Consensus.Goldilocks.Healing.HZ
example := ``Consensus.Goldilocks.Healing.IsReset
example := ``Consensus.Goldilocks.Healing.HighEntries
example := ``Consensus.Goldilocks.Healing.CatchRun
example := ``Consensus.Goldilocks.Healing.NoRestartAfter
example := ``Consensus.Goldilocks.Healing.ReadyProposal
example := ``Consensus.Goldilocks.Healing.PropPlus
example := ``Consensus.Goldilocks.Healing.HSShared
example := ``Consensus.Goldilocks.Healing.D_HS
example := ``Consensus.Goldilocks.Healing.C_HS
example := ``Consensus.Goldilocks.Healing.A_HS
example := ``Consensus.Goldilocks.Healing.SettledAt
example := ``Consensus.Goldilocks.Healing.HighOrigin
example := ``Consensus.Goldilocks.Healing.CutAndReset
example := ``Consensus.Goldilocks.AC.gbar
example := ``Consensus.Goldilocks.AC.Θ
example := ``Consensus.Goldilocks.AC.HealthyAC
example := ``Consensus.Goldilocks.AC.CatchAC
example := ``Consensus.Goldilocks.AC.HonestProposal
example := ``Consensus.Goldilocks.AC.Driven
example := ``Consensus.Goldilocks.AC.SlowLockAt
example := ``Consensus.Goldilocks.AC.Protected
example := ``Consensus.Goldilocks.AC.Inv
example := ``Consensus.Goldilocks.AC.Geo
example := ``Consensus.Goldilocks.Healing.Unanimous
example := ``Consensus.Goldilocks.Healing.HonestProposalRun
example := ``Consensus.Goldilocks.Healing.T_heal
example := ``Consensus.Goldilocks.Healing.EntryOf
example := ``Consensus.Goldilocks.Healing.Growing.CacheAcceptance
example := ``Consensus.Goldilocks.Healing.Growing.cache_acceptance
example := ``Consensus.Goldilocks.AC.HealthyBaseU

/-! ## Goldilocks Regimes (a milestone PR appends here only) -/

example := ``Consensus.Goldilocks.Regimes.ChainAtts
example := ``Consensus.Goldilocks.Regimes.ValidOutput
example := ``Consensus.Goldilocks.Regimes.Growing.OutputsNested
example := ``Consensus.Goldilocks.Regimes.Growing.FinalizedMonotone
example := ``Consensus.Goldilocks.Regimes.Growing.OutputsValid
example := ``Consensus.Goldilocks.Regimes.Growing.FinalAccountable
example := ``Consensus.Goldilocks.Regimes.Growing.NonFraming
example := ``Consensus.Goldilocks.Regimes.Growing.FinalizedSafe
example := ``Consensus.Goldilocks.Regimes.Growing.always_statements
example := ``Consensus.Goldilocks.Regimes.CutAfter
example := ``Consensus.Goldilocks.Regimes.ReadPoint
example := ``Consensus.Goldilocks.Regimes.Boundary
example := ``Consensus.Goldilocks.Regimes.catchUp
example := ``Consensus.Goldilocks.Regimes.ReadyAt
example := ``Consensus.Goldilocks.Regimes.readAfter
example := ``Consensus.Goldilocks.Regimes.ReadyProposalAt
example := ``Consensus.Goldilocks.Regimes.ProposerRecurrence
example := ``Consensus.Goldilocks.Regimes.Growing.CommitteeSleepy
example := ``Consensus.Goldilocks.Regimes.Growing.IncludeSleepy
example := ``Consensus.Goldilocks.Regimes.Growing.GrowSleepy
example := ``Consensus.Goldilocks.Regimes.Growing.OptimisticInclusion
example := ``Consensus.Goldilocks.Regimes.Growing.OptimisticInclusionForwardSecure
example := ``Consensus.Goldilocks.Regimes.Growing.HonestVotesByDeadline
example := ``Consensus.Goldilocks.Regimes.Growing.honest_votes_by_deadline
example := ``Consensus.Goldilocks.Regimes.Growing.optimistic_inclusion_forward_secure
example := ``Consensus.Model.Run.ForwardUnforgeable
example := ``Consensus.Model.Run.SignsByDeadline
example := ``Consensus.Goldilocks.ForwardSecure.voteRoleDeadline
example := ``Consensus.Goldilocks.ForwardSecure.GoldilocksSignsByDeadline
example := ``Consensus.Goldilocks.ForwardSecure.ForwardSecureVotesOfModel
example := ``Consensus.Goldilocks.ForwardSecure.forward_secure_votes_of_model
example := ``Consensus.Goldilocks.Test.ForwardSecureModel.forwardUnforgeable_none
example := ``Consensus.Goldilocks.Test.ForwardSecureModel.signsByDeadline_none
example := ``Consensus.Goldilocks.Test.ForwardSecureModel.forwardUnforgeable_of_const
example := ``Consensus.Goldilocks.Test.ForwardSecureModel.voteRoleDeadline_duty
example := ``Consensus.Goldilocks.Growing.ForwardSecureVotes
example := ``Consensus.Goldilocks.Growing.voteDeadline
example := ``Consensus.Goldilocks.Test.OptimisticInclusion.forwardSecureVotes_receipt
example := ``Consensus.Goldilocks.Test.OptimisticInclusion.forwardSecureVotes_of_const
example := ``Consensus.Goldilocks.Test.OptimisticInclusion.optimisticInclusionForwardSecure_premises
example := ``Consensus.Goldilocks.Test.OptimisticInclusion.optimisticInclusionForwardSecure_reached
example := ``Consensus.Goldilocks.Obligations.Growing.SleepyGrowFinite
example := ``Consensus.Goldilocks.RunTrace.SyncBefore
example := ``Consensus.Goldilocks.Test.ProposerHold.sleepyLive_hold_zero_false
example := ``Consensus.Goldilocks.Test.ProposerHold.claims_hold_zero_false
example := ``Consensus.Goldilocks.Test.ProposerHold.obligations_hold_zero_false

/-! ## Goldilocks AsChainShape, Simulation and Obligations (a milestone PR appends here only) -/

example := ``Consensus.Goldilocks.AsChainShape.Out
example := ``Consensus.Goldilocks.AsChainShape.schema
example := ``Consensus.Goldilocks.AsChainShape.WireAtt
example := ``Consensus.Goldilocks.AsChainShape.WireVote
example := ``Consensus.Goldilocks.AsChainShape.Info
example := ``Consensus.Goldilocks.AsChainShape.encodeAtt
example := ``Consensus.Goldilocks.AsChainShape.decodeAtt
example := ``Consensus.Goldilocks.AsChainShape.encodeVote
example := ``Consensus.Goldilocks.AsChainShape.decodeVote
example := ``Consensus.Goldilocks.AsChainShape.encodeInfo
example := ``Consensus.Goldilocks.AsChainShape.decodeInfo
example := ``Consensus.Goldilocks.AsChainShape.Body
example := ``Consensus.Goldilocks.AsChainShape.Wire
example := ``Consensus.Goldilocks.AsChainShape.voteObj
example := ``Consensus.Goldilocks.AsChainShape.attObj
example := ``Consensus.Goldilocks.AsChainShape.payloadObjs
example := ``Consensus.Goldilocks.AsChainShape.blockObj
example := ``Consensus.Goldilocks.AsChainShape.conflicts
example := ``Consensus.Goldilocks.AsChainShape.decodeBlock
example := ``Consensus.Goldilocks.AsChainShape.decodeVoteObj
example := ``Consensus.Goldilocks.AsChainShape.decodeAttObj
example := ``Consensus.Goldilocks.AsChainShape.canonEvent
example := ``Consensus.Goldilocks.AsChainShape.delivered
example := ``Consensus.Goldilocks.AsChainShape.parentRef
example := ``Consensus.Goldilocks.AsChainShape.parentRoot
example := ``Consensus.Goldilocks.Simulation.dgOf
example := ``Consensus.Goldilocks.AsChainShape.rootOf
example := ``Consensus.Goldilocks.AsChainShape.headerOf
example := ``Consensus.Goldilocks.AsChainShape.blockOf
example := ``Consensus.Goldilocks.AsChainShape.skeleton
example := ``Consensus.Goldilocks.AsChainShape.State
example := ``Consensus.Goldilocks.AsChainShape.emitted
example := ``Consensus.Goldilocks.AsChainShape.apply
example := ``Consensus.Goldilocks.AsChainShape.relayIf
example := ``Consensus.Goldilocks.AsChainShape.processOne
example := ``Consensus.Goldilocks.AsChainShape.process
example := ``Consensus.Goldilocks.AsChainShape.recordOwn
example := ``Consensus.Goldilocks.AsChainShape.nodeTick
example := ``Consensus.Goldilocks.AsChainShape.propose
example := ``Consensus.Goldilocks.AsChainShape.fgUpdate
example := ``Consensus.Goldilocks.AsChainShape.poll
example := ``Consensus.Goldilocks.AsChainShape.chainTo
example := ``Consensus.Goldilocks.AsChainShape.outOf
example := ``Consensus.Goldilocks.AsChainShape.restore
example := ``Consensus.Goldilocks.AsChainShape.goldilocksShape
example := ``Consensus.Goldilocks.AsChainShape.Setup
example := ``Consensus.Goldilocks.AsChainShape.Setup.params
example := ``Consensus.Goldilocks.AC.ACParams.pub
example := ``Consensus.Goldilocks.AsChainShape.Blk
example := ``Consensus.Goldilocks.AsChainShape.PubState
example := ``Consensus.Goldilocks.AsChainShape.goldilocks
example := ``Consensus.Goldilocks.ContractAssumptions
example := ``Consensus.Goldilocks.ContractCoefficients
example := ``Consensus.Goldilocks.MeetsObligations
example := ``Consensus.Goldilocks.goldilocksContract
example := ``Consensus.Goldilocks.meetsObligations
example := ``Consensus.Goldilocks.GoldilocksCorrect
example := ``Consensus.Goldilocks.goldilocksCorrect
example := ``Consensus.Goldilocks.contract_coefficients
example := ``Consensus.Goldilocks.Growing.meets_obligations
example := ``Consensus.Goldilocks.Growing.goldilocks_correct
example := ``Consensus.Goldilocks.Simulation.guardIdle
example := ``Consensus.Model.Run.GuardIdle
example := ``Consensus.Shape.GuardIdleAlways
example := ``Consensus.Goldilocks.Obligations.Test.Contract.meetsObligations_realizable_small
example := ``Consensus.Goldilocks.Obligations.schema_matches_ebbAndFlow
example := ``Consensus.Goldilocks.Obligations.Test.Contract.not_obligationsAs_bft
example := ``Consensus.Goldilocks.Obligations.Test.Contract.not_obligationsAs_available
example := ``Consensus.Goldilocks.finalWindow
example := ``Consensus.Goldilocks.Simulation.honestKeys
example := ``Consensus.Goldilocks.Simulation.digestOf
example := ``Consensus.Goldilocks.Simulation.stateAt
example := ``Consensus.Goldilocks.Simulation.lastClock
example := ``Consensus.Goldilocks.Simulation.ReleasedFrom
example := ``Consensus.Goldilocks.Simulation.RelayedFrom
example := ``Consensus.Goldilocks.Simulation.DeliverSeq
example := ``Consensus.Goldilocks.Simulation.simTrace
example := ``Consensus.Goldilocks.Simulation.cutMap
example := ``Consensus.Goldilocks.Simulation.ReadIsOut
example := ``Consensus.Goldilocks.Simulation.GenesisFresh
example := ``Consensus.Goldilocks.Simulation.ConflictsIff
example := ``Consensus.Goldilocks.Simulation.SimulatesAt
example := ``Consensus.Goldilocks.Simulation.simTraceAt_simulates
example := ``Consensus.Goldilocks.Simulation.noCollRun_simTraceAt
example := ``Consensus.Goldilocks.Simulation.held_att_in_view_at
example := ``Consensus.Goldilocks.Simulation.final_accountable_at
example := ``Consensus.Goldilocks.Simulation.Test.skeleton_proposerSel
example := ``Consensus.Goldilocks.Simulation.Test.selValid_proposer
example := ``Consensus.Goldilocks.Simulation.Test.selValid_exists
example := ``Consensus.Goldilocks.AsChainShape.VoteBinding
example := ``Consensus.Goldilocks.AsChainShape.VoteBinding.voteRole
example := ``Consensus.Goldilocks.AsChainShape.VoteBinding.committeeSize
example := ``Consensus.Goldilocks.AsChainShape.stock
example := ``Consensus.Goldilocks.AsChainShape.VoteKind
example := ``Consensus.Goldilocks.AsChainShape.committee
example := ``Consensus.Goldilocks.AsChainShape.VoteBinding.candidateRole
example := ``Consensus.Goldilocks.AsChainShape.VoteBinding.installVote
example := ``Consensus.Goldilocks.AC.CommitteeDict.BindsSel

/-! ## ePBS Goldilocks statements (docs/epbs-goldilocks-mapping.md) -/
example := ``Consensus.EpbsGoldilocks.EpbsGoldilocksCorrect
example := ``Consensus.EpbsGoldilocks.EpbsGoldilocksCorrectAll
example := ``Consensus.EpbsGoldilocks.epbsGoldilocksCorrectAll
example := ``Consensus.EpbsGoldilocks.HonestProposalIncludedConfirmed
example := ``Consensus.EpbsGoldilocks.OracleBoundedPtcImmunity
example := ``Consensus.EpbsGoldilocks.PaymentNonInterference
example := ``Consensus.EpbsGoldilocks.ConfirmedFullAncestorsAvailable
example := ``Consensus.EpbsGoldilocks.NextProposalFullAvailable
example := ``Consensus.EpbsGoldilocks.LaterProposalRejectsUnavailableFull
example := ``Consensus.EpbsGoldilocks.WaitingRevealCanonicalFull
example := ``Consensus.EpbsGoldilocks.WaitingNoReleaseNoCharge
example := ``Consensus.EpbsGoldilocks.HonestProposerPaid

/-! ## ePBS Goldilocks milestone statements (untrusted milestone layer) -/
example := ``Consensus.EpbsGoldilocks.ProposerVotersAgree
example := ``Consensus.EpbsGoldilocks.Batch.HealthyBeacon
example := ``Consensus.EpbsGoldilocks.Batch.SleepyBeacon
example := ``Consensus.EpbsGoldilocks.Batch.OptimisticBeacon
example := ``Consensus.EpbsGoldilocks.Batch.OptimisticFull
example := ``Consensus.EpbsGoldilocks.Batch.RegularFull
example := ``Consensus.EpbsGoldilocks.Correct.Laws
example := ``Consensus.EpbsGoldilocks.Correct.correct_of_valid
example := ``Consensus.EpbsGoldilocks.regimeService_of_valid
example := ``Consensus.EpbsGoldilocks.Correct.Serves
example := ``Consensus.EpbsGoldilocks.Correct.ContractAdmissible
example := ``Consensus.EpbsGoldilocks.Correct.Nested
example := ``Consensus.EpbsGoldilocks.Correct.FinalMonotone
example := ``Consensus.EpbsGoldilocks.Correct.NonFraming
example := ``Consensus.EpbsGoldilocks.Correct.FinalAccountable
example := ``Consensus.EpbsGoldilocks.Correct.Adequate
example := ``Consensus.EpbsGoldilocks.Correct.Realizable

/-! ## Continuation (untrusted side property) -/

example := ``Consensus.Continues
example := ``Consensus.System.ConvictedBelow
example := ``Consensus.System.Handover
example := ``Consensus.Goldilocks.GoldilocksContinues
example := ``Consensus.Goldilocks.goldilocks_continues

/-! ## Tests: Continuation -/

example := ``Consensus.Shape.Tests.Continuation.empty_valid_not_continues
example := ``Consensus.Shape.Tests.Continuation.excuse_true_not_continues
example := ``Consensus.Shape.Tests.Continuation.false_progress_not_continues
example := ``Consensus.Shape.Tests.Continuation.handover_of_full_selection
example := ``Consensus.Shape.Tests.Continuation.handoverPoint_readyAbove
example := ``Consensus.Shape.Tests.Continuation.handoverPoint_readyAt
example := ``Consensus.Shape.Tests.Continuation.handover_witness

/-! ## Tests: Blocks -/

example := ``Consensus.Shape.Tests.Blocks.recurrence_has_teeth
example := ``Consensus.Shape.Tests.Blocks.span_guard

/-! ## Tests: Controls -/

example := ``Consensus.Shape.Tests.Controls.ctrlK_progressTolerant
example := ``Consensus.Shape.Tests.Controls.ctrl_not_obligations
example := ``Consensus.Shape.Tests.Controls.ctrl_realizable
example := ``Consensus.Shape.Tests.Controls.outage_control
example := ``Consensus.Shape.Tests.Controls.positive_controls

/-! ## Tests: CorrectProtocol -/

example := ``Consensus.Shape.Tests.CorrectProtocol.briefPoint_faulty
example := ``Consensus.Shape.Tests.CorrectProtocol.briefPoint_readyAt
example := ``Consensus.Shape.Tests.CorrectProtocol.censoring_progress_rejected
example := ``Consensus.Shape.Tests.CorrectProtocol.empty_valid_not_adequate
example := ``Consensus.Shape.Tests.CorrectProtocol.empty_valid_not_correct
example := ``Consensus.Shape.Tests.CorrectProtocol.eta_sleepy_counts_brief
example := ``Consensus.Shape.Tests.CorrectProtocol.eta_sleepy_history_sensitive
example := ``Consensus.Shape.Tests.CorrectProtocol.eta_sleepy_startup
example := ``Consensus.Shape.Tests.CorrectProtocol.excuse_true_not_correct
example := ``Consensus.Shape.Tests.CorrectProtocol.false_progress_not_correct
example := ``Consensus.Shape.Tests.CorrectProtocol.healthy_rotating_sleeper
example := ``Consensus.Shape.Tests.CorrectProtocol.no_admissible_not_adequate
example := ``Consensus.Shape.Tests.CorrectProtocol.no_admissible_not_correct
example := ``Consensus.Shape.Tests.CorrectProtocol.prefixPoint_faulty
example := ``Consensus.Shape.Tests.CorrectProtocol.prefixPoint_readyAt
example := ``Consensus.Shape.Tests.CorrectProtocol.prefix_sync_then_async
example := ``Consensus.Shape.Tests.CorrectProtocol.rotPoint_awake_card
example := ``Consensus.Shape.Tests.CorrectProtocol.rotPoint_faulty
example := ``Consensus.Shape.Tests.CorrectProtocol.stable_alias_final_sleepy_live
example := ``Consensus.Shape.Tests.CorrectProtocol.startPoint_awakeIn
example := ``Consensus.Shape.Tests.CorrectProtocol.startPoint_faulty
example := ``Consensus.Shape.Tests.CorrectProtocol.startPoint_readyAt

/-! ## Tests: Leaks -/

example := ``Consensus.Shape.Tests.Leaks.conflictsTrue_rejected
example := ``Consensus.Shape.Tests.Leaks.env_ready
example := ``Consensus.Shape.Tests.Leaks.fabricated
example := ``Consensus.Shape.Tests.Leaks.familyC_mono
example := ``Consensus.Shape.Tests.Leaks.familyC_state
example := ``Consensus.Shape.Tests.Leaks.goodHash_injective
example := ``Consensus.Shape.Tests.Leaks.proposeButGenesis
example := ``Consensus.Shape.Tests.Leaks.recorder_live
example := ``Consensus.Shape.Tests.Leaks.recorder_live_testK
example := ``Consensus.Shape.Tests.Leaks.recorder_live_testK_healed
example := ``Consensus.Shape.Tests.Leaks.refuted_of_empty
example := ``Consensus.Shape.Tests.Leaks.releaseAll_mono
example := ``Consensus.Shape.Tests.Leaks.releaseAll_record
example := ``Consensus.Shape.Tests.Leaks.familyC_tick_state
example := ``Consensus.Shape.Tests.Leaks.silent
example := ``Consensus.Shape.Tests.Leaks.testK_progressTolerant
example := ``Consensus.Shape.Tests.Leaks.testSel_admits

/-! ## Tests: Model -/

example := ``Consensus.Shape.Tests.Model.conflictsTrue_releases_unsigned_only
example := ``Consensus.Shape.Tests.Model.conflictsTrue_guard_fires
example := ``Consensus.Shape.Tests.Model.forged_role_invalid
example := ``Consensus.Shape.Tests.Model.held_at_deadline
example := ``Consensus.Shape.Tests.Model.not_held_before_relay
example := ``Consensus.Shape.Tests.Model.unit_ticks

/-! ## Tests: Network -/

example := ``Consensus.Shape.Tests.Network.agreesUpTo_empty_messages
example := ``Consensus.Shape.Tests.Network.waker_within_bound
example := ``Consensus.Shape.Tests.Network.waker_within_bound_silent
example := ``Consensus.Shape.Tests.Network.waker_not_instant
example := ``Consensus.Shape.Tests.Network.waker_late
example := ``Consensus.Shape.Tests.Network.waker_receipt_at_wake
example := ``Consensus.Shape.Tests.Network.faithful_receipt
example := ``Consensus.Shape.Tests.Network.faithful_relayedRun
example := ``Consensus.Shape.Tests.Network.held0
example := ``Consensus.Shape.Tests.Network.held1
example := ``Consensus.Shape.Tests.Network.held_all
example := ``Consensus.Shape.Tests.Network.held_restart
example := ``Consensus.Shape.Tests.Network.negative_send_covered
example := ``Consensus.Shape.Tests.Network.RawArrival.poisoned_arrival
example := ``Consensus.Shape.Tests.Network.receipt_at_deadline
example := ``Consensus.Shape.Tests.Network.receipt_before_deadline
example := ``Consensus.Shape.Tests.Network.silent_not_psync
example := ``Consensus.Shape.Tests.Network.silent_run_valid
example := ``Consensus.Shape.Tests.Network.tickedRun_valid
example := ``Consensus.Shape.Tests.Network.truncate_relayedRun

/-! ## Tests: Problem -/

example := ``Consensus.Shape.Tests.Problem.finalized_stable_not_nested
example := ``Consensus.Shape.Tests.Problem.inCuts_zero
example := ``Consensus.Shape.Tests.Problem.incompatible_laws
example := ``Consensus.Shape.Tests.Problem.incompatible_not_agree
example := ``Consensus.Shape.Tests.Problem.init_rollback_not_monotone
example := ``Consensus.Shape.Tests.Problem.local_accountability_teeth
example := ``Consensus.Shape.Tests.Problem.omitted_laws
example := ``Consensus.Shape.Tests.Problem.omitted_not_txLive
example := ``Consensus.Shape.Tests.Problem.oneSource_submitted
example := ``Consensus.Shape.Tests.Problem.other_node_no_submission
example := ``Consensus.Shape.Tests.Problem.rollback_laws
example := ``Consensus.Shape.Tests.Problem.rollback_not_monotone
example := ``Consensus.Shape.Tests.Problem.shortHistory_not_awake_delta
example := ``Consensus.Shape.Tests.Problem.shortHistory_ready
example := ``Consensus.Shape.Tests.Problem.sleeping_source_not_submitted
example := ``Consensus.Shape.Tests.Problem.stable_confirmed_nested

/-! ## Tests: Realizable -/

example := ``Consensus.Shape.Tests.Realizable.allProposers_no_witness
example := ``Consensus.Shape.Tests.Realizable.coverage_keeps_selection
example := ``Consensus.Shape.Tests.Realizable.healed_witness_late
example := ``Consensus.Shape.Tests.Realizable.healed_witness_late_control
example := ``Consensus.Shape.Tests.Realizable.outage_witness_late
example := ``Consensus.Shape.Tests.Realizable.outage_witness_late_control
example := ``Consensus.Shape.Tests.Realizable.rotating_notReadyOn_false
example := ``Consensus.Shape.Tests.Realizable.rotating_notReadyOn_trivial
example := ``Consensus.Shape.Tests.Realizable.rotating_proposalLive_vacuous
example := ``Consensus.Shape.Tests.Realizable.tendermint_largeIdx_prog

/-! ## Tests: Regimes -/

example := ``Consensus.Shape.Tests.Regimes.faulty_third_not_healthy
example := ``Consensus.Shape.Tests.Regimes.healthy_needs_full_participation
example := ``Consensus.Shape.Tests.Regimes.healthy_wake_at_gst
example := ``Consensus.Shape.Tests.Regimes.logA_held
example := ``Consensus.Shape.Tests.Regimes.outage_async_log
example := ``Consensus.Shape.Tests.Regimes.outage_lookback_teeth
example := ``Consensus.Shape.Tests.Regimes.outage_times_teeth
example := ``Consensus.Shape.Tests.Regimes.psync_lost_message
example := ``Consensus.Shape.Tests.Regimes.ptL_no_wake
example := ``Consensus.Shape.Tests.Regimes.ptS_faulty
example := ``Consensus.Shape.Tests.Regimes.ptS_readyAbove
example := ``Consensus.Shape.Tests.Regimes.ptS_readyAt
example := ``Consensus.Shape.Tests.Regimes.silentLog_delivers
example := ``Consensus.Shape.Tests.Regimes.sleepy_with_sleeper

/-! ## Tests: Shapes -/

example := ``Consensus.Shape.Tests.Shapes.poll_disabled_forged
example := ``Consensus.Shape.Tests.Shapes.poll_duty_every_tick
example := ``Consensus.Shape.Tests.Shapes.poll_proposal_local_height

/-! ## Tests: Vacuity -/

example := ``Consensus.Shape.Tests.Vacuity.admissibility_rejections
example := ``Consensus.Shape.Tests.Vacuity.allProposers_unfit
example := ``Consensus.Shape.Tests.Vacuity.credential_forgery_excluded
example := ``Consensus.Shape.Tests.Vacuity.forgedProposal_invalid
example := ``Consensus.Shape.Tests.Vacuity.noProgressFit_contract
example := ``Consensus.Shape.Tests.Vacuity.noService_not_obligations
example := ``Consensus.Shape.Tests.Vacuity.notReadyAtMost_fits
example := ``Consensus.Shape.Tests.Vacuity.recur_noSlack_not_tolerant
example := ``Consensus.Shape.Tests.Vacuity.recur_single_one_not_tolerant
example := ``Consensus.Shape.Tests.Vacuity.recur_single_one_bad_slots
example := ``Consensus.Shape.Tests.Vacuity.notReadyAtMost_one_not_realizable
example := ``Consensus.Shape.Tests.Vacuity.notReadyAtMost_below_not_realizable
example := ``Consensus.Shape.Tests.Vacuity.notReadyAtMost_one_not_tolerant
example := ``Consensus.Shape.Tests.Vacuity.reject_alpha
example := ``Consensus.Shape.Tests.Vacuity.accept_alpha_quarter
example := ``Consensus.Shape.Tests.Vacuity.reject_budget
example := ``Consensus.Shape.Tests.Vacuity.reject_catchUp
example := ``Consensus.Shape.Tests.Vacuity.admissible_nonoptimal
example := ``Consensus.Shape.Tests.Vacuity.accept_betaK_below_population
example := ``Consensus.Shape.Tests.Vacuity.reject_betaK
example := ``Consensus.Shape.Tests.Vacuity.reject_beta
example := ``Consensus.Shape.Tests.Vacuity.reject_theta
example := ``Consensus.Shape.Tests.Vacuity.standard_admissible
