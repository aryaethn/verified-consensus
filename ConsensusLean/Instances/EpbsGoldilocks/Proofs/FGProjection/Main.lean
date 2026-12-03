module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Engine
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Apply
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Coherent
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Unforgeable
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.OwnPayload
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.AttestOrder
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.ProposalReady
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Provenance
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.OwnFirst

public section

/-! # The ePBS growing FG projection (in progress)

Entry module of the FG projection of an ePBS L1 run: `Calls` records the FG calls of the family
steps and shows that they form FG chains. -/
