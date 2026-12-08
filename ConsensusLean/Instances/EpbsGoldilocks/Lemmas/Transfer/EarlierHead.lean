module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC

/-! # Earlier HEAD transport for score replay -/

public section

namespace Consensus.EpbsGoldilocks

/-- Earlier-cut HEAD transport needed for score replay. A declaration names votes but
does not supply the cast's authentication or resolve a target in either frame. -/
structure EarlierHeadTransport {n : Nat} (p q : Tally n) (A : State n)
    (s : Nat) (freeze : Goldilocks.AC.ETime) : Prop where
  backed : ∀ v ∈ p.heads.held, A.heads.counts v
  resolvedAtCast : ∀ v ∈ p.heads.support, A.headStamp q.frame v < ⊤
  resolvedAtProposal : ∀ v ∈ (A.headView q.frame s freeze).support,
    v ∈ p.heads.held → v ∈ p.heads.support

end Consensus.EpbsGoldilocks

end
