module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Growing.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.FGProjection

public section

/-! # The growing FG projection at beacon viability -/

namespace Consensus.Goldilocks.Compose.Growing

/-- The FG projection obeys each law at the caller's own honesty horizon. -/
theorem fg_projection (P : Params) (A : NodeAC P)
    (dg : Digest (List (FG.Att P.n)) A.Payload) (H : Time → Set (Fin P.n))
    (sg : A.Msg → Fin P.n) (tr : RunTrace A) (proposer : Nat → Fin P.n)
    {ini : Fin P.n → A.State}
    (hq : ∀ y, ({ A with initial := ini y } : NodeAC P).Requirements)
    (hg : (P.genesisBlock A.genesisPayload).RootOk dg)
    (h : Consensus.Goldilocks.Growing.LocalRun proposer dg H sg tr ini)
    (hnc : NoCollRun dg tr) :
    Consensus.Goldilocks.Growing.FGLocalRun A.genesisPayload H (tr.HonestBlocksAt H)
      tr.projFG :=
  fg_projection_from_viability P A dg H sg tr proposer (V := .beacon) hq hg h hnc

end Consensus.Goldilocks.Compose.Growing

end
