module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HeldStoreGeometry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedEventLaws
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.GrowingPremises
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers

public section

/-! # Primitive execution facts for sleepy kernels

The honest-block universe and trace are retained unchanged. These facts contain
neither the sleepy invariant nor an arming or protection conclusion.
-/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

/-- Base suppliers shared by stock and selected sleepy proofs. Cache witnesses
retain the reader's honesty and the later budget observation separately. -/
structure Facts {sp : ACParams}
    (law : OnBlockLaw sp.toParams (Payload sp.n))
    (labels : RunTrace.EventLabels (goldilocksNode sp)) (b : Time)
    (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (Payload sp.n))
    (H : Time → Set (Fin sp.n)) (tr : GoldilocksTrace sp)
    (ini : Fin sp.n → (goldilocksNode sp).State) : Prop where
  run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini
  pairing : EventPairing labels
  calendar : TickCalendar labels
  eventLaws : SelectedEventLaws tr H labels
  acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini
  coherent : Coherent (tr.HonestBlocksAt H)
  store : Generic.HeldStoreGeometry b tr H
  sources : ∀ d, 0 ≤ d → AttestSources (H d) (tr.upTo d)
  cacheHonest : ∀ y i t d, 0 ≤ t → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    t ≤ d → d ≤ b →
    ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set (goldilocksNode sp).Blk),
      X.root = sp.genesisRoot ∨
        ∃ v ∈ H d, ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload,
          a.val = v ∧ a.T = X.root

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
