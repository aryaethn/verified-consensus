module
public import ConsensusLean.Instances.Goldilocks.DynastyAsChainShape
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.VoteQueueStamp

public section

/-! # Native adapter for vote-forward queue stamps -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

private theorem apply_voteStamped (t : Time) (st : AsChainShape.State sp R binding) origin r
    (h : Goldilocks.Simulation.VoteQueueStamped t st.envelope) :
    Goldilocks.Simulation.VoteQueueStamped t (AsChainShape.apply st origin r).envelope :=
  Goldilocks.Simulation.voteStamped_apply t st.envelope origin
    (⟨r.1.fg.toStore, r.1.ac, r.1.record⟩, r.2) h

private theorem processOne_voteStamped (t : Time) (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o
    (h : Goldilocks.Simulation.VoteQueueStamped t st.envelope) :
    Goldilocks.Simulation.VoteQueueStamped t (NodeAsChainShape.processOne
      (wireCodec sp binding io) (AsChainShape.adapter (fun _ _ => true)
        (fun _ _ => true)) hs st o).envelope := by
  classical
  have relay (e : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      Goldilocks.Simulation.VoteQueueStamped t (relayIf e c o) ↔
        Goldilocks.Simulation.VoteQueueStamped t e := by
    unfold relayIf
    split <;> simp only [Goldilocks.Simulation.voteQueueStamped_iff]
  unfold NodeAsChainShape.processOne
  split
  · dsimp only [AsChainShape.adapter]
    rw (config := { transparency := .default }) [relay]
    exact apply_voteStamped t _ _ _ h
  · exact apply_voteStamped t _ _ _ h
  · dsimp only [AsChainShape.adapter]
    rw [relay]
    exact apply_voteStamped t _ _ _ h
  · exact h

mutual
private theorem visit_voteStamped (t : Time) (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (h : Goldilocks.Simulation.VoteQueueStamped t st.envelope) :
    Goldilocks.Simulation.VoteQueueStamped t (NodeAsChainShape.visit
      (wireCodec sp binding io) (AsChainShape.adapter (fun _ _ => true)
        (fun _ _ => true)) hs st o).envelope := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_voteStamped t io hs st _ h
    · exact visitList_voteStamped t io hs _ cs (processOne_voteStamped t io hs st _ h)

private theorem visitList_voteStamped (t : Time) (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding))
    (h : Goldilocks.Simulation.VoteQueueStamped t st.envelope) :
    Goldilocks.Simulation.VoteQueueStamped t (NodeAsChainShape.visitList
      (wireCodec sp binding io) (AsChainShape.adapter (fun _ _ => true)
        (fun _ _ => true)) hs st os).envelope := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact visitList_voteStamped t io hs _ os (visit_voteStamped t io hs st o h)
end

/-- Native recursive dispatch preserves the shared envelope's stamp invariant;
its registry-dependent block handler is not replaced by a stock transition. -/
theorem process_voteStamped (t : Time) (st : AsChainShape.State sp R binding) o hs
    (h : Goldilocks.Simulation.VoteQueueStamped t st.envelope) :
    Goldilocks.Simulation.VoteQueueStamped t (AsChainShape.process st o hs).envelope :=
  visit_voteStamped t st.envelope.voteIO hs st o h

end Consensus.Goldilocks.Dynasty.Simulation
