module
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

private theorem relay_identity (st : Goldilocks.AsChainShape.State sp binding)
    (c : Prop) [Decidable c] (o : Wire sp.n binding) :
    ((relayIf st c o).self, (relayIf st c o).now) = (st.self, st.now) := by
  unfold relayIf
  split <;> rfl

/-- Neither handler application nor receipt bookkeeping changes the key or clock. -/
theorem apply_identity (st : AsChainShape.State sp R binding) origin r :
    ((AsChainShape.apply st origin r).envelope.self,
      (AsChainShape.apply st origin r).envelope.now) =
      (st.envelope.self, st.envelope.now) := by rfl

theorem setNode_identity (st : AsChainShape.State sp R binding) node :
    ((st.setNode node).envelope.self, (st.setNode node).envelope.now) =
      (st.envelope.self, st.envelope.now) := by rfl

theorem processOne_identity (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o :
    let next := NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o
    (next.envelope.self, next.envelope.now) = (st.envelope.self, st.envelope.now) := by
  classical
  unfold NodeAsChainShape.processOne
  split <;> (try rfl)
  all_goals dsimp only [AsChainShape.adapter]
  all_goals exact (relay_identity _ _ _).trans (by rfl)

mutual
theorem visit_identity (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) :
    let next := NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o
    (next.envelope.self, next.envelope.now) = (st.envelope.self, st.envelope.now) := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_identity io hs st _
    · exact (visitList_identity io hs _ cs).trans (processOne_identity io hs st _)

theorem visitList_identity (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding)) :
    let next := NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os
    (next.envelope.self, next.envelope.now) = (st.envelope.self, st.envelope.now) := by
  cases os with
  | nil => rfl
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact (visitList_identity io hs _ os).trans (visit_identity io hs st o)
end

theorem process_identity (st : AsChainShape.State sp R binding) o hs :
    ((AsChainShape.process st o hs).envelope.self,
      (AsChainShape.process st o hs).envelope.now) =
      (st.envelope.self, st.envelope.now) :=
  visit_identity _ hs st o

theorem recordOwn_identity (st : AsChainShape.State sp R binding) o hs :
    ((AsChainShape.recordOwn st o hs).envelope.self,
      (AsChainShape.recordOwn st o hs).envelope.now) =
      (st.envelope.self, st.envelope.now) := by
  classical
  unfold AsChainShape.recordOwn
  split
  · rfl
  · unfold NodeAsChainShape.recordBlock
    split <;> rfl
  · rfl

theorem nodeTick_identity (st : AsChainShape.State sp R binding)
    (sign release : Fin sp.n → Time → Bool) :
    let next := NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st
    (next.envelope.self, next.envelope.now) = (st.envelope.self, st.envelope.now) := by
  classical
  unfold NodeAsChainShape.nodeTick
  split <;> rfl

theorem propose_identity (st : AsChainShape.State sp R binding)
    (sign release : Fin sp.n → Time → Bool) s :
    let next := (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st s).1
    (next.envelope.self, next.envelope.now) = (st.envelope.self, st.envelope.now) := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> rfl

theorem fgUpdate_identity (st : AsChainShape.State sp R binding)
    (sign release : Fin sp.n → Time → Bool) :
    let next := NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st
    (next.envelope.self, next.envelope.now) = (st.envelope.self, st.envelope.now) := by
  classical
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · rfl
  · split
    · rfl
    · dsimp only [AsChainShape.adapter]
      split <;> rfl

theorem pollBatch_identity (st : AsChainShape.State sp R binding)
    (release : Fin sp.n → Time → Bool) t :
    ((AsChainShape.pollBatch release st t).1.envelope.self,
      (AsChainShape.pollBatch release st t).1.envelope.now) =
      (st.envelope.self, st.envelope.now) := by
  classical
  unfold AsChainShape.pollBatch
  dsimp only
  split <;> split
  · exact fgUpdate_identity _ _ _
  · rfl
  · exact fgUpdate_identity _ _ _
  · rfl

/-- Restart installs the engine's supplied identity and clock, not the old envelope's. -/
theorem restore_identity (st : AsChainShape.State sp R binding)
    (sign release : Fin sp.n → Time → Bool) k t :
    let next := NodeAsChainShape.restore (AsChainShape.adapter sign release) k st t
    (next.envelope.self, next.envelope.now) = (k, t) := by rfl

end Consensus.Goldilocks.Dynasty.Simulation

end
