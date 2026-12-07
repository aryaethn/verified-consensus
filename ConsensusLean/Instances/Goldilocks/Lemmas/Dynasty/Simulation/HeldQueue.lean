module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Outbox

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

private theorem relay_held (st : Goldilocks.AsChainShape.State sp binding)
    (c : Prop) [Decidable c] (o : Wire sp.n binding) :
    (relayIf st c o).held = st.held := by
  unfold relayIf
  split <;> rfl

/-- Receipt bookkeeping does not consume delayed local signatures. -/
theorem apply_held (st : AsChainShape.State sp R binding) origin r :
    (AsChainShape.apply st origin r).envelope.held = st.envelope.held := by rfl

theorem processOne_held (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o :
    (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.held =
      st.envelope.held := by
  classical
  unfold NodeAsChainShape.processOne
  split <;> (try rfl)
  all_goals exact (relay_held _ _ _).trans rfl

mutual
theorem visit_held (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) :
    (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.held =
      st.envelope.held := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_held io hs st _
    · exact (visitList_held io hs _ cs).trans (processOne_held io hs st _)

theorem visitList_held (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding)) :
    (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope.held =
      st.envelope.held := by
  cases os with
  | nil => rfl
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact (visitList_held io hs _ os).trans (visit_held io hs st o)
end

/-- Recursive receipt preserves the entire delayed signature queue. -/
theorem process_held (st : AsChainShape.State sp R binding) o hs :
    (AsChainShape.process st o hs).envelope.held = st.envelope.held :=
  visit_held _ hs st o

theorem recordOwn_held (st : AsChainShape.State sp R binding) o hs :
    (AsChainShape.recordOwn st o hs).envelope.held = st.envelope.held := by
  unfold AsChainShape.recordOwn
  split
  · rfl
  · unfold NodeAsChainShape.recordBlock
    split <;> rfl
  · rfl

theorem recordOwn_ticked (st : AsChainShape.State sp R binding) o hs :
    (AsChainShape.recordOwn st o hs).envelope.ticked = st.envelope.ticked := by
  unfold AsChainShape.recordOwn
  split
  · rfl
  · unfold NodeAsChainShape.recordBlock
    split <;> rfl
  · rfl

theorem nodeTick_held (st : AsChainShape.State sp R binding) sign release :
    (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).envelope.held =
      st.envelope.held := by
  classical
  unfold NodeAsChainShape.nodeTick
  split <;> rfl

theorem propose_held (st : AsChainShape.State sp R binding) sign release s :
    (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st s).1.envelope.held = st.envelope.held := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> rfl

theorem propose_ticked (st : AsChainShape.State sp R binding) sign release s :
    (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st s).1.envelope.ticked =
      st.envelope.ticked := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> rfl

/-- Restart preserves delayed signatures even though it resets the AC state. -/
theorem restore_held (st : AsChainShape.State sp R binding) sign release k t :
    (NodeAsChainShape.restore (AsChainShape.adapter sign release) k st t).envelope.held =
      st.envelope.held := by rfl

/-- A source update can append a signature but cannot discard older ones. -/
theorem fgUpdate_held (st : AsChainShape.State sp R binding) sign release
    {a : FG.Att sp.n} (ha : a ∈ st.envelope.held) :
    a ∈ (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).envelope.held := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · exact ha
  · split
    · exact ha
    · dsimp only [AsChainShape.adapter]
      split
      · exact ha
      · exact List.mem_append_left _ ha

/-- The native poll preserves each delayed signature or emits it in its
flush batch. No freshness or source-update premise is required. -/
theorem pollBatch_held_or_emitted (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) t {a : FG.Att sp.n}
    (ha : a ∈ st.envelope.held) :
    a ∈ (AsChainShape.pollBatch release st t).1.envelope.held ∨
      (.att (encodeAtt a), []) ∈ (AsChainShape.pollBatch release st t).2 := by
  classical
  by_cases hf : (release st.envelope.self st.envelope.now && st.envelope.ticked) = true
  · right
    unfold AsChainShape.pollBatch
    dsimp only
    apply List.mem_append_right
    rw [ite_eq_left hf]
    exact List.mem_map_of_mem ha
  · left
    have he : (AsChainShape.pollBatch release st t).1.envelope.held =
        (pollPrepared release st).envelope.held := by
      rw [pollPrepared_eq, pollAdmitted_eq]
      rfl
    rw [he]
    rw [pollPrepared_eq]
    dsimp only
    split
    · apply fgUpdate_held
      rw [pollAdmitted_eq, ite_eq_right hf]
      exact ha
    · rw [pollAdmitted_eq, ite_eq_right hf]
      exact ha

end Consensus.Goldilocks.Dynasty.Simulation

end
