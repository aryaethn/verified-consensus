module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Reachability
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
  (st : AsChainShape.State sp R binding)

/-- Publication wrappers synchronize the stock projection with the dynasty store. -/
theorem setNode_fg (node : NodeState (goldilocksNode sp) R) :
    (st.setNode node).fg = node.fg := by rfl

theorem apply_fg (origin : Option (Wire sp.n binding))
    (r : NodeState (goldilocksNode sp) R × List (Cut (goldilocksNode sp))) :
    (AsChainShape.apply st origin r).fg = r.1.fg := by rfl

/-- Receipt bookkeeping does not itself execute a store transition. -/
theorem receipts_fg (B : Blk sp) :
    ((AsChainShape.adapter (R := R) (binding := binding)
      (fun _ _ => true) (fun _ _ => true)).noteBlock st B).fg = st.fg := by rfl

variable (acp₀ : AC.Payload sp.n)

/-- Every canonical receipt handler preserves actual dynasty-store reachability. -/
theorem processOne_reachable (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding)
    (h : Store.Reachable AsChainShape.encodeAC acp₀ st.fg) :
    Store.Reachable AsChainShape.encodeAC acp₀
      (NodeAsChainShape.processOne (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · dsimp only [AsChainShape.adapter, AsChainShape.apply]
    exact onBlock_reachable _ _ _ st.node _ _ h
  · exact h
  · dsimp only [AsChainShape.adapter, AsChainShape.apply]
    exact onAttestation_reachable _ _ st.node _ h
  · exact h

mutual
theorem visit_reachable (io : VoteAuth sp.n binding) (acp₀ : AC.Payload sp.n)
    (st : AsChainShape.State sp R binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding)
    (h : Store.Reachable AsChainShape.encodeAC acp₀ st.fg) :
    Store.Reachable AsChainShape.encodeAC acp₀
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_reachable st acp₀ io hs _ h
    · exact visitList_reachable io acp₀ _ hs cs
        (processOne_reachable st acp₀ io hs _ h)

theorem visitList_reachable (io : VoteAuth sp.n binding) (acp₀ : AC.Payload sp.n)
    (st : AsChainShape.State sp R binding) (hs : List (Blocks.Header Info × Nat))
    (os : List (Wire sp.n binding))
    (h : Store.Reachable AsChainShape.encodeAC acp₀ st.fg) :
    Store.Reachable AsChainShape.encodeAC acp₀
      (NodeAsChainShape.visitList (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).fg := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact visitList_reachable io acp₀ _ hs os (visit_reachable io acp₀ st hs o h)
end

/-- Full receipt traversal, including refused blocks, preserves store reachability. -/
theorem process_reachable (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding)
    (h : Store.Reachable AsChainShape.encodeAC acp₀ st.fg) :
    Store.Reachable AsChainShape.encodeAC acp₀ (AsChainShape.process st o hs).fg :=
  visit_reachable _ acp₀ st hs o h

theorem recordBlock_reachable (k : Fin sp.n) (b : Blocks.Header Info)
    (hs : List (Blocks.Header Info × Nat))
    (h : Store.Reachable AsChainShape.encodeAC acp₀ st.fg) :
    Store.Reachable AsChainShape.encodeAC acp₀
      (NodeAsChainShape.recordBlock (wireCodec sp binding st.envelope.voteIO)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) st k b hs).fg := by
  unfold NodeAsChainShape.recordBlock
  split
  · exact onBlock_reachable _ _ _ st.node _ _ h
  · exact h

theorem recordOwn_reachable (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat))
    (h : Store.Reachable AsChainShape.encodeAC acp₀ st.fg) :
    Store.Reachable AsChainShape.encodeAC acp₀ (AsChainShape.recordOwn st o hs).fg := by
  unfold AsChainShape.recordOwn
  split
  · exact h
  · exact recordBlock_reachable st acp₀ _ _ hs h
  · exact h

theorem nodeTick_fg (sign release : Fin sp.n → Time → Bool) :
    (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).fg = st.fg := by
  classical
  unfold NodeAsChainShape.nodeTick
  split <;> rfl

theorem propose_fg (sign release : Fin sp.n → Time → Bool) (s : Blocks.Slot) :
    (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st s).1.fg = st.fg := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> rfl

theorem restore_fg (sign release : Fin sp.n → Time → Bool) (k : Fin sp.n) (t : Time) :
    (NodeAsChainShape.restore (AsChainShape.adapter sign release) k st t).fg = st.fg := by
  rfl

theorem fgUpdate_reachable (sign release : Fin sp.n → Time → Bool)
    (h : Store.Reachable AsChainShape.encodeAC acp₀ st.fg) :
    Store.Reachable AsChainShape.encodeAC acp₀
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).fg := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · exact h
  · split
    · exact h
    · dsimp only [AsChainShape.adapter]
      split
      · exact h.tail (Or.inr ⟨_, rfl⟩)
      · exact h

theorem pollBatch_reachable (release : Fin sp.n → Time → Bool) (t : Time)
    (h : Store.Reachable AsChainShape.encodeAC acp₀ st.fg) :
    Store.Reachable AsChainShape.encodeAC acp₀ (AsChainShape.pollBatch release st t).1.fg := by
  have fold : ∀ (as : List (FG.Att sp.n)) (node : NodeState (goldilocksNode sp) R),
      Store.Reachable AsChainShape.encodeAC acp₀ node.fg →
      Store.Reachable AsChainShape.encodeAC acp₀
        (as.foldl (fun n a => (Node.onAttestation n a).1) node).fg := by
    intro as
    induction as with
    | nil => exact fun _ h => h
    | cons a as ih =>
      intro node h
      exact ih _ (onAttestation_reachable _ _ node a h)
  have hf : Store.Reachable AsChainShape.encodeAC acp₀
      (st.envelope.held.foldl (fun n a => (Node.onAttestation n a).1) st.node).fg :=
    fold _ _ h
  unfold AsChainShape.pollBatch
  dsimp only
  split
  · split
    · exact fgUpdate_reachable _ _ _ _ hf
    · exact hf
  · split
    · exact fgUpdate_reachable _ _ _ _ h
    · exact h

end Consensus.Goldilocks.Dynasty.Simulation

end
