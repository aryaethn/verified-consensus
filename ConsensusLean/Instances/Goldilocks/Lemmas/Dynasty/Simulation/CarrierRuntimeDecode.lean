module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierAdmissionDecode
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierAccounting

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape Goldilocks.Simulation

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Own recording uses native admission just as receipt traversal does. Its
decoder obligations concern the resulting held universe, not arbitrary input. -/
theorem wrappersDecoded_recordOwn (hash : Blocks.Header Info → Nat)
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) hs (U : Set (Blk sp))
    (h : WrappersDecoded (digestsOf hash) st.envelope)
    (hheld : WrappersHeld st.fg.tree st.envelope) (hcover : WrappersCover st)
    (hr : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st.fg)
    (hsub : (AsChainShape.recordOwn st o hs).fg.tree ⊆ U)
    (hdecode : ∀ C ∈ U, C.parent ≠ none →
      decodeBlock sp (binding := binding) (digestsOf (binding := binding) hash (blockObj sp C))
        (blockObj sp C) = some C)
    (ht : 0 ≤ st.envelope.now) :
    WrappersDecoded (digestsOf hash) (AsChainShape.recordOwn st o hs).envelope := by
  classical
  unfold AsChainShape.recordOwn at hsub ⊢
  split
  · exact h.mono rfl rfl rfl le_rfl
  · dsimp only at hsub
    unfold NodeAsChainShape.recordBlock at hsub ⊢
    split
    · rename_i atts p d hdec hroot
      rw [hdec, hroot] at hsub
      exact wrappersDecoded_onBlock_of_universe hash st _ U h hheld hcover hr hsub hdecode ht
    · exact h
  · exact h

theorem wrappersDecoded_propose (hash : Blocks.Header Info → Nat)
    (sign release : Fin sp.n → Time → Bool) (st : AsChainShape.State sp R binding) s
    (h : WrappersDecoded (digestsOf hash) st.envelope) :
    WrappersDecoded (digestsOf hash)
      (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
        (AsChainShape.adapter sign release) st s).1.envelope := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> exact h.mono rfl rfl rfl le_rfl

theorem wrappersDecoded_nodeTick (hash : Blocks.Header Info → Nat)
    (sign release : Fin sp.n → Time → Bool) (st : AsChainShape.State sp R binding)
    (h : WrappersDecoded (digestsOf hash) st.envelope) :
    WrappersDecoded (digestsOf hash)
      (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).envelope := by
  classical
  unfold NodeAsChainShape.nodeTick
  split <;> exact h.mono rfl rfl rfl le_rfl

/-- Polling drains only pending traffic; the durable recursive witnesses and
their timestamp bounds survive unchanged. -/
theorem wrappersDecoded_pollBatch (hash : Blocks.Header Info → Nat)
    (release : Fin sp.n → Time → Bool) (st : AsChainShape.State sp R binding) t
    (h : WrappersDecoded (digestsOf hash) st.envelope) :
    WrappersDecoded (digestsOf hash) (AsChainShape.pollBatch release st t).1.envelope := by
  have hi := pollBatch_identity st release t
  have hs := congrArg Prod.fst hi
  have ht := congrArg Prod.snd hi
  dsimp only [Prod.fst, Prod.snd] at hs ht
  apply h.drain hs (pollBatch_wrappers st release t).1 _ (le_of_eq ht.symm)
  intro o ho
  rw [pendingWrappers_eq, (pollBatch_wrappers st release t).2] at ho
  exact False.elim (List.not_mem_nil ho)

end Consensus.Goldilocks.Dynasty.Simulation
