module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierBlockDecode
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.PublicationDecode

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape Goldilocks.Simulation

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Canonical decoding in an enclosing held universe supplies root-sensitive
source membership, without assuming injectivity of serialization. -/
theorem CarrierBlocks.forward_mem {U : Set (Blk sp)} {o : Wire sp.n binding}
    (hash : Blocks.Header Info → Nat) (h : CarrierBlocks U o)
    (hdecode : ∀ C ∈ U, C.parent ≠ none →
      decodeBlock sp (binding := binding) (digestsOf (binding := binding) hash (blockObj sp C))
        (blockObj sp C) = some C)
    {x : Fin sp.n} {t : Time} {p : Option (Wire sp.n binding)} {B : Blk sp}
    (hd : decodeForward sp (digestsOf hash o) o = some (x, t, p, B)) : B ∈ U := by
  have hc : Model.Obj.Contains o (blockObj sp B) := by
    rw [forwardObj_of_decodeForward _ _ _ _ _ _ hd]
    exact Model.Obj.Contains.step (List.mem_append_right _ (List.mem_singleton_self _))
      (Model.Obj.Contains.refl _)
  obtain ⟨C, hC, hp, he⟩ := (carrierBlocks_iff U o).mp h _ hc _ rfl
  have hcontains : Model.Obj.Contains o (blockObj sp C) := he ▸ hc
  have hdec : decodeBlock sp (binding := binding) (digestsOf hash o)
      (blockObj sp C) = some C := by
    apply decodeBlock_transport (hdecode C hC hp)
    exact (find?_map_pair hash _ _ (List.mem_filterMap.mpr ⟨_, hcontains, rfl⟩)).trans
      (find?_map_pair hash _ _
        (List.mem_filterMap.mpr ⟨_, Model.Obj.Contains.refl _, rfl⟩)).symm
  have hb := (decodeForward_child hd).1
  rw [he, hdec] at hb
  cases hb
  exact hC

/-- Admission only needs canonical decoding for blocks actually held after
the call. Refused wire inputs impose no decoder premise. -/
theorem wrappersDecoded_onBlock_of_universe (hash : Blocks.Header Info → Nat)
    (st : AsChainShape.State sp R binding) (B : Blk sp) (U : Set (Blk sp))
    (h : WrappersDecoded (digestsOf hash) st.envelope)
    (hheld : WrappersHeld st.fg.tree st.envelope) (hcover : WrappersCover st)
    (hr : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st.fg)
    (hsub : (AsChainShape.apply st none
      (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node
        st.envelope.now B)).fg.tree ⊆ U)
    (hdecode : ∀ C ∈ U, C.parent ≠ none →
      decodeBlock sp (binding := binding) (digestsOf (binding := binding) hash (blockObj sp C))
        (blockObj sp C) = some C)
    (ht : 0 ≤ st.envelope.now) :
    WrappersDecoded (digestsOf hash) (AsChainShape.apply st none
      (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node
        st.envelope.now B)).envelope := by
  have mono : st.fg.tree ⊆ U := by
    intro C hc
    apply hsub
    unfold Node.onBlock
    split
    · exact hc
    · split
      · exact hc
      · rename_i next ha
        exact onBlock_tree_mono ha hc
  apply wrappersDecoded_onBlock hash st B h hcover hr _ _ ht
  · intro hslot next ha
    obtain ⟨root, _, hp, _, _, _, _, _⟩ := Store.onBlock_eq_some ha
    apply hdecode B
    · apply hsub
      unfold Node.onBlock
      rw [ite_eq_right (Nat.not_lt.mpr hslot)]
      dsimp only [AsChainShape.State.node]
      rw [ha]
      change B ∈ next.tree
      rw [Store.onBlock_tree ha]
      exact Set.mem_insert B st.fg.tree
    · rw [hp]
      exact Option.some_ne_none _
  · intro root parent pt pp A ho hd
    exact (hheld.stored root parent ho).forward_mem hash
      (fun C hc hp => hdecode C (mono hc) hp) hd

/-- Receipt dispatch preserves recursive decoding using canonical blocks in
its resulting held universe, even when the input object is refused. -/
theorem wrappersDecoded_processOne (hash : Blocks.Header Info → Nat)
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (U : Set (Blk sp))
    (h : WrappersDecoded (digestsOf hash) st.envelope)
    (hheld : WrappersHeld st.fg.tree st.envelope) (hcover : WrappersCover st)
    (hr : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st.fg)
    (hsub : (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg.tree ⊆ U)
    (hdecode : ∀ C ∈ U, C.parent ≠ none →
      decodeBlock sp (binding := binding) (digestsOf (binding := binding) hash (blockObj sp C))
        (blockObj sp C) = some C)
    (ht : 0 ≤ st.envelope.now) :
    WrappersDecoded (digestsOf hash)
      (NodeAsChainShape.processOne (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  have relay (e : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      WrappersDecoded (digestsOf hash) (relayIf e c o) ↔
        WrappersDecoded (digestsOf hash) e := by
    unfold relayIf
    split
    · exact ⟨fun h => h.mono rfl rfl rfl le_rfl,
        fun h => h.mono rfl rfl rfl le_rfl⟩
    · exact Iff.rfl
  unfold NodeAsChainShape.processOne at hsub ⊢
  split
  · rename_i B he
    rw [he] at hsub
    dsimp only [AsChainShape.adapter] at hsub ⊢
    rw (config := { transparency := .default }) [relay]
    exact wrappersDecoded_onBlock_of_universe hash st B U h hheld hcover hr hsub hdecode ht
  · exact h.mono rfl rfl rfl le_rfl
  · dsimp only [AsChainShape.adapter]
    rw [relay]
    exact h.mono rfl rfl rfl le_rfl
  · exact h

theorem processOne_tree_mono (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) :
    st.fg.tree ⊆ (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg.tree := by
  have hm := timedFold_tree_mono st.envelope.self st.node
    ((processOneCuts io hs st o).map (st.envelope.now, ·))
  simp only [List.foldl_map] at hm
  rw [foldl_processOneCuts] at hm
  exact hm

theorem visitList_tree_mono (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding)) :
    st.fg.tree ⊆ (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).fg.tree := by
  induction os generalizing st with
  | nil => exact Set.Subset.refl _
  | cons o os ih =>
    rw [NodeAsChainShape.visitList]
    exact (visit_tree_mono st io hs o).trans (ih _)

mutual
private theorem visit_decodeCover (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (h : WrappersCover st) :
    WrappersCover (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o) := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact wrappersCover_processOne io st _ hs h
    · exact visitList_decodeCover io hs _ cs (wrappersCover_processOne io st _ hs h)

private theorem visitList_decodeCover (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding))
    (h : WrappersCover st) :
    WrappersCover (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os) := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact visitList_decodeCover io hs _ os (visit_decodeCover io hs st o h)
end

mutual
/-- Parent-first traversal may add blocks but never changes the carrier
decoder witnesses except by native accepted enqueueing. -/
theorem wrappersDecoded_visit (hash : Blocks.Header Info → Nat)
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (U : Set (Blk sp))
    (h : WrappersDecoded (digestsOf hash) st.envelope)
    (hheld : WrappersHeld st.fg.tree st.envelope) (hcover : WrappersCover st)
    (hr : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st.fg)
    (hsub : (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg.tree ⊆ U)
    (hdecode : ∀ C ∈ U, C.parent ≠ none →
      decodeBlock sp (binding := binding) (digestsOf (binding := binding) hash (blockObj sp C))
        (blockObj sp C) = some C)
    (ht : 0 ≤ st.envelope.now) :
    WrappersDecoded (digestsOf hash)
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit] at hsub ⊢
    split at hsub
    · rename_i hc
      rw [ite_eq_left hc]
      exact wrappersDecoded_processOne hash io hs st _ U h hheld hcover hr hsub hdecode ht
    · rename_i hc
      rw [ite_eq_right hc]
      have hmid := (visitList_tree_mono io hs _ cs).trans hsub
      apply wrappersDecoded_visitList hash io hs _ cs U
        (wrappersDecoded_processOne hash io hs st _ U h hheld hcover hr hmid hdecode ht)
        (wrappersHeld_processOne io hs st _ hheld)
        (wrappersCover_processOne io st _ hs hcover)
        (processOne_reachable st _ io hs _ hr) hsub hdecode
      have he := congrArg Prod.snd (processOne_identity io hs st (.mk a m cs))
      dsimp only [Prod.snd] at he
      rw [he]
      exact ht

theorem wrappersDecoded_visitList (hash : Blocks.Header Info → Nat)
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) (U : Set (Blk sp))
    (h : WrappersDecoded (digestsOf hash) st.envelope)
    (hheld : WrappersHeld st.fg.tree st.envelope) (hcover : WrappersCover st)
    (hr : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st.fg)
    (hsub : (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).fg.tree ⊆ U)
    (hdecode : ∀ C ∈ U, C.parent ≠ none →
      decodeBlock sp (binding := binding) (digestsOf (binding := binding) hash (blockObj sp C))
        (blockObj sp C) = some C)
    (ht : 0 ≤ st.envelope.now) :
    WrappersDecoded (digestsOf hash)
      (NodeAsChainShape.visitList (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList] at hsub ⊢
    have hmid := (visitList_tree_mono io hs _ os).trans hsub
    apply wrappersDecoded_visitList hash io hs _ os U
      (wrappersDecoded_visit hash io hs st o U h hheld hcover hr hmid hdecode ht)
      (wrappersHeld_visit io hs st o hheld)
      (visit_decodeCover io hs st o hcover)
      (visit_reachable io _ st hs o hr) hsub hdecode
    have he := congrArg Prod.snd (visit_identity io hs st o)
    dsimp only [Prod.snd] at he
    rw [he]
    exact ht
end

end Consensus.Goldilocks.Dynasty.Simulation
