module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierClockDecode

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape Goldilocks.Simulation

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Separate recursive carrier construction from the semantic checks on held
blocks. Arbitrary intermediate engine states need not have valid AC payloads;
actual event cuts supply those checks independently. -/
def DecodesFromHeld (hash : Blocks.Header Info → Nat)
    (st : AsChainShape.State sp R binding) : Prop :=
  (∀ C ∈ st.fg.tree, C.parent ≠ none →
    decodeBlock sp (binding := binding) (digestsOf (binding := binding) hash (blockObj sp C))
      (blockObj sp C) = some C) → WrappersDecoded (digestsOf hash) st.envelope

theorem decodesFromHeld_iff (hash : Blocks.Header Info → Nat)
    (st : AsChainShape.State sp R binding) :
    DecodesFromHeld hash st ↔
      ((∀ C ∈ st.fg.tree, C.parent ≠ none →
        decodeBlock sp (binding := binding) (digestsOf (binding := binding) hash (blockObj sp C))
          (blockObj sp C) = some C) → WrappersDecoded (digestsOf hash) st.envelope) := by rfl

/-- A released own object may add native blocks. Canonical decoding of the
resulting tree supplies both old and newly enqueued recursive witnesses. -/
theorem decodesFromHeld_recordOwn (hash : Blocks.Header Info → Nat)
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) hs
    (h : DecodesFromHeld hash st)
    (hheld : WrappersHeld st.fg.tree st.envelope) (hcover : WrappersCover st)
    (hr : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st.fg)
    (ht : 0 ≤ st.envelope.now) :
    DecodesFromHeld hash (AsChainShape.recordOwn st o hs) := by
  rw [decodesFromHeld_iff] at h ⊢
  intro hd
  have mono : st.fg.tree ⊆ (AsChainShape.recordOwn st o hs).fg.tree := by
    unfold AsChainShape.recordOwn
    split
    · exact Set.Subset.refl _
    · unfold NodeAsChainShape.recordBlock
      split
      · dsimp only [AsChainShape.adapter]
        unfold Node.onBlock
        dsimp only
        split
        · exact Set.Subset.refl _
        · split
          · exact Set.Subset.refl _
          · rename_i next ha
            exact onBlock_tree_mono ha
      · exact Set.Subset.refl _
    · exact Set.Subset.refl _
  exact wrappersDecoded_recordOwn hash st o hs _
    (h (fun C hc hp => hd C (mono hc) hp)) hheld hcover hr (Set.Subset.refl _) hd ht

theorem decodesFromHeld_visit (hash : Blocks.Header Info → Nat)
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (h : DecodesFromHeld hash st)
    (hheld : WrappersHeld st.fg.tree st.envelope) (hcover : WrappersCover st)
    (hr : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st.fg)
    (ht : 0 ≤ st.envelope.now) :
    DecodesFromHeld hash (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o) := by
  rw [decodesFromHeld_iff] at h ⊢
  intro hd
  exact wrappersDecoded_visit hash io hs st o _
    (h (fun C hc hp => hd C (visit_tree_mono st io hs o hc) hp))
    hheld hcover hr (Set.Subset.refl _) hd ht

theorem DecodesFromHeld.mono (hash : Blocks.Header Info → Nat)
    {st next : AsChainShape.State sp R binding} (h : DecodesFromHeld hash st)
    (hm : st.fg.tree ⊆ next.fg.tree)
    (hs : next.envelope.self = st.envelope.self)
    (hw : next.envelope.wrappers = st.envelope.wrappers)
    (hq : pendingWrappers next.envelope ⊆ pendingWrappers st.envelope)
    (ht : st.envelope.now ≤ next.envelope.now) : DecodesFromHeld hash next := by
  rw [decodesFromHeld_iff] at h ⊢
  intro hd
  exact (h (fun C hc hp => hd C (hm hc) hp)).drain hs hw hq ht

private theorem fgUpdate_blocks (sign release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).fg.blocks =
      st.fg.blocks := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · rfl
  · split
    · rfl
    · dsimp only [AsChainShape.adapter]
      split
      · exact (Goldilocks.Store.onAttestation_fields _ _).1
      · rfl

private theorem pollBatch_blocks (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) t :
    (AsChainShape.pollBatch release st t).1.fg.blocks = st.fg.blocks := by
  have fold : ∀ (as : List (FG.Att sp.n)) (node : NodeState (goldilocksNode sp) R),
      (as.foldl (fun n a => (Node.onAttestation n a).1) node).fg.blocks = node.fg.blocks := by
    intro as
    induction as with
    | nil => intro node; rfl
    | cons a as ih =>
      intro node
      exact (ih (Node.onAttestation node a).1).trans
        (Goldilocks.Store.onAttestation_fields node.fg.toStore a).1
  unfold AsChainShape.pollBatch
  dsimp only
  split <;> split
  · exact (fgUpdate_blocks _ _ _).trans (fold _ _)
  · exact fold _ _
  · exact fgUpdate_blocks _ _ _
  · rfl

theorem decodesFromHeld_pollBatch (hash : Blocks.Header Info → Nat)
    (release : Fin sp.n → Time → Bool) (st : AsChainShape.State sp R binding) t
    (h : DecodesFromHeld hash st) :
    DecodesFromHeld hash (AsChainShape.pollBatch release st t).1 := by
  rw [decodesFromHeld_iff] at h ⊢
  intro hd
  apply wrappersDecoded_pollBatch hash release st t
  apply h
  intro C hc hp
  apply hd C _ hp
  change (AsChainShape.pollBatch release st t).1.fg.blocks C.root = some C
  rw [pollBatch_blocks]
  exact hc

theorem decodesFromHeld_propose (hash : Blocks.Header Info → Nat)
    (sign release : Fin sp.n → Time → Bool) (st : AsChainShape.State sp R binding) s
    (h : DecodesFromHeld hash st) :
    DecodesFromHeld hash
      (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
        (AsChainShape.adapter sign release) st s).1 := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> exact h.mono hash (Set.Subset.refl _) rfl rfl
    (by simp only [pendingWrappers_eq]; exact Set.Subset.refl _) le_rfl

theorem decodesFromHeld_nodeTick (hash : Blocks.Header Info → Nat)
    (sign release : Fin sp.n → Time → Bool) (st : AsChainShape.State sp R binding)
    (h : DecodesFromHeld hash st) :
    DecodesFromHeld hash
      (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st) := by
  classical
  unfold NodeAsChainShape.nodeTick
  split <;> exact h.mono hash (Set.Subset.refl _) rfl rfl
    (by simp only [pendingWrappers_eq]; exact Set.Subset.refl _) le_rfl

theorem decodesFromHeld_restore (hash : Blocks.Header Info → Nat)
    (sign release : Fin sp.n → Time → Bool) (st : AsChainShape.State sp R binding)
    (k : Fin sp.n) (t : Time) (h : DecodesFromHeld hash st)
    (hk : k = st.envelope.self) (ht : st.envelope.now ≤ t) :
    DecodesFromHeld hash
      (NodeAsChainShape.restore (AsChainShape.adapter sign release) k st t) := by
  subst k
  exact h.mono hash (Set.Subset.refl _) rfl rfl
    (by simp only [pendingWrappers_eq]; exact Set.Subset.refl _) ht

theorem decodesFromHeld_ticked (hash : Blocks.Header Info → Nat)
    (st : AsChainShape.State sp R binding) (h : DecodesFromHeld hash st) :
    DecodesFromHeld hash { st with envelope := { st.envelope with ticked := true } } :=
  h.mono hash (Set.Subset.refl _) rfl rfl
    (by simp only [pendingWrappers_eq]; exact Set.Subset.refl _) le_rfl

end Consensus.Goldilocks.Dynasty.Simulation
