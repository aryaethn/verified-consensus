module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Acceptance
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

theorem visit_tree_mono (st : AsChainShape.State sp R binding)
    (io : VoteAuth sp.n binding) hs o :
    st.fg.tree ⊆ (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg.tree := by
  have h := timedFold_tree_mono st.envelope.self st.node
    ((visitCuts io hs st o).map (st.envelope.now, ·))
  simp only [List.foldl_map] at h
  rw [foldl_visitCuts] at h
  exact h

theorem visit_forward_genesis (st : AsChainShape.State sp R binding)
    (io : VoteAuth sp.n binding) hs x t (B : Blk sp) :
    NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st
        (forwardObj sp x t none B) =
      NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st (blockObj sp B) := by
  classical
  simp only [forwardObj, Option.toList_none, List.nil_append, NodeAsChainShape.visit]
  simp only [NodeAsChainShape.Refuses, Goldilocks.NodeAsChainShape.BlockShaped,
    false_and, ↓reduceIte]
  simp only [NodeAsChainShape.processOne, Goldilocks.NodeAsChainShape.canonEvent,
    wireCodec, Goldilocks.NodeAsChainShape.decodeBlock, presented,
    decodeVoteObj, decodeAttObj, NodeAsChainShape.visitList]

theorem visit_forward_parent (st : AsChainShape.State sp R binding)
    (io : VoteAuth sp.n binding) hs x t (parent : Wire sp.n binding) (B : Blk sp) :
    NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st
        (forwardObj sp x t (some parent) B) =
      NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs
        (NodeAsChainShape.visit (wireCodec sp binding io)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st parent)
        (blockObj sp B) := by
  classical
  simp only [forwardObj, Option.toList_some, List.cons_append, List.nil_append,
    NodeAsChainShape.visit]
  simp only [NodeAsChainShape.Refuses, Goldilocks.NodeAsChainShape.BlockShaped,
    false_and, ↓reduceIte]
  simp only [NodeAsChainShape.processOne, Goldilocks.NodeAsChainShape.canonEvent,
    wireCodec, Goldilocks.NodeAsChainShape.decodeBlock, presented,
    decodeVoteObj, decodeAttObj, NodeAsChainShape.visitList]

theorem visitCuts_forward_genesis (st : AsChainShape.State sp R binding)
    (io : VoteAuth sp.n binding) hs x t (B : Blk sp) :
    visitCuts io hs st (forwardObj sp x t none B) =
      visitCuts io hs st (blockObj sp B) := by
  classical
  have hz : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs
      (forwardObj sp x t none B) = none := by
    simp only [forwardObj, Goldilocks.NodeAsChainShape.canonEvent, wireCodec,
      Goldilocks.NodeAsChainShape.decodeBlock, presented, decodeVoteObj, decodeAttObj]
  have hc := processOneCuts_none io hs st _ hz
  simp only [forwardObj, Option.toList_none, List.nil_append] at hc
  rw [forwardObj, visitCuts_mk]
  simp only [Option.toList_none, List.nil_append, NodeAsChainShape.Refuses,
    Goldilocks.NodeAsChainShape.BlockShaped, false_and, ↓reduceIte]
  simp only [hc, NodeAsChainShape.processOne,
    Goldilocks.NodeAsChainShape.canonEvent, wireCodec,
    Goldilocks.NodeAsChainShape.decodeBlock, presented, decodeVoteObj, decodeAttObj]
  rw [visitListCuts_cons, visitListCuts_nil]
  simp only [List.nil_append, List.append_nil]

theorem visitCuts_forward_parent (st : AsChainShape.State sp R binding)
    (io : VoteAuth sp.n binding) hs x t (parent : Wire sp.n binding) (B : Blk sp) :
    visitCuts io hs st (forwardObj sp x t (some parent) B) =
      visitCuts io hs st parent ++
        visitCuts io hs (NodeAsChainShape.visit (wireCodec sp binding io)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st parent)
          (blockObj sp B) := by
  classical
  have hz : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs
      (forwardObj sp x t (some parent) B) = none := by
    simp only [forwardObj, Goldilocks.NodeAsChainShape.canonEvent, wireCodec,
      Goldilocks.NodeAsChainShape.decodeBlock, presented, decodeVoteObj, decodeAttObj]
  have hc := processOneCuts_none io hs st _ hz
  simp only [forwardObj, Option.toList_some, List.cons_append, List.nil_append] at hc
  rw [forwardObj, visitCuts_mk]
  simp only [Option.toList_some, List.cons_append, List.nil_append,
    NodeAsChainShape.Refuses, Goldilocks.NodeAsChainShape.BlockShaped,
    false_and, ↓reduceIte]
  simp only [hc, NodeAsChainShape.processOne,
    Goldilocks.NodeAsChainShape.canonEvent, wireCodec,
    Goldilocks.NodeAsChainShape.decodeBlock, presented, decodeVoteObj, decodeAttObj]
  rw [visitListCuts_cons, visitListCuts_cons, visitListCuts_nil]
  simp only [List.nil_append, List.append_nil]
  rfl

/-- A timely authenticated child whose native handler succeeds is held after
the actual receipt visitor, not merely after a reconstructed stock call. -/
theorem visit_block_mem (st : AsChainShape.State sp R binding)
    (io : VoteAuth sp.n binding) hs (B : Blk sp)
    (hd : Goldilocks.NodeAsChainShape.canonEvent
      (wireCodec sp binding io) hs (blockObj sp B) = some (.block B))
    (ht : B.slot ≤ sp.toParams.slotOf st.envelope.now)
    {post : Store sp.toParams (AC.Payload sp.n) R}
    (ha : st.fg.onBlock AsChainShape.encodeAC B = some post) :
    B ∈ (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st
      (blockObj sp B)).fg.tree := by
  classical
  have hm : B ∈ post.tree := by
    rw [Store.onBlock_tree ha]
    exact Set.mem_insert _ _
  have hh : (visitCuts io hs st (blockObj sp B))[0]? = some (.fg (.block B true)) := by
    have hp : (processOneCuts io hs st (blockObj sp B))[0]? =
        some (.fg (.block B true)) := by
      rw [processOneCuts_block _ _ _ _ _ hd]
      unfold Node.onBlock
      rw [ite_eq_right (not_lt.mpr ht)]
      rw [show st.node.fg.onBlock AsChainShape.encodeAC B = some post from ha]
      rfl
    rw [blockObj_eq] at hp
    rw [blockObj_eq, visitCuts_mk]
    dsimp only
    split
    · exact hp
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hp).1]
      exact hp
  obtain ⟨rest, hrest⟩ : ∃ rest, visitCuts io hs st (blockObj sp B) =
      .fg (.block B true) :: rest := by
    cases he : visitCuts io hs st (blockObj sp B) with
    | nil => simp only [he, List.getElem?_nil, reduceCtorEq] at hh
    | cons c cs =>
      simp only [he, List.getElem?_cons_zero, Option.some.injEq] at hh
      exact ⟨cs, congrArg (· :: cs) hh⟩
  have h := timedFold_tree_mono st.envelope.self
    (Node.cutPost AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (.fg (.block B true))) (rest.map (st.envelope.now, ·))
  have hmem : B ∈ (Node.cutPost AsChainShape.encodeAC st.envelope.self
      st.envelope.now st.node (.fg (.block B true))).fg.tree := by
    rw [Node.cutPost_block_true]
    change B ∈ ((st.fg.onBlock AsChainShape.encodeAC B).getD st.fg).tree
    rw [ha]
    exact hm
  have hfull := h hmem
  have hf := foldl_visitCuts io hs st (blockObj sp B)
  rw [hrest, List.foldl_cons] at hf
  change B ∈ (NodeAsChainShape.visit (wireCodec sp binding io)
    (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st (blockObj sp B)).node.fg.tree
  rw [← hf]
  simp only [List.foldl_map] at hfull
  exact hfull

/-- Native cuts move finality only forward in their actual resulting tree. -/
theorem cutPost_finalized_anc (self : Fin sp.n) (t : Time)
    (st : NodeState (goldilocksNode sp) R) (c : Cut (goldilocksNode sp))
    {acp₀ : AC.Payload sp.n} (hs : Store.Reachable AsChainShape.encodeAC acp₀ st.fg) :
    Goldilocks.Anc (Node.cutPost AsChainShape.encodeAC self t st c).fg.tree
      st.fg.F (Node.cutPost AsChainShape.encodeAC self t st c).fg.F := by
  by_cases hc : ∃ B, c = .fg (.block B true)
  · obtain ⟨B, rfl⟩ := hc
    rw [Node.cutPost_block_true]
    cases ha : st.fg.onBlock AsChainShape.encodeAC B with
    | none => exact .refl
    | some post =>
      have h := (Store.accept_frame_step hs ha).F_anc_F'
      change Goldilocks.Anc post.tree st.fg.F post.F
      apply h.mono
      intro X hx
      rw [Store.onBlock_tree ha]
      rcases hx with rfl | hx
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ hx.1
  · have hf := cutPost_frame_eq AsChainShape.encodeAC self t st c
      (fun B he => hc ⟨B, he⟩)
    have he := congrArg (fun f => f.F) hf
    change (Node.cutPost AsChainShape.encodeAC self t st c).fg.F = st.fg.F at he
    rw [he]
    exact .refl

theorem timedFold_finalized_anc (self : Fin sp.n)
    (st : NodeState (goldilocksNode sp) R) (cs : List (Time × Cut (goldilocksNode sp)))
    {acp₀ : AC.Payload sp.n} (hs : Store.Reachable AsChainShape.encodeAC acp₀ st.fg) :
    Goldilocks.Anc
      (cs.foldl (fun s tc => Node.cutPost AsChainShape.encodeAC self tc.1 s tc.2) st).fg.tree
      st.fg.F
      (cs.foldl (fun s tc => Node.cutPost AsChainShape.encodeAC self tc.1 s tc.2) st).fg.F := by
  induction cs generalizing st with
  | nil => exact .refl
  | cons tc cs ih =>
    rw [List.foldl_cons]
    have hr := cutPost_reachable AsChainShape.encodeAC acp₀ self tc.1 st tc.2 hs
    have hi := ih (Node.cutPost AsChainShape.encodeAC self tc.1 st tc.2) hr
    exact ((cutPost_finalized_anc self tc.1 st tc.2 hs).mono
      (timedFold_tree_mono self _ cs)).trans hi

theorem visit_finalized_anc (st : AsChainShape.State sp R binding)
    (io : VoteAuth sp.n binding) hs o {acp₀ : AC.Payload sp.n}
    (hr : Store.Reachable AsChainShape.encodeAC acp₀ st.fg) :
    Goldilocks.Anc
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg.tree
      st.fg.F
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg.F := by
  have h := timedFold_finalized_anc st.envelope.self st.node
    ((visitCuts io hs st o).map (st.envelope.now, ·)) hr
  simp only [List.foldl_map] at h
  rw [foldl_visitCuts] at h
  exact h

/-- A block newly held after a native cut is that cut's admitted block. -/
theorem cutPost_mem_origin (self : Fin sp.n) (t : Time)
    (st : NodeState (goldilocksNode sp) R) (c : Cut (goldilocksNode sp))
    (B : Blk sp)
    (hb : B ∈ (Node.cutPost AsChainShape.encodeAC self t st c).fg.tree) :
    B ∈ st.fg.tree ∨ c = .fg (.block B true) := by
  cases c with
  | ac l => rw [Node.cutPost_ac] at hb; exact Or.inl hb
  | fg l =>
    rw [Node.cutPost_fg_store] at hb
    cases l with
    | block A accepted =>
      cases accepted with
      | false => exact Or.inl hb
      | true =>
        cases he : st.fg.onBlock AsChainShape.encodeAC A with
        | none => simpa only [he, Option.getD_none] using Or.inl hb
        | some post =>
          change B ∈ ((st.fg.onBlock AsChainShape.encodeAC A).getD st.fg).tree at hb
          rw [he, Option.getD_some, Store.onBlock_tree he] at hb
          rcases hb with rfl | hb
          · exact Or.inr rfl
          · exact Or.inl hb
    | attestation a =>
      change (st.fg.toStore.onAttestation a).blocks B.root = some B at hb
      rw [(Goldilocks.Store.onAttestation_fields _ _).1] at hb
      exact Or.inl hb
    | attest b signed => exact Or.inl hb

theorem timedFold_mem_origin (self : Fin sp.n)
    (st : NodeState (goldilocksNode sp) R) (cs : List (Time × Cut (goldilocksNode sp)))
    (B : Blk sp)
    (hb : B ∈ (cs.foldl
      (fun s tc => Node.cutPost AsChainShape.encodeAC self tc.1 s tc.2) st).fg.tree) :
    B ∈ st.fg.tree ∨ ∃ t, (t, .fg (.block B true)) ∈ cs := by
  induction cs generalizing st with
  | nil => exact Or.inl hb
  | cons tc cs ih =>
    rw [List.foldl_cons] at hb
    rcases ih _ hb with h | ⟨t, ht⟩
    · rcases cutPost_mem_origin self tc.1 st tc.2 B h with h | he
      · exact Or.inl h
      · exact Or.inr ⟨tc.1, List.mem_cons.mpr (Or.inl (Prod.ext rfl he.symm))⟩
    · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht⟩

/-- Holding after receipt either predates receipt or records an actual native
accepted cut in this traversal. -/
theorem visit_mem_origin (st : AsChainShape.State sp R binding)
    (io : VoteAuth sp.n binding) hs o (B : Blk sp)
    (hb : B ∈ (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg.tree) :
    B ∈ st.fg.tree ∨ .fg (.block B true) ∈ visitCuts io hs st o := by
  have hf := foldl_visitCuts io hs st o
  have hmem : B ∈ ((visitCuts io hs st o).map (st.envelope.now, ·) |>.foldl
      (fun s tc => Node.cutPost AsChainShape.encodeAC st.envelope.self tc.1 s tc.2)
      st.node).fg.tree := by
    simp only [List.foldl_map]
    rw [hf]
    exact hb
  rcases timedFold_mem_origin st.envelope.self st.node _ B hmem with h | ⟨t, ht⟩
  · exact Or.inl h
  · obtain ⟨c, hc, he⟩ := List.mem_map.mp ht
    exact Or.inr ((Prod.mk.inj he).2 ▸ hc)

end Consensus.Goldilocks.Dynasty.Simulation

end
