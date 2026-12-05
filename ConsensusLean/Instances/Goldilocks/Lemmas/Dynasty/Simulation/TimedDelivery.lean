module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCuts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Operations
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Envelope
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLaw

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Cuts of one canonical receipt, from its actual dynasty pre-state. -/
noncomputable def processOneCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) : List (Cut (goldilocksNode sp)) :=
  match Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | some (.block b) =>
      (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node st.envelope.now b).2
  | some (.message m) =>
      (Node.onMessage st.envelope.self st.node st.envelope.now m).2
  | some (.attestation a) => (Node.onAttestation st.node a).2
  | _ => []

theorem processOneCuts_block (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (b : NodeBlock sp.toParams (AC.Payload sp.n))
    (he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o =
      some (.block b)) :
    processOneCuts io hs st o =
      (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node st.envelope.now b).2 := by
  simp only [processOneCuts, he]

theorem processOneCuts_message (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (m : AC.Vote sp.n)
    (he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o =
      some (.message m)) :
    processOneCuts io hs st o =
      (Node.onMessage st.envelope.self st.node st.envelope.now m).2 := by
  simp only [processOneCuts, he]

theorem processOneCuts_attestation (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (a : FG.Att sp.n)
    (he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o =
      some (.attestation a)) :
    processOneCuts io hs st o = (Node.onAttestation st.node a).2 := by
  simp only [processOneCuts, he]

theorem processOneCuts_none (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding)
    (he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o = none) :
    processOneCuts io hs st o = [] := by
  simp only [processOneCuts, he]

theorem processOneCuts_tick (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (x : Fin sp.n) (due : Bool)
    (he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o =
      some (.tick x due)) :
    processOneCuts io hs st o = [] := by
  simp only [processOneCuts, he]

theorem processOneCuts_restart (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding)
    (he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o =
      some .restart) :
    processOneCuts io hs st o = [] := by
  simp only [processOneCuts, he]

/-- Receipt bookkeeping and relay publication do not insert hidden node steps. -/
theorem foldl_processOneCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) :
    (processOneCuts io hs st o).foldl
      (Node.cutPost AsChainShape.encodeAC st.envelope.self st.envelope.now) st.node =
      (NodeAsChainShape.processOne (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).node := by
  classical
  unfold processOneCuts NodeAsChainShape.processOne
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => rfl
  | some e =>
    cases e with
    | tick x due => rfl
    | restart => rfl
    | block b =>
      simp only [AsChainShape.adapter, AsChainShape.apply, AsChainShape.State.node,
        Goldilocks.AsChainShape.apply, Goldilocks.AsChainShape.relayIf]
      split <;> exact Node.foldl_cutPost_onBlock AsChainShape.encodeAC
        st.envelope.self st.node st.envelope.now b
    | message m =>
      exact Node.foldl_cutPost_onMessage AsChainShape.encodeAC st.envelope.self st.node
        st.envelope.now m
    | attestation a =>
      exact Node.foldl_cutPost_onAttestation AsChainShape.encodeAC st.envelope.self st.node
        st.envelope.now a

open Classical in
mutual
/-- Native receipt traversal cuts, stopping at exactly the refused parent. -/
noncomputable def visitCuts (io : VoteAuth sp.n binding) (hs : List (Blocks.Header Info × Nat)) :
    AsChainShape.State sp R binding → Wire sp.n binding → List (Cut (goldilocksNode sp))
  | st, .mk a m cs =>
      let o : Wire sp.n binding := .mk a m cs
      let D := AsChainShape.adapter (R := R) (binding := binding)
        (fun _ _ => true) (fun _ _ => true)
      if NodeAsChainShape.Refuses (wireCodec sp binding io) D hs st o then
        processOneCuts io hs st o
      else processOneCuts io hs st o ++
        visitListCuts io hs (NodeAsChainShape.processOne (wireCodec sp binding io) D hs st o) cs

noncomputable def visitListCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) :
    AsChainShape.State sp R binding → List (Wire sp.n binding) → List (Cut (goldilocksNode sp))
  | _, [] => []
  | st, o :: os => visitCuts io hs st o ++
      visitListCuts io hs (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o) os
end

open Classical in
theorem visitCuts_mk (io : VoteAuth sp.n binding) (hs : List (Blocks.Header Info × Nat))
    (st : AsChainShape.State sp R binding) (a m cs) :
    visitCuts io hs st (.mk a m cs) =
      let o : Wire sp.n binding := .mk a m cs
      let D := AsChainShape.adapter (R := R) (binding := binding)
        (fun _ _ => true) (fun _ _ => true)
      if NodeAsChainShape.Refuses (wireCodec sp binding io) D hs st o then
        processOneCuts io hs st o
      else processOneCuts io hs st o ++
        visitListCuts io hs
          (NodeAsChainShape.processOne (wireCodec sp binding io) D hs st o) cs := by
  rw [visitCuts]

theorem visitListCuts_nil (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding) :
    visitListCuts io hs st [] = [] := by rfl

theorem visitListCuts_cons (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (os : List (Wire sp.n binding)) :
    visitListCuts io hs st (o :: os) = visitCuts io hs st o ++
      visitListCuts io hs (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o) os := by
  rw [visitListCuts]

mutual
theorem foldl_visitCuts (io : VoteAuth sp.n binding) (hs : List (Blocks.Header Info × Nat))
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) :
    (visitCuts io hs st o).foldl
      (Node.cutPost AsChainShape.encodeAC st.envelope.self st.envelope.now) st.node =
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).node := by
  classical
  cases o with
  | mk a m cs =>
    rw [visitCuts, NodeAsChainShape.visit]
    split
    · exact foldl_processOneCuts io hs st _
    · rw [List.foldl_append, foldl_processOneCuts]
      have h := processOne_identity io hs st (.mk a m cs)
      have hk := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      dsimp only at hk ht
      simpa only [hk, ht] using foldl_visitListCuts io hs
        (NodeAsChainShape.processOne (wireCodec sp binding io)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st (.mk a m cs)) cs

theorem foldl_visitListCuts (io : VoteAuth sp.n binding) (hs : List (Blocks.Header Info × Nat))
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding)) :
    (visitListCuts io hs st os).foldl
      (Node.cutPost AsChainShape.encodeAC st.envelope.self st.envelope.now) st.node =
      (NodeAsChainShape.visitList (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).node := by
  cases os with
  | nil => rfl
  | cons o os =>
    rw [visitListCuts, NodeAsChainShape.visitList, List.foldl_append, foldl_visitCuts]
    have h := visit_identity io hs st o
    have hk := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    dsimp only at hk ht
    simpa only [hk, ht] using foldl_visitListCuts io hs
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o) os
end

/-- Full receipt processing has exactly the native traversal's micro-cut fold. -/
theorem foldl_processCuts (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat)) :
    (visitCuts st.envelope.voteIO hs st o).foldl
      (Node.cutPost AsChainShape.encodeAC st.envelope.self st.envelope.now) st.node =
      (AsChainShape.process st o hs).node :=
  foldl_visitCuts st.envelope.voteIO hs st o

theorem blockLaws_processOneCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) :
    Node.BlockLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (processOneCuts io hs st o) := by
  unfold processOneCuts
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => exact .nil _
  | some e =>
    cases e with
    | tick x due => exact .nil _
    | restart => exact .nil _
    | block b => exact Node.blockLaws_onBlock _ _ _ _ _
    | message m => exact Node.blockLaws_ac _ _ _ _ _ (by intro b h; cases h)
    | attestation a => exact Node.blockLaws_attestation _ _ _ _ _

mutual
theorem blockLaws_visitCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) :
    Node.BlockLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (visitCuts io hs st o) := by
  classical
  cases o with
  | mk a m cs =>
    rw [visitCuts]
    split
    · exact blockLaws_processOneCuts _ _ _ _
    · apply Node.blockLaws_append
      · exact blockLaws_processOneCuts _ _ _ _
      · rw [foldl_processOneCuts]
        have h := processOne_identity io hs st (.mk a m cs)
        have hk := congrArg Prod.fst h
        have ht := congrArg Prod.snd h
        dsimp only at hk ht
        simpa only [hk, ht] using blockLaws_visitListCuts io hs
          (NodeAsChainShape.processOne (wireCodec sp binding io)
            (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st (.mk a m cs)) cs

theorem blockLaws_visitListCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) :
    Node.BlockLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (visitListCuts io hs st os) := by
  cases os with
  | nil => exact .nil _
  | cons o os =>
    rw [visitListCuts]
    apply Node.blockLaws_append
    · exact blockLaws_visitCuts _ _ _ _
    · rw [foldl_visitCuts]
      have h := visit_identity io hs st o
      have hk := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      dsimp only at hk ht
      simpa only [hk, ht] using blockLaws_visitListCuts io hs
        (NodeAsChainShape.visit (wireCodec sp binding io)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o) os
end

theorem acLaws_processOneCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) :
    Node.ACLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (processOneCuts io hs st o) := by
  unfold processOneCuts
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => exact Node.acLaws_nil _ _ _ _
  | some e =>
    cases e with
    | tick x due => exact Node.acLaws_nil _ _ _ _
    | restart => exact Node.acLaws_nil _ _ _ _
    | block b => exact Node.acLaws_onBlock _ _ _ _ _
    | message m => exact Node.acLaws_onMessage _ _ _ _ _
    | attestation a => exact Node.acLaws_onAttestation _ _ _ _ _

mutual
theorem acLaws_visitCuts (io : VoteAuth sp.n binding) (hs : List (Blocks.Header Info × Nat))
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) :
    Node.ACLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (visitCuts io hs st o) := by
  classical
  cases o with
  | mk a m cs =>
    rw [visitCuts]
    split
    · exact acLaws_processOneCuts _ _ _ _
    · apply Node.acLaws_append
      · exact acLaws_processOneCuts _ _ _ _
      · rw [foldl_processOneCuts]
        have h := processOne_identity io hs st (.mk a m cs)
        have hk := congrArg Prod.fst h
        have ht := congrArg Prod.snd h
        dsimp only at hk ht
        simpa only [hk, ht] using acLaws_visitListCuts io hs
          (NodeAsChainShape.processOne (wireCodec sp binding io)
            (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st (.mk a m cs)) cs

theorem acLaws_visitListCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) :
    Node.ACLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (visitListCuts io hs st os) := by
  cases os with
  | nil => exact Node.acLaws_nil _ _ _ _
  | cons o os =>
    rw [visitListCuts]
    apply Node.acLaws_append
    · exact acLaws_visitCuts _ _ _ _
    · rw [foldl_visitCuts]
      have h := visit_identity io hs st o
      have hk := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      dsimp only at hk ht
      simpa only [hk, ht] using acLaws_visitListCuts io hs
        (NodeAsChainShape.visit (wireCodec sp binding io)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o) os
end

end Consensus.Goldilocks.Dynasty.Simulation

end
