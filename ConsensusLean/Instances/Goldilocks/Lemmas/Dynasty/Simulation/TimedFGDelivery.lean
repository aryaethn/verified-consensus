module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFGLaw
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDelivery

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

theorem fgLaws_processOneCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) :
    Node.FGLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (processOneCuts io hs st o) := by
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => rw [processOneCuts_none _ _ _ _ he]; exact Node.fgLaws_nil _ _ _ _
  | some e =>
    cases e with
    | tick x due => rw [processOneCuts_tick _ _ _ _ _ _ he]; exact Node.fgLaws_nil _ _ _ _
    | restart => rw [processOneCuts_restart _ _ _ _ he]; exact Node.fgLaws_nil _ _ _ _
    | block b => rw [processOneCuts_block _ _ _ _ _ he]; exact Node.fgLaws_onBlock _ _ _ _ _
    | message m => rw [processOneCuts_message _ _ _ _ _ he]; exact Node.fgLaws_onMessage _ _ _ _ _
    | attestation a =>
      rw [processOneCuts_attestation _ _ _ _ _ he]
      exact Node.fgLaws_onAttestation _ _ _ _ _

mutual
theorem fgLaws_visitCuts (io : VoteAuth sp.n binding) (hs : List (Blocks.Header Info × Nat))
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) :
    Node.FGLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (visitCuts io hs st o) := by
  classical
  cases o with
  | mk a m cs =>
    rw [visitCuts_mk]
    dsimp only
    split
    · exact fgLaws_processOneCuts _ _ _ _
    · apply Node.fgLaws_append
      · exact fgLaws_processOneCuts _ _ _ _
      · rw [foldl_processOneCuts]
        have h := processOne_identity io hs st (.mk a m cs)
        have hk := congrArg Prod.fst h
        have ht := congrArg Prod.snd h
        dsimp only at hk ht
        simpa only [hk, ht] using fgLaws_visitListCuts io hs
          (NodeAsChainShape.processOne (wireCodec sp binding io)
            (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st (.mk a m cs)) cs

theorem fgLaws_visitListCuts (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) :
    Node.FGLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (visitListCuts io hs st os) := by
  cases os with
  | nil => rw [visitListCuts_nil]; exact Node.fgLaws_nil _ _ _ _
  | cons o os =>
    rw [visitListCuts_cons]
    apply Node.fgLaws_append
    · exact fgLaws_visitCuts _ _ _ _
    · rw [foldl_visitCuts]
      have h := visit_identity io hs st o
      have hk := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      dsimp only at hk ht
      simpa only [hk, ht] using fgLaws_visitListCuts io hs
        (NodeAsChainShape.visit (wireCodec sp binding io)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o) os
end

end Consensus.Goldilocks.Dynasty.Simulation

end
