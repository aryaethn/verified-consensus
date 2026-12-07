module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFGLaw
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedActions

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

theorem fgLaws_tickCuts (st : AsChainShape.State sp R binding) :
    Node.FGLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node (tickCuts st) := by
  classical
  rw [tickCuts_eq]
  split
  · exact Node.fgLaws_acCall _ _ _ _ _
  · exact Node.fgLaws_nil _ _ _ _

theorem fgLaws_proposalCuts (st : AsChainShape.State sp R binding) :
    Node.FGLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (proposalCuts st) := by
  rw [proposalCuts_eq, Node.fgLaws_cons]
  exact ⟨Node.fgLabelLaw_ac _ _ _ _ _, Node.fgLaws_nil _ _ _ _⟩

theorem fgLaws_restartCuts (st : AsChainShape.State sp R binding)
    (self : Fin sp.n) (t : Time) :
    Node.FGLaws AsChainShape.encodeAC self t st.node (restartCuts st self t) := by
  rw [restartCuts_eq]
  exact Node.fgLaws_restart _ _ _ _

theorem fgLaws_admissionCuts (as : List (FG.Att sp.n))
    (st : NodeState (goldilocksNode sp) R) (self : Fin sp.n) (t : Time) :
    Node.FGLaws AsChainShape.encodeAC self t st (admissionCuts as) := by
  induction as generalizing st with
  | nil => rw [admissionCuts_nil]; exact Node.fgLaws_nil _ _ _ _
  | cons a as ih =>
    rw [admissionCuts_cons, Node.fgLaws_cons]
    have h := Node.fgLaws_onAttestation AsChainShape.encodeAC self t st a
    rw [Node.onAttestation, Node.fgLaws_cons] at h
    exact ⟨h.1, ih _⟩

theorem fgLaws_recordBlockCuts (st : AsChainShape.State sp R binding)
    (k : Fin sp.n) (h : Blocks.Header Info) (hs : List (Blocks.Header Info × Nat)) :
    Node.FGLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (recordBlockCuts st k h hs) := by
  rw [recordBlockCuts_eq]
  cases he : (wireCodec sp binding st.envelope.voteIO).decode h.info with
  | none => exact Node.fgLaws_nil _ _ _ _
  | some ap =>
    rcases ap with ⟨atts, p⟩
    cases hd : Goldilocks.NodeAsChainShape.rootOf hs h with
    | none => exact Node.fgLaws_nil _ _ _ _
    | some d => exact Node.fgLaws_onBlock _ _ _ _ _

theorem fgLaws_recordOwnCuts (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat)) :
    Node.FGLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (recordOwnCuts st o hs) := by
  rw [recordOwnCuts_eq]
  split
  · exact fgLaws_recordBlockCuts _ _ _ _
  · exact Node.fgLaws_nil _ _ _ _

theorem fgLaws_updateCuts (st : AsChainShape.State sp R binding)
    (release : Fin sp.n → Time → Bool) :
    Node.FGLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (updateCuts st ++ updateAdmissions release st) := by
  classical
  rw [updateCuts_eq, updateAdmissions_eq]
  dsimp only
  cases he : AC.acToFG sp st.node.ac st.node.fg.toStore.toFrame st.envelope.now with
  | mk ac target =>
    cases target with
    | none =>
      simp only [List.append_nil, Node.fgLaws_cons]
      exact ⟨Node.fgLabelLaw_ac _ _ _ _ _, Node.fgLaws_nil _ _ _ _⟩
    | some b =>
      simp only [List.cons_append, List.nil_append]
      rw [Node.fgLaws_cons]
      refine ⟨Node.fgLabelLaw_ac _ _ _ _ _, ?_⟩
      rw [Node.cutPost_ac]
      simp only [ACInterface.step, he]
      apply Node.fgLaws_append
      · exact Node.fgLaws_attest _ _ _ _ _
      · cases ha : st.node.fg.toStore.attest st.node.record st.envelope.self b with
        | none => exact Node.fgLaws_nil _ _ _ _
        | some ar =>
          rcases ar with ⟨a, record⟩
          dsimp only
          by_cases hr : release st.envelope.self st.envelope.now = true <;>
            simp only [hr, ↓reduceIte]
          · exact Node.fgLaws_onAttestation _ _ _ _ _
          · exact Node.fgLaws_nil _ _ _ _

theorem fgLaws_pollCuts (st : AsChainShape.State sp R binding)
    (release : Fin sp.n → Time → Bool) :
    Node.FGLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (pollCuts release st) := by
  classical
  rw [pollCuts_eq]
  apply Node.fgLaws_append
  · split
    · exact fgLaws_admissionCuts _ _ _ _
    · exact Node.fgLaws_nil _ _ _ _
  · rw [foldl_flushCuts]
    have h := afterFlush_identity release st
    have hk := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    dsimp only at hk ht
    dsimp only
    split
    · rw [← hk, ← ht]
      exact fgLaws_updateCuts _ release
    · exact Node.fgLaws_nil _ _ _ _

end Consensus.Goldilocks.Dynasty.Simulation

end
