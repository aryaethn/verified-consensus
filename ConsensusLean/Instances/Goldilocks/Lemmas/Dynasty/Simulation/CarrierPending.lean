module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierPublication
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDelivery
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape
open Goldilocks.Simulation

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Native handler application only appends forwarding obligations. -/
theorem apply_forwards_mono (st : AsChainShape.State sp R binding) origin r :
    st.envelope.forwards ⊆ (AsChainShape.apply st origin r).envelope.forwards := by
  have step (s : Goldilocks.AsChainShape.State sp binding) (c : Cut (goldilocksNode sp)) :
      s.forwards ⊆ (match c with
        | .fg (.block B true) => queueAccepted s B | _ => s).forwards := by
    cases c with
    | ac _ => exact List.Subset.refl _
    | fg c =>
      cases c with
      | attest _ _ => exact List.Subset.refl _
      | attestation _ => exact List.Subset.refl _
      | block B accepted =>
        cases accepted
        · exact List.Subset.refl _
        · change s.forwards ⊆ (queueAccepted s B).forwards
          unfold queueAccepted
          cases B.parent with
          | none => exact List.Subset.refl _
          | some root =>
            dsimp only
            cases (if root = sp.genesisRoot then some none else
                (s.wrappers root).map some) with
            | none => exact List.Subset.refl _
            | some p => exact fun _ h => List.mem_append_left _ h
  have fold (cs : List (Cut (goldilocksNode sp))) :
      ∀ s : Goldilocks.AsChainShape.State sp binding,
      s.forwards ⊆ (cs.foldl (fun s c => match c with
        | .fg (.block B true) => queueAccepted s B | _ => s) s).forwards := by
    induction cs with
    | nil => exact fun _ => List.Subset.refl _
    | cons c cs ih => exact fun s q h => ih _ (step s c h)
  exact fold r.2 st.envelope

theorem processOne_forwards_mono (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o :
    st.envelope.forwards ⊆ (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.forwards := by
  classical
  have relay (s : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      (relayIf s c o).forwards = s.forwards := by
    unfold relayIf
    split <;> rfl
  unfold NodeAsChainShape.processOne
  split <;> (try exact List.Subset.refl _)
  all_goals dsimp only [AsChainShape.adapter]
  all_goals try rw (config := { transparency := .default }) [relay]
  all_goals exact apply_forwards_mono _ _ _

mutual
theorem visit_forwards_mono (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) :
    st.envelope.forwards ⊆ (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.forwards := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_forwards_mono io hs st _
    · exact fun q h => visitList_forwards_mono io hs _ cs
        (processOne_forwards_mono io hs st _ h)

theorem visitList_forwards_mono (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding)) :
    st.envelope.forwards ⊆ (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope.forwards := by
  cases os with
  | nil => exact List.Subset.refl _
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact fun q h => visitList_forwards_mono io hs _ os (visit_forwards_mono io hs st o h)
end

/-- A successful receipt queues its exact block with the acceptance clock. -/
theorem processOneCuts_acceptance_pending (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) (B : Blk sp)
    (hcover : WrappersCover st)
    (hc : .fg (.block B true) ∈ processOneCuts io hs st o) :
    ∃ p : Option (Wire sp.n binding),
      (st.envelope.now, p.toList ++ [blockObj sp B]) ∈
        (NodeAsChainShape.processOne (wireCodec sp binding io)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o
          ).envelope.forwards := by
  classical
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => rw [processOneCuts_none io hs st o he] at hc; cases hc
  | some e =>
    cases e with
    | tick x due => rw [processOneCuts_tick io hs st o x due he] at hc; cases hc
    | restart => rw [processOneCuts_restart io hs st o he] at hc; cases hc
    | attestation a =>
      rw [processOneCuts_attestation io hs st o a he] at hc
      simp [Node.onAttestation] at hc
    | message m =>
      rw [processOneCuts_message io hs st o m he] at hc
      simp [Node.onMessage, Node.acCall] at hc
    | block A =>
      rw [processOneCuts_block io hs st o A he] at hc
      have hBA := onBlock_accepted_eq st.node _ _ A B hc
      subst B
      obtain ⟨root, p, _, _, _, hq⟩ :=
        onBlock_queues_acceptance_parent st A hcover hc
      refine ⟨p, ?_⟩
      have hm : (st.envelope.now, p.toList ++ [blockObj sp A]) ∈
          (AsChainShape.apply st none
            (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node st.envelope.now A)
              ).envelope.forwards := by
        rw [hq]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      unfold NodeAsChainShape.processOne
      rw [he]
      dsimp only [AsChainShape.adapter]
      have relay (s : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
          (relayIf s c o).forwards = s.forwards := by
        unfold relayIf
        split <;> rfl
      rw (config := { transparency := .default }) [relay]
      exact hm

mutual
private theorem visit_covered (io : VoteAuth sp.n binding) hs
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
    · exact visits_covered io hs _ cs (wrappersCover_processOne io st _ hs h)

private theorem visits_covered (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding))
    (h : WrappersCover st) :
    WrappersCover (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os) := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact visits_covered io hs _ os (visit_covered io hs st o h)
end

mutual
/-- Recursive receipt traversal retains every acceptance obligation, even
when a later child is refused. -/
theorem visitCuts_acceptance_pending (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) (B : Blk sp)
    (hcover : WrappersCover st)
    (hc : .fg (.block B true) ∈ visitCuts io hs st o) :
    ∃ p : Option (Wire sp.n binding),
      (st.envelope.now, p.toList ++ [blockObj sp B]) ∈
        (NodeAsChainShape.visit (wireCodec sp binding io)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o
          ).envelope.forwards := by
  classical
  cases o with
  | mk a m cs =>
    rw [visitCuts_mk] at hc
    rw [NodeAsChainShape.visit]
    dsimp only at hc ⊢
    split at hc
    · rename_i h
      rw [ite_eq_left h]
      exact processOneCuts_acceptance_pending io hs st _ B hcover hc
    · rename_i h
      rw [ite_eq_right h]
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨p, hp⟩ := processOneCuts_acceptance_pending io hs st _ B hcover hc
        exact ⟨p, visitList_forwards_mono io hs _ cs hp⟩
      · have cover := wrappersCover_processOne io st (.mk a m cs) hs hcover
        obtain ⟨p, hp⟩ := visitListCuts_acceptance_pending io hs _ cs B cover hc
        have ht := congrArg Prod.snd (processOne_identity io hs st (.mk a m cs))
        dsimp only at ht
        exact ⟨p, by simpa only [ht] using hp⟩

theorem visitListCuts_acceptance_pending (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding)) (B : Blk sp)
    (hcover : WrappersCover st)
    (hc : .fg (.block B true) ∈ visitListCuts io hs st os) :
    ∃ p : Option (Wire sp.n binding),
      (st.envelope.now, p.toList ++ [blockObj sp B]) ∈
        (NodeAsChainShape.visitList (wireCodec sp binding io)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os
          ).envelope.forwards := by
  cases os with
  | nil => rw [visitListCuts_nil] at hc; cases hc
  | cons o os =>
    rw [visitListCuts_cons] at hc
    rw [NodeAsChainShape.visitList]
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨p, hp⟩ := visitCuts_acceptance_pending io hs st o B hcover hc
      exact ⟨p, visitList_forwards_mono io hs _ os hp⟩
    · have cover := visit_covered io hs st o hcover
      obtain ⟨p, hp⟩ := visitListCuts_acceptance_pending io hs _ os B cover hc
      have ht := congrArg Prod.snd (visit_identity io hs st o)
      dsimp only at ht
      exact ⟨p, by simpa only [ht] using hp⟩
end

/-- Own publication uses the same successful block handler as receipt. The
publication's block cut therefore queues its exact acceptance-clock carrier. -/
theorem recordBlockCuts_acceptance_pending (st : AsChainShape.State sp R binding)
    (k : Fin sp.n) (h : Blocks.Header Info) (hs : List (Blocks.Header Info × Nat))
    (B : Blk sp) (hcover : WrappersCover st)
    (hc : .fg (.block B true) ∈ recordBlockCuts st k h hs) :
    ∃ p : Option (Wire sp.n binding),
      (st.envelope.now, p.toList ++ [blockObj sp B]) ∈
        (NodeAsChainShape.recordBlock (wireCodec sp binding st.envelope.voteIO)
          (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) st k h hs
          ).envelope.forwards := by
  classical
  rw [recordBlockCuts_eq] at hc
  unfold NodeAsChainShape.recordBlock
  split at hc
  · rename_i atts payload root hdecode hroot
    rw [hdecode, hroot]
    dsimp only
    have hB := onBlock_accepted_eq st.node _ _ _ B hc
    subst B
    obtain ⟨_, p, _, _, _, hq⟩ := onBlock_queues_acceptance_parent st _ hcover hc
    refine ⟨p, ?_⟩
    change (st.envelope.now, p.toList ++ [blockObj sp _]) ∈
      (AsChainShape.apply st none (Node.onBlock AsChainShape.encodeAC
        st.envelope.self st.node st.envelope.now _)).envelope.forwards
    rw [hq]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · cases hc

theorem recordOwnCuts_acceptance_pending (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat)) (B : Blk sp)
    (hcover : WrappersCover st)
    (hc : .fg (.block B true) ∈ recordOwnCuts st o hs) :
    ∃ p : Option (Wire sp.n binding),
      (st.envelope.now, p.toList ++ [blockObj sp B]) ∈
        (AsChainShape.recordOwn st o hs).envelope.forwards := by
  classical
  rw [recordOwnCuts_eq] at hc
  split at hc
  · exact recordBlockCuts_acceptance_pending st _ _ hs B hcover hc
  · cases hc

end Consensus.Goldilocks.Dynasty.Simulation

end
