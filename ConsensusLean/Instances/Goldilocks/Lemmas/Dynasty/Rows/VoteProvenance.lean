module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Release
import ConsensusLean.Lemmas.Model.Objects

/-! # Native vote provenance

Canonical receipt authentication and publication causality through durable engine queues.
-/

-- Keep the private queue-source induction with its receipt and native-trace consumers.
set_option linter.style.longFile 1600

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape
open Consensus.Model (protoOf)

section Receipt

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- A received AC message cut is produced by decoding this object as a
message; a block's AC follow-up cannot introduce a message call. -/
theorem processOneCuts_message_origin (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (l : ACLabel (goldilocksNode sp)) (v : AC.Vote sp.n)
    (hl : Cut.ac l ∈ Simulation.processOneCuts io hs st o)
    (hv : l.call = .message v) :
    Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o =
      some (.message v) := by
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => rw [Simulation.processOneCuts_none io hs st o he] at hl; cases hl
  | some e =>
    cases e with
    | tick x due =>
      unfold Goldilocks.NodeAsChainShape.canonEvent at he
      split at he <;> cases he
    | restart =>
      unfold Goldilocks.NodeAsChainShape.canonEvent at he
      split at he <;> cases he
    | attestation a =>
      rw [Simulation.processOneCuts_attestation io hs st o a he] at hl
      simp only [Node.onAttestation, List.mem_singleton] at hl
      cases hl
    | message m =>
      rw [Simulation.processOneCuts_message io hs st o m he] at hl
      simp only [Node.onMessage, Node.acCall, List.mem_singleton, Cut.ac.injEq] at hl
      subst l
      cases hv
      rfl
    | block b =>
      rw [Simulation.processOneCuts_block io hs st o b he] at hl
      rcases Node.onBlock_cuts_cases AsChainShape.encodeAC st.envelope.self
        st.envelope.now st.node b with h | h | ⟨fg, _, _, h⟩
      · rw [h] at hl; cases hl
      · rw [h] at hl
        simp only [List.mem_singleton] at hl
        cases hl
      · rw [h] at hl
        simp only [Node.acCall, List.mem_cons, List.not_mem_nil, or_false,
          Cut.ac.injEq] at hl
        rcases hl with hl | hl
        · cases hl
        subst l
        cases hv

mutual
/-- Recursive receipt traversal keeps the exact carried object that decoded
to a message, including the refusal branch which does not visit children. -/
theorem visitCuts_message_origin (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (l : ACLabel (goldilocksNode sp)) (v : AC.Vote sp.n)
    (hl : Cut.ac l ∈ Simulation.visitCuts io hs st o) (hv : l.call = .message v) :
    ∃ w ∈ o.parts,
      Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs w =
        some (.message v) := by
  classical
  cases o with
  | mk a m cs =>
    rw [Simulation.visitCuts_mk] at hl
    dsimp only at hl
    split at hl
    · exact ⟨_, Model.Obj.Contains.refl _,
        processOneCuts_message_origin io hs st _ l v hl hv⟩
    · rcases List.mem_append.mp hl with hl | hl
      · exact ⟨_, Model.Obj.Contains.refl _,
          processOneCuts_message_origin io hs st _ l v hl hv⟩
      · obtain ⟨w, hw, hd⟩ := visitListCuts_message_origin io hs _ cs l v hl hv
        obtain ⟨c, hc, hw⟩ := List.mem_flatMap.mp hw
        exact ⟨w, Model.Obj.Contains.step hc hw, hd⟩

theorem visitListCuts_message_origin (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) (l : ACLabel (goldilocksNode sp)) (v : AC.Vote sp.n)
    (hl : Cut.ac l ∈ Simulation.visitListCuts io hs st os) (hv : l.call = .message v) :
    ∃ w ∈ os.flatMap Model.Obj.parts,
      Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs w =
        some (.message v) := by
  cases os with
  | nil => rw [Simulation.visitListCuts_nil] at hl; cases hl
  | cons o os =>
    rw [Simulation.visitListCuts_cons] at hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨w, hw, hd⟩ := visitCuts_message_origin io hs st o l v hl hv
      exact ⟨w, List.mem_append_left _ hw, hd⟩
    · obtain ⟨w, hw, hd⟩ := visitListCuts_message_origin io hs _ os l v hl hv
      exact ⟨w, List.mem_append_right _ hw, hd⟩
end

/-- The origin object passed the actual receiver's vote credential check. -/
theorem visitCuts_message_verified (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (l : ACLabel (goldilocksNode sp)) (v : AC.Vote sp.n)
    (hl : Cut.ac l ∈ Simulation.visitCuts io hs st o) (hv : l.call = .message v) :
    ∃ w ∈ o.parts, ∃ data token,
      decodeVote sp.n data = some v ∧
      io.check v.val (binding.voteRole v.slot) data token = true ∧
      w = voteObj v token := by
  obtain ⟨w, hw, hd⟩ := visitCuts_message_origin io hs st o l v hl hv
  have hm : decodeVoteObj sp io w = some v := by
    unfold Goldilocks.NodeAsChainShape.canonEvent at hd
    split at hd <;> cases hd
    assumption
  obtain ⟨token, heq, hc⟩ := Goldilocks.Simulation.eq_voteObj_of_decodeVoteObj hm
  exact ⟨w, hw, encodeVote v, token, Goldilocks.Simulation.decodeVote_encodeVote v, hc, heq⟩

/-- Own block admission cannot manufacture a received vote. -/
theorem recordBlockCuts_not_message (st : AsChainShape.State sp R binding)
    (k : Fin sp.n) (h : Blocks.Header Info) (hs : List (Blocks.Header Info × Nat))
    (l : ACLabel (goldilocksNode sp)) (v : AC.Vote sp.n)
    (hl : Cut.ac l ∈ Simulation.recordBlockCuts st k h hs) : l.call ≠ .message v := by
  rw [Simulation.recordBlockCuts_eq] at hl
  split at hl
  · rcases Node.onBlock_cuts_cases AsChainShape.encodeAC st.envelope.self
      st.envelope.now st.node _ with he | he | ⟨fg, _, _, he⟩
    · rw [he] at hl; cases hl
    · rw [he] at hl
      simp only [List.mem_singleton] at hl
      cases hl
    · rw [he] at hl
      simp only [Node.acCall, List.mem_cons, List.not_mem_nil, or_false,
        Cut.ac.injEq] at hl
      rcases hl with hl | hl
      · cases hl
      subst l
      intro hm
      cases hm
  · cases hl

theorem tickCuts_not_message (st : AsChainShape.State sp R binding)
    (l : ACLabel (goldilocksNode sp)) (v : AC.Vote sp.n)
    (hl : Cut.ac l ∈ Simulation.tickCuts st) : l.call ≠ .message v := by
  classical
  rw [Simulation.tickCuts_eq] at hl
  split at hl
  · simp only [Node.acCall, List.mem_singleton, Cut.ac.injEq] at hl
    subst l
    intro hm
    cases hm
  · cases hl

theorem proposalCuts_not_message (st : AsChainShape.State sp R binding)
    (l : ACLabel (goldilocksNode sp)) (v : AC.Vote sp.n)
    (hl : Cut.ac l ∈ Simulation.proposalCuts st) : l.call ≠ .message v := by
  rw [Simulation.proposalCuts_eq] at hl
  simp only [List.mem_singleton, Cut.ac.injEq] at hl
  subst l
  intro hm
  cases hm

theorem updateCuts_not_message (st : AsChainShape.State sp R binding)
    (l : ACLabel (goldilocksNode sp)) (v : AC.Vote sp.n)
    (hl : Cut.ac l ∈ Simulation.updateCuts st) : l.call ≠ .message v := by
  rw [Simulation.updateCuts_eq] at hl
  dsimp only at hl
  rcases List.mem_append.mp hl with hl | hl
  · simp only [List.mem_singleton, Cut.ac.injEq] at hl
    subst l
    intro hm
    cases hm
  · split at hl
    · cases hl
    · simp only [Node.attest] at hl
      split at hl <;> simp_all

theorem updateAdmissions_not_message (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding)
    (l : ACLabel (goldilocksNode sp)) (v : AC.Vote sp.n)
    (hl : Cut.ac l ∈ Simulation.updateAdmissions release st) : l.call ≠ .message v := by
  rw [Simulation.updateAdmissions_eq] at hl
  dsimp only at hl
  split at hl
  · cases hl
  · split at hl
    · cases hl
    · split at hl <;> simp_all

theorem admissionCuts_not_message (as : List (FG.Att sp.n))
    (l : ACLabel (goldilocksNode sp)) (v : AC.Vote sp.n)
    (hl : Cut.ac l ∈ Simulation.admissionCuts as) : l.call ≠ .message v := by
  induction as with
  | nil => rw [Simulation.admissionCuts_nil] at hl; cases hl
  | cons a as ih =>
    rw [Simulation.admissionCuts_cons] at hl
    rcases List.mem_cons.mp hl with hl | hl
    · cases hl
    · exact ih hl

theorem pollCuts_not_message (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding)
    (l : ACLabel (goldilocksNode sp)) (v : AC.Vote sp.n)
    (hl : Cut.ac l ∈ Simulation.pollCuts release st) : l.call ≠ .message v := by
  rw [Simulation.pollCuts_eq] at hl
  rcases List.mem_append.mp hl with hl | hl
  · split at hl
    · exact admissionCuts_not_message _ l v hl
    · cases hl
  · dsimp only at hl
    split at hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact updateCuts_not_message _ l v hl
      · exact updateAdmissions_not_message release _ l v hl
    · cases hl

theorem recordOwnCuts_not_message (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat))
    (l : ACLabel (goldilocksNode sp)) (v : AC.Vote sp.n)
    (hl : Cut.ac l ∈ Simulation.recordOwnCuts st o hs) : l.call ≠ .message v := by
  rw [Simulation.recordOwnCuts_eq] at hl
  split at hl
  · exact recordBlockCuts_not_message st _ _ hs l v hl
  · cases hl

theorem restartCuts_not_message (st : AsChainShape.State sp R binding)
    (self : Fin sp.n) (t : Time)
    (l : ACLabel (goldilocksNode sp)) (v : AC.Vote sp.n)
    (hl : Cut.ac l ∈ Simulation.restartCuts st self t) : l.call ≠ .message v := by
  rw [Simulation.restartCuts_eq] at hl
  simp only [Node.restart, Node.acCall, List.mem_singleton, Cut.ac.injEq] at hl
  subst l
  intro hm
  cases hm

private theorem recordBlock_voteIO (io : VoteAuth sp.n binding)
    (st : AsChainShape.State sp R binding) (k : Fin sp.n)
    (h : Blocks.Header Info) (hs : List (Blocks.Header Info × Nat)) :
    (NodeAsChainShape.recordBlock (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) st k h hs).envelope.voteIO =
        st.envelope.voteIO := by
  unfold NodeAsChainShape.recordBlock
  split <;> rfl

private theorem processOne_voteIO (io : VoteAuth sp.n binding)
    (st : AsChainShape.State sp R binding) (hs : List (Blocks.Header Info × Nat))
    (o : Wire sp.n binding) :
    (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.voteIO =
        st.envelope.voteIO := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · dsimp only [AsChainShape.adapter]
    have relay (st : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
        (Goldilocks.AsChainShape.relayIf st c o).voteIO = st.voteIO := by
      unfold Goldilocks.AsChainShape.relayIf
      split <;> rfl
    exact (relay _ _).trans rfl
  · rfl
  · rfl
  · rfl

mutual
private theorem visit_voteIO (io : VoteAuth sp.n binding)
    (st : AsChainShape.State sp R binding) (hs : List (Blocks.Header Info × Nat))
    (o : Wire sp.n binding) :
    (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.voteIO =
        st.envelope.voteIO := by
  classical
  cases o with
  | mk auth msg cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_voteIO io st hs _
    · exact (visitList_voteIO io _ hs cs).trans (processOne_voteIO io st hs _)

private theorem visitList_voteIO (io : VoteAuth sp.n binding)
    (st : AsChainShape.State sp R binding) (hs : List (Blocks.Header Info × Nat))
    (os : List (Wire sp.n binding)) :
    (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope.voteIO =
        st.envelope.voteIO := by
  cases os with
  | nil => rfl
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact (visitList_voteIO io _ hs os).trans (visit_voteIO io st hs o)
end

private theorem recordOwn_voteIO (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat)) :
    (AsChainShape.recordOwn st o hs).envelope.voteIO = st.envelope.voteIO := by
  unfold AsChainShape.recordOwn
  split
  · rfl
  · exact recordBlock_voteIO _ st _ _ hs
  · rfl

private theorem pollBatch_voteIO (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (t : Time) :
    (AsChainShape.pollBatch release st t).1.envelope.voteIO = st.envelope.voteIO := by
  classical
  have update : ∀ st : AsChainShape.State sp R binding,
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter (fun _ _ => true) release)
        st).envelope.voteIO = st.envelope.voteIO := by
    intro st
    unfold NodeAsChainShape.fgUpdate
    dsimp only
    split
    · rfl
    · split
      · rfl
      · dsimp only [AsChainShape.adapter]
        split <;> rfl
  unfold AsChainShape.pollBatch
  dsimp only
  split <;> split
  · exact update _
  · rfl
  · exact update _
  · rfl

/-- Receipt bookkeeping queues only votes emitted by its actual native cuts;
relaying an object does not manufacture an own-vote publication. -/
private theorem processOne_outbox_vote (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (data : WireVote) (token : Nat)
    (hm : Body.vote data token ∈
      (NodeAsChainShape.processOne (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.outbox) :
    Body.vote data token ∈ st.envelope.outbox ∨
      Body.vote data token ∈ emitted st.envelope.voteIO
        (Simulation.processOneCuts io hs st o) := by
  classical
  have relay (st : Goldilocks.AsChainShape.State sp binding) (c : Prop) [Decidable c] :
      (Goldilocks.AsChainShape.relayIf st c o).outbox = st.outbox := by
    unfold Goldilocks.AsChainShape.relayIf
    split <;> rfl
  unfold NodeAsChainShape.processOne at hm
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => exact Or.inl (by simpa only [he] using hm)
  | some e =>
    simp only [he] at hm
    cases e with
    | tick x due => exact Or.inl hm
    | restart => exact Or.inl hm
    | block b =>
      rw [Simulation.processOneCuts_block io hs st o b he]
      dsimp only [AsChainShape.adapter, AsChainShape.apply] at hm
      rw (config := { transparency := .default }) [relay] at hm
      exact List.mem_append.mp hm
    | message m =>
      rw [Simulation.processOneCuts_message io hs st o m he]
      exact List.mem_append.mp hm
    | attestation a =>
      rw [Simulation.processOneCuts_attestation io hs st o a he]
      dsimp only [AsChainShape.adapter, AsChainShape.apply] at hm
      rw (config := { transparency := .default }) [relay] at hm
      exact List.mem_append.mp hm

mutual
private theorem visit_outbox_vote (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (data : WireVote) (token : Nat)
    (hm : Body.vote data token ∈
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope.outbox) :
    Body.vote data token ∈ st.envelope.outbox ∨
      Body.vote data token ∈ emitted st.envelope.voteIO
        (Simulation.visitCuts io hs st o) := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit] at hm
    rw [Simulation.visitCuts_mk]
    dsimp only
    split at hm
    · rename_i h
      rw [ite_eq_left h]
      exact processOne_outbox_vote io hs st _ data token hm
    · rename_i h
      rw [ite_eq_right h]
      rcases visitList_outbox_vote io hs _ cs data token hm with hm | hm
      · rcases processOne_outbox_vote io hs st _ data token hm with hm | hm
        · exact Or.inl hm
        · exact Or.inr (by
            simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inl hm)
      · rw [processOne_voteIO] at hm
        exact Or.inr (by
          simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inr hm)

private theorem visitList_outbox_vote (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) (data : WireVote) (token : Nat)
    (hm : Body.vote data token ∈
      (NodeAsChainShape.visitList (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope.outbox) :
    Body.vote data token ∈ st.envelope.outbox ∨
      Body.vote data token ∈ emitted st.envelope.voteIO
        (Simulation.visitListCuts io hs st os) := by
  cases os with
  | nil => exact Or.inl hm
  | cons o os =>
    rw [NodeAsChainShape.visitList] at hm
    rw [Simulation.visitListCuts_cons]
    rcases visitList_outbox_vote io hs _ os data token hm with hm | hm
    · rcases visit_outbox_vote io hs st o data token hm with hm | hm
      · exact Or.inl hm
      · exact Or.inr (by
          simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inl hm)
    · rw [visit_voteIO] at hm
      exact Or.inr (by
        simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inr hm)
end

private theorem tick_outbox_vote (sign release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (data : WireVote) (token : Nat)
    (hm : Body.vote data token ∈
      (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).envelope.outbox) :
    Body.vote data token ∈ st.envelope.outbox ∨
      Body.vote data token ∈ emitted st.envelope.voteIO (Simulation.tickCuts st) := by
  classical
  unfold NodeAsChainShape.nodeTick at hm
  rw [Simulation.tickCuts_eq]
  dsimp only [AsChainShape.adapter] at hm
  by_cases h : sp.toParams.IsPublic st.envelope.now
  · rw (config := { transparency := .default }) [ite_eq_left h] at hm ⊢
    exact List.mem_append.mp hm
  · rw (config := { transparency := .default }) [ite_eq_right h] at hm
    exact Or.inl hm

private theorem propose_outbox (io : VoteAuth sp.n binding)
    (sign release : Fin sp.n → Time → Bool) (st : AsChainShape.State sp R binding)
    (slot : Blocks.Slot) :
    (NodeAsChainShape.propose (wireCodec sp binding io)
      (AsChainShape.adapter sign release) st slot).1.envelope.outbox = st.envelope.outbox := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> rfl

private theorem update_outbox_vote (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (data : WireVote) (token : Nat)
    (hm : Body.vote data token ∈
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter (fun _ _ => true) release)
        st).envelope.outbox) : Body.vote data token ∈ st.envelope.outbox := by
  classical
  unfold NodeAsChainShape.fgUpdate at hm
  dsimp only at hm
  split at hm
  · exact hm
  · split at hm
    · exact hm
    · dsimp only [AsChainShape.adapter] at hm
      split at hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact hm
        · simp only [List.mem_singleton, reduceCtorEq] at hm
      · exact hm

private theorem pollBatch_outbox_vote (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (t : Time) (data : WireVote) (token : Nat)
    (hm : Body.vote data token ∈ (AsChainShape.pollBatch release st t).1.envelope.outbox) :
    Body.vote data token ∈ st.envelope.outbox := by
  classical
  unfold AsChainShape.pollBatch at hm
  dsimp only at hm
  split at hm <;> split at hm
  · have h := update_outbox_vote release _ data token (List.mem_of_mem_drop hm)
    exact h
  · exact List.mem_of_mem_drop hm
  · have h := update_outbox_vote release _ data token (List.mem_of_mem_drop hm)
    exact h
  · exact List.mem_of_mem_drop hm

private theorem pollBatch_vote_source (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) (t : Time) (data : WireVote) (token : Nat)
    (cs : List (Wire sp.n binding))
    (hm : (Body.vote data token, cs) ∈ (AsChainShape.pollBatch release st t).2) :
    Body.vote data token ∈ st.envelope.outbox := by
  classical
  unfold AsChainShape.pollBatch at hm
  dsimp only at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · have hb := Option.mem_toList.mp hm
        obtain ⟨body, hbody, hpair⟩ := Option.map_eq_some_iff.mp hb
        have he := congrArg Prod.fst hpair
        dsimp only at he
        subst body
        have hmem := List.mem_of_mem_head? hbody
        split at hmem <;> split at hmem
        · have h := update_outbox_vote release _ data token hmem
          exact h
        · exact hmem
        · have h := update_outbox_vote release _ data token hmem
          exact h
        · exact hmem
      · obtain ⟨_, _, he⟩ := List.mem_map.mp hm
        cases he
    · obtain ⟨_, _, he⟩ := List.mem_map.mp hm
      cases he
  · split at hm
    · obtain ⟨_, _, he⟩ := List.mem_map.mp hm
      cases he
    · cases hm

private theorem recordBlock_outbox_vote
    (st : AsChainShape.State sp R binding) (k : Fin sp.n) (h : Blocks.Header Info)
    (hs : List (Blocks.Header Info × Nat)) (data : WireVote) (token : Nat)
    (hm : Body.vote data token ∈
      (NodeAsChainShape.recordBlock (wireCodec sp binding st.envelope.voteIO)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) st k h hs).envelope.outbox) :
    Body.vote data token ∈ st.envelope.outbox ∨
      Body.vote data token ∈ emitted st.envelope.voteIO
        (Simulation.recordBlockCuts st k h hs) := by
  unfold NodeAsChainShape.recordBlock at hm
  rw [Simulation.recordBlockCuts_eq]
  dsimp only at hm
  cases he : (wireCodec sp binding st.envelope.voteIO).decode h.info with
  | none => exact Or.inl (by simpa only [he] using hm)
  | some ap =>
    rcases ap with ⟨atts, p⟩
    cases hd : Goldilocks.NodeAsChainShape.rootOf hs h with
    | none => exact Or.inl (by simpa only [he, hd] using hm)
    | some d =>
      simp only [he, hd] at hm ⊢
      exact List.mem_append.mp hm

private theorem recordOwn_outbox_vote (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat))
    (data : WireVote) (token : Nat)
    (hm : Body.vote data token ∈ (AsChainShape.recordOwn st o hs).envelope.outbox) :
    Body.vote data token ∈ st.envelope.outbox ∨
      Body.vote data token ∈ emitted st.envelope.voteIO (Simulation.recordOwnCuts st o hs) := by
  unfold AsChainShape.recordOwn at hm
  rw [Simulation.recordOwnCuts_eq]
  split at hm
  · exact Or.inl hm
  · exact recordBlock_outbox_vote st _ _ hs data token hm
  · exact Or.inl hm

end Receipt

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem vote_of_timed_cut {i : Nat}
    {ev : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some ev) {t : Time}
    {l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn))}
    (hl : (t, Cut.ac l) ∈ Simulation.timedCutsAt S epochOf rho hn ev.node i)
    {em} (hem : em ∈ l.emits) :
    ∃ k < Simulation.nativeCutMap S epochOf rho hn (i + 1),
      AC.VoteAt (Simulation.nativeACTrace S epochOf rho hn) (rho.ownKey ev.node) k em := by
  obtain ⟨j, hj, hjl⟩ := List.getElem_of_mem hl
  have hg : (Simulation.timedCutsAt S epochOf rho hn ev.node i)[j]? = some (t, .ac l) := by
    rw [List.getElem?_eq_getElem hj, hjl]
  have ha := Simulation.nativeTrace_at S epochOf rho hn he hg
  refine ⟨Simulation.nativeCutMap S epochOf rho hn i + j, ?_, l, ?_, hem⟩
  · rw [Simulation.nativeCutMap_succ, Simulation.nativeEventAddresses_length S epochOf rho hn he]
    omega
  · rw [Simulation.nativeACTrace_callAt]
    exact ⟨ha.1, ha.2.2.2.2.1⟩

omit [DecidableEq V] in
private theorem act_outbox_vote
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (data : WireVote) (token : Nat)
    (hm : Body.vote data token ∈
      ((((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
          d).1).1
          hn).envelope.outbox) :
    Body.vote data token ∈ (st.1 hn).envelope.outbox ∨
      Body.vote data token ∈ emitted (st.1 hn).envelope.voteIO
        (Simulation.actCuts S epochOf hn st d) := by
  cases d with
  | act s k => exact Or.inl hm
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps] at hm
    rw [dite_eq_left hn] at hm
    dsimp only [AsChainShape.nodeOps] at hm
    rw [propose_outbox] at hm
    exact Or.inl hm
  | pollPropose t =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps] at hm
    rw [dite_eq_left hn] at hm
    rw [Simulation.actCuts_pollPropose]
    exact tick_outbox_vote _ _ _ data token hm
  | poll t =>
    dsimp only [protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps] at hm
    rw [dite_eq_left hn] at hm
    exact Or.inl (pollBatch_outbox_vote _ _ (t : Time) data token hm)

omit [DecidableEq V] in
private theorem releaseAll_outbox_vote (k : Model.Key (Model.pubOf E))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (cs : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (data : WireVote) (token : Nat)
    (hm : Body.vote data token ∈
      ((Model.releaseAll
          (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
        rho.hash k nd cs).1.st.1 hn).envelope.outbox) :
    Body.vote data token ∈ (nd.st.1 hn).envelope.outbox ∨
      Body.vote data token ∈ emitted (nd.st.1 hn).envelope.voteIO
        (Simulation.releaseCuts S epochOf rho hn k nd cs) := by
  induction cs generalizing nd with
  | nil => exact Or.inl hm
  | cons c cs ih =>
    rw [Model.releaseAll] at hm
    rw [Simulation.releaseCuts_cons]
    split at hm
    · rename_i h
      rw [ite_eq_left h]
      rcases ih _ hm with hm | hm
      · rcases recordOwn_outbox_vote (nd.st.1 hn) c (Model.digests rho.hash c)
          data token hm with hm | hm
        · exact Or.inl hm
        · exact Or.inr (by
            simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inl hm)
      · have hv := recordOwn_voteIO (nd.st.1 hn) c (Model.digests rho.hash c)
        change Body.vote data token ∈ emitted
          (AsChainShape.recordOwn (nd.st.1 hn) c (Model.digests rho.hash c)).envelope.voteIO
          _ at hm
        rw [hv] at hm
        exact Or.inr (by
          simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inr hm)
    · rename_i h
      rw [ite_eq_right h]
      exact ih nd hm

omit [DecidableEq V] in
private theorem act_voteIO
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    ((((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st d).1).1
        hn).envelope.voteIO =
      (st.1 hn).envelope.voteIO := by
  cases d with
  | act s k => rfl
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    dsimp only [AsChainShape.nodeOps]
    unfold NodeAsChainShape.propose
    dsimp only
    split <;> rfl
  | pollPropose t =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    dsimp only [AsChainShape.nodeOps]
    unfold NodeAsChainShape.nodeTick
    split <;> rfl
  | poll t =>
    dsimp only [protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact pollBatch_voteIO _ _ (t : Time)

omit [DecidableEq V] in
private theorem dutyStep_outbox_vote (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (data : WireVote) (token : Nat)
    (hm : Body.vote data token ∈ ((rho.dutyStep v nd d).1.st.1 hn).envelope.outbox) :
    Body.vote data token ∈ (nd.st.1 hn).envelope.outbox ∨
      Body.vote data token ∈ emitted (nd.st.1 hn).envelope.voteIO
        (Simulation.dutyCuts S epochOf rho hn v nd d) := by
  unfold Model.Run.dutyStep at hm
  rw [Simulation.dutyCuts_eq]
  split at hm
  · rename_i h
    rw [ite_eq_left h]
    rcases releaseAll_outbox_vote S epochOf rho hn _ _ _ data token hm with hm | hm
    · rcases act_outbox_vote S epochOf hn nd.st d data token hm with hm | hm
      · exact Or.inl hm
      · exact Or.inr (by
          simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inl hm)
    · rw [act_voteIO] at hm
      exact Or.inr (by
        simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inr hm)
  · exact Or.inl hm

omit [DecidableEq V] in
private theorem releaseAll_voteIO (k : Model.Key (Model.pubOf E))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (cs : List
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object) :
    ((Model.releaseAll (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
      rho.hash k nd cs).1.st.1 hn).envelope.voteIO = (nd.st.1 hn).envelope.voteIO := by
  apply Model.releaseAll_invariant (fun st :
    (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State =>
    (st.1 hn).envelope.voteIO = (nd.st.1 hn).envelope.voteIO) rho.hash k nd cs
  · intro st o hs _ h
    exact (recordOwn_voteIO (st.1 hn) o hs).trans h
  · rfl

omit [DecidableEq V] in
private theorem dutyStep_voteIO (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    ((rho.dutyStep v nd d).1.st.1 hn).envelope.voteIO = (nd.st.1 hn).envelope.voteIO := by
  unfold Model.Run.dutyStep
  split
  · exact (releaseAll_voteIO S epochOf rho hn _ _ _).trans (act_voteIO S epochOf hn nd.st d)
  · rfl

omit [DecidableEq V] in
private theorem runDuties_outbox_vote (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (data : WireVote) (token : Nat)
    (hm : Body.vote data token ∈ ((rho.runDuties v nd ds).1.st.1 hn).envelope.outbox) :
    Body.vote data token ∈ (nd.st.1 hn).envelope.outbox ∨
      Body.vote data token ∈ emitted (nd.st.1 hn).envelope.voteIO
        (Simulation.dutiesCuts S epochOf rho hn v nd ds) := by
  induction ds generalizing nd with
  | nil => exact Or.inl hm
  | cons d ds ih =>
    rw [rho.runDuties_cons] at hm
    rw [Simulation.dutiesCuts_cons]
    rcases ih _ hm with hm | hm
    · rcases dutyStep_outbox_vote S epochOf rho hn v nd d data token hm with hm | hm
      · exact Or.inl hm
      · exact Or.inr (by
          simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inl hm)
    · rw [dutyStep_voteIO] at hm
      exact Or.inr (by
        simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inr hm)

omit [DecidableEq V] in
private theorem dutyStep_vote_source (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (m : AC.Vote (Fintype.card V)) (token : Nat)
    (hm : voteObj m token ∈ (rho.dutyStep v nd d).2) :
    Body.vote (encodeVote m) token ∈ (nd.st.1 hn).envelope.outbox := by
  unfold Model.Run.dutyStep at hm
  split at hm
  · have hc := Model.releaseAll_subset _ _ _ _ _ hm
    obtain ⟨msg, cs, hc, _, _, he⟩ := rho.mem_signedCandidate.mp hc
    have hmsg := congrArg Model.Obj.msg he
    have hcs := congrArg Model.Obj.carried he
    change .data (Body.vote (encodeVote m) token) = msg at hmsg
    change [] = cs at hcs
    subst msg cs
    cases d with
    | act s k => cases hc
    | propose s hs =>
      dsimp only [protoOf, compiled, compile, withMempool,
        Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
        Goldilocks.NodeAsChainShape.familyOps] at hc
      rw [dite_eq_left hn] at hc
      obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hc)
      cases he
    | pollPropose t =>
      dsimp only [protoOf, compiled, compile, withMempool,
        Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
        Goldilocks.NodeAsChainShape.familyOps] at hc
      rw [dite_eq_left hn] at hc
      cases hc
    | poll t =>
      dsimp only [protoOf, compiled, compile,
        Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
        Goldilocks.NodeAsChainShape.familyOps] at hc
      rw [dite_eq_left hn] at hc
      obtain ⟨⟨b, cs⟩, hb, he⟩ := List.mem_map.mp hc
      have hbody := Model.Msg.data.inj (congrArg Prod.fst he)
      have hcar := congrArg Prod.snd he
      dsimp only at hbody hcar
      subst b cs
      exact pollBatch_vote_source _ _ (t : Time) _ _ [] hb
  · cases hm

omit [DecidableEq V] in
private theorem runDuties_vote_source (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (m : AC.Vote (Fintype.card V)) (token : Nat)
    (hm : voteObj m token ∈ (rho.runDuties v nd ds).2) :
    Body.vote (encodeVote m) token ∈ (nd.st.1 hn).envelope.outbox ∨
      Body.vote (encodeVote m) token ∈ emitted (nd.st.1 hn).envelope.voteIO
        (Simulation.dutiesCuts S epochOf rho hn v nd ds) := by
  induction ds generalizing nd with
  | nil => cases hm
  | cons d ds ih =>
    rw [rho.runDuties_cons] at hm
    rw [Simulation.dutiesCuts_cons]
    rcases List.mem_append.mp hm with hm | hm
    · exact Or.inl (dutyStep_vote_source S epochOf rho hn v nd d m token hm)
    · rcases ih _ hm with hm | hm
      · rcases dutyStep_outbox_vote S epochOf rho hn v nd d _ token hm with hm | hm
        · exact Or.inl hm
        · exact Or.inr (by
            simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inl hm)
      · rw [dutyStep_voteIO] at hm
        exact Or.inr (by
          simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inr hm)

omit [DecidableEq V] in
private theorem vote_not_gossip
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (k : Model.Key (Model.pubOf E)) (t : Time)
    (m : AC.Vote (Fintype.card V)) (token : Nat) :
    voteObj m token ∉
      (Model.releaseAll
          (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
        rho.hash k nd
        (Model.gossipCandidates
            (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
          nd.st t)).2 := by
  intro hm
  obtain ⟨_, _, he⟩ := Model.mem_gossipCandidates.mp
    (Model.releaseAll_subset _ _ _ _ _ hm)
  have ha := congrArg Model.Obj.auth he
  cases ha

omit [DecidableEq V] in
private theorem runDuties_voteIO (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    ((rho.runDuties v nd ds).1.st.1 hn).envelope.voteIO =
      (nd.st.1 hn).envelope.voteIO := by
  induction ds generalizing nd with
  | nil => rfl
  | cons d ds ih =>
    rw [rho.runDuties_cons]
    exact (ih _).trans (dutyStep_voteIO S epochOf rho hn v nd d)

omit [DecidableEq V] in
private theorem tick_vote_source (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (m : AC.Vote (Fintype.card V)) (token : Nat)
    (hm : voteObj m token ∈ (rho.tick nd v t).2) :
    Body.vote (encodeVote m) token ∈ (nd.st.1 hn).envelope.outbox ∨
      Body.vote (encodeVote m) token ∈ emitted (nd.st.1 hn).envelope.voteIO
        (Simulation.engineTickCuts S epochOf rho hn v t nd) := by
  unfold Model.Run.tick at hm
  rw [Simulation.engineTickCuts_eq]
  split at hm
  · rename_i h
    rw [ite_eq_left h]
    rcases List.mem_append.mp hm with hm | hm
    · rcases runDuties_vote_source S epochOf rho hn v _ _ m token hm with hm | hm
      · exact Or.inl hm
      · have hv :
            (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
                nd.st t
              (Model.mempool rho.inbox v t)).1 hn).envelope.voteIO =
              (nd.st.1 hn).envelope.voteIO := by rfl
        rw [hv] at hm
        rw [Simulation.dutiesGossipCuts_eq]
        exact Or.inr (by
          simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inl hm)
    · exact False.elim (vote_not_gossip S epochOf rho _ _ t m token hm)
  · cases hm

omit [DecidableEq V] in
private theorem deliver_vote_source (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (m : AC.Vote (Fintype.card V)) (token : Nat)
    (hm : voteObj m token ∈ (rho.deliver nd v o t).2) :
    Body.vote (encodeVote m) token ∈ (nd.st.1 hn).envelope.outbox ∨
      Body.vote (encodeVote m) token ∈ emitted (nd.st.1 hn).envelope.voteIO
        (Simulation.engineDeliveryCuts S epochOf rho hn v t nd o) := by
  unfold Model.Run.deliver at hm
  rw [Simulation.engineDeliveryCuts_eq]
  rcases List.mem_append.mp hm with hm | hm
  · rcases runDuties_vote_source S epochOf rho hn v _ _ m token hm with hm | hm
    · rcases visit_outbox_vote _ (Model.digests rho.hash o) (nd.st.1 hn) o
        _ token hm with hm | hm
      · exact Or.inl hm
      · exact Or.inr (by
          simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inl hm)
    · change Body.vote (encodeVote m) token ∈ emitted
        (AsChainShape.process (nd.st.1 hn) o (Model.digests rho.hash o)).envelope.voteIO _ at hm
      rw [show (AsChainShape.process (nd.st.1 hn) o
          (Model.digests rho.hash o)).envelope.voteIO =
          (nd.st.1 hn).envelope.voteIO from visit_voteIO _ _ _ _] at hm
      rw [Simulation.dutiesGossipCuts_eq]
      exact Or.inr (by
        simp only [emitted, List.flatMap_append, List.mem_append] at hm ⊢
        exact Or.inr (Or.inl hm))
  · exact False.elim (vote_not_gossip S epochOf rho _ _ t m token hm)

omit [DecidableEq V] in
private theorem tick_outbox_source (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (data : WireVote) (token : Nat)
    (hm : Body.vote data token ∈ ((rho.tick nd v t).1.st.1 hn).envelope.outbox) :
    Body.vote data token ∈ (nd.st.1 hn).envelope.outbox ∨
      Body.vote data token ∈ emitted (nd.st.1 hn).envelope.voteIO
        (Simulation.engineTickCuts S epochOf rho hn v t nd) := by
  unfold Model.Run.tick at hm
  rw [Simulation.engineTickCuts_eq]
  split at hm
  · rename_i h
    rw [ite_eq_left h]
    rw [Simulation.dutiesGossipCuts_eq]
    have hv :
        (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
            nd.st t
          (Model.mempool rho.inbox v t)).1 hn).envelope.voteIO =
            (nd.st.1 hn).envelope.voteIO := by rfl
    rcases releaseAll_outbox_vote S epochOf rho hn _ _ _ data token hm with hm | hm
    · rcases runDuties_outbox_vote S epochOf rho hn v _ _ data token hm with hm | hm
      · exact Or.inl hm
      · rw [hv] at hm
        exact Or.inr (by
          simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inl hm)
    · rw [runDuties_voteIO, hv] at hm
      exact Or.inr (by
        simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inr hm)
  · exact Or.inl hm

omit [DecidableEq V] in
private theorem deliver_outbox_source (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (data : WireVote) (token : Nat)
    (hm : Body.vote data token ∈ ((rho.deliver nd v o t).1.st.1 hn).envelope.outbox) :
    Body.vote data token ∈ (nd.st.1 hn).envelope.outbox ∨
      Body.vote data token ∈ emitted (nd.st.1 hn).envelope.voteIO
        (Simulation.engineDeliveryCuts S epochOf rho hn v t nd o) := by
  unfold Model.Run.deliver at hm
  rw [Simulation.engineDeliveryCuts_eq, Simulation.dutiesGossipCuts_eq]
  have hv :
      (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process
          nd.st o
        (Model.digests rho.hash o)).1 hn).envelope.voteIO =
        (nd.st.1 hn).envelope.voteIO := visit_voteIO _ _ _ _
  rcases releaseAll_outbox_vote S epochOf rho hn _ _ _ data token hm with hm | hm
  · rcases runDuties_outbox_vote S epochOf rho hn v _ _ data token hm with hm | hm
    · rcases visit_outbox_vote _ (Model.digests rho.hash o) (nd.st.1 hn) o
        data token hm with hm | hm
      · exact Or.inl hm
      · exact Or.inr (by
          simpa only [emitted, List.flatMap_append, List.mem_append] using Or.inl hm)
    · rw [hv] at hm
      exact Or.inr (by
        simp only [emitted, List.flatMap_append, List.mem_append] at hm ⊢
        exact Or.inr (Or.inl hm))
  · rw [runDuties_voteIO, hv] at hm
    exact Or.inr (by
      simp only [emitted, List.flatMap_append, List.mem_append] at hm ⊢
      exact Or.inr (Or.inr hm))

private theorem step_outbox_source (v : V)
    (w : V → Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (data : WireVote) (token : Nat)
    (hm : Body.vote data token ∈ ((rho.step w e v).st.1 hn).envelope.outbox) :
    Body.vote data token ∈ ((w v).st.1 hn).envelope.outbox ∨
      Body.vote data token ∈ emitted ((w v).st.1 hn).envelope.voteIO
        (Simulation.engineEventCuts S epochOf rho hn v w e) := by
  cases e with
  | tick u t =>
    by_cases h : u = v
    · subst u
      simp only [Model.Run.step, Function.update_self] at hm
      simpa only [Simulation.engineEventCuts_tick, ite_true] using
        tick_outbox_source S epochOf rho hn v t (w v) data token hm
    · exact Or.inl (by
        simpa only [Model.Run.step, Function.update_of_ne (Ne.symm h)] using hm)
  | deliver u o t =>
    by_cases h : u = v
    · subst u
      simp only [Model.Run.step, Function.update_self] at hm
      simpa only [Simulation.engineEventCuts_deliver, ite_true] using
        deliver_outbox_source S epochOf rho hn v t (w v) o data token hm
    · exact Or.inl (by
        simpa only [Model.Run.step, Function.update_of_ne (Ne.symm h)] using hm)
  | restart u t =>
    by_cases h : u = v
    · subst u
      simp only [Model.Run.step, Function.update_self] at hm
      dsimp only [protoOf, compiled, compile, withMempool,
        Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
        Goldilocks.NodeAsChainShape.familyOps, AsChainShape.nodeOps,
        NodeAsChainShape.restore, AsChainShape.adapter] at hm
      change Body.vote data token ∈ ((w v).st.1 hn).envelope.outbox ++
        emitted ((w v).st.1 hn).envelope.voteIO
          (Node.restart (rho.ownKey v) ((w v).st.1 hn).node t).2 at hm
      rw (config := { transparency := .default })
        [Simulation.engineEventCuts_restart, ite_eq_left rfl, Simulation.restartCuts_eq]
      exact List.mem_append.mp hm
    · exact Or.inl (by
        simpa only [Model.Run.step, Function.update_of_ne (Ne.symm h)] using hm)

private theorem outbox_event_source (v : V) (i : Nat) (data : WireVote) (token : Nat)
    (hm : Body.vote data token ∈ (Simulation.stateAt S epochOf rho hn v i).envelope.outbox) :
    ∃ j < i, ∃ e, rho.events[j]? = some e ∧
      Body.vote data token ∈ emitted (Simulation.stateAt S epochOf rho hn v j).envelope.voteIO
        (Simulation.engineEventCuts S epochOf rho hn v (rho.stateBefore j) e) := by
  induction i with
  | zero => cases hm
  | succ i ih =>
    cases he : rho.events[i]? with
    | none =>
      have hs : Simulation.stateAt S epochOf rho hn v (i + 1) =
          Simulation.stateAt S epochOf rho hn v i := by
        simp only [Simulation.stateAt, Model.Run.stateBefore, List.take_add_one, he,
          Option.toList_none, List.append_nil]
      obtain ⟨j, hj, e, he, hm⟩ := ih (hs ▸ hm)
      exact ⟨j, by omega, e, he, hm⟩
    | some e =>
      rw [show Simulation.stateAt S epochOf rho hn v (i + 1) =
          (rho.step (rho.stateBefore i) e v).st.1 hn from
        congrArg (fun w => (w v).st.1 hn) (rho.stateBefore_succ he)] at hm
      rcases step_outbox_source S epochOf rho hn v _ e data token hm with hm | hm
      · obtain ⟨j, hj, e, he, hm⟩ := ih hm
        exact ⟨j, by omega, e, he, hm⟩
      · exact ⟨i, by omega, e, he, hm⟩

private theorem vote_of_event_emitted {i : Nat} {v : V}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) (m : AC.Vote (Fintype.card V)) (token : Nat)
    (hm : Body.vote (encodeVote m) token ∈
      emitted (Simulation.stateAt S epochOf rho hn v i).envelope.voteIO
        (Simulation.engineEventCuts S epochOf rho hn v (rho.stateBefore i) e)) :
    ∃ k < Simulation.nativeCutMap S epochOf rho hn (i + 1),
      ∃ em, AC.VoteAt (Simulation.nativeACTrace S epochOf rho hn) (rho.ownKey v) k em ∧
        em.msg = m := by
  obtain ⟨⟨l, hl, em, hem, hmsg⟩, _⟩ := Goldilocks.Simulation.mem_emitted.mp hm
  have hnode : e.node = v := by
    cases e with
    | tick u t =>
      rw [Simulation.engineEventCuts_tick] at hl
      split at hl
      · assumption
      · cases hl
    | deliver u o t =>
      rw [Simulation.engineEventCuts_deliver] at hl
      split at hl
      · assumption
      · cases hl
    | restart u t =>
      rw [Simulation.engineEventCuts_restart] at hl
      split at hl
      · assumption
      · cases hl
  have htimed : ∃ t, (t, Cut.ac l) ∈ Simulation.timedCutsAt S epochOf rho hn e.node i := by
    cases e with
    | tick u t =>
      dsimp only [Model.Event.node] at hnode ⊢
      subst u
      rw [Simulation.timedCutsAt_tick S epochOf rho hn v i t he]
      rw [Simulation.engineEventCuts_tick, ite_eq_left rfl] at hl
      exact ⟨t, List.mem_map.mpr ⟨_, hl, rfl⟩⟩
    | deliver u o t =>
      dsimp only [Model.Event.node] at hnode ⊢
      subst u
      rw [Simulation.timedCutsAt_deliver S epochOf rho hn v i t o he]
      rw [Simulation.engineEventCuts_deliver, ite_eq_left rfl,
        Simulation.engineDeliveryCuts_eq] at hl
      exact ⟨_, List.mem_map.mpr ⟨_, hl, rfl⟩⟩
    | restart u t =>
      dsimp only [Model.Event.node] at hnode ⊢
      subst u
      rw [Simulation.timedCutsAt_restart S epochOf rho hn v i t he]
      rw [Simulation.engineEventCuts_restart, ite_eq_left rfl] at hl
      exact ⟨t, List.mem_map.mpr ⟨_, hl, rfl⟩⟩
  obtain ⟨t, htimed⟩ := htimed
  obtain ⟨k, hk, hv⟩ := vote_of_timed_cut S epochOf rho hn he htimed hem
  rw [hnode] at hv
  exact ⟨k, hk, em, hv, hmsg⟩

/-- Every queued canonical vote has an actual native emission strictly before
the current engine-event boundary, even if polling was delayed by restarts. -/
theorem outbox_vote_before (v : V) (i : Nat)
    (m : AC.Vote (Fintype.card V)) (token : Nat)
    (hm : Body.vote (encodeVote m) token ∈
      (Simulation.stateAt S epochOf rho hn v i).envelope.outbox) :
    ∃ k < Simulation.nativeCutMap S epochOf rho hn i,
      ∃ em, AC.VoteAt (Simulation.nativeACTrace S epochOf rho hn) (rho.ownKey v) k em ∧
        em.msg = m := by
  obtain ⟨j, hj, e, he, hm⟩ := outbox_event_source S epochOf rho hn v i _ token hm
  obtain ⟨k, hk, em, hv, hm⟩ := vote_of_event_emitted S epochOf rho hn he m token hm
  have hle := Simulation.nativeCutMap_mono S epochOf rho hn (show j + 1 ≤ i by omega)
  exact ⟨k, lt_of_lt_of_le hk hle, em, hv, hm⟩

/-- An actual release of a canonical vote follows an actual native emission
by that engine node, not merely a credential authorizing it. -/
theorem released_vote_before {i : Nat} {v : V} {t : Time}
    (hs : rho.SendsAt v i t) (m : AC.Vote (Fintype.card V)) (token : Nat)
    (hm : voteObj m token ∈ rho.releasesAt i) :
    ∃ k < Simulation.nativeCutMap S epochOf rho hn (i + 1),
      ∃ em, AC.VoteAt (Simulation.nativeACTrace S epochOf rho hn) (rho.ownKey v) k em ∧
        em.msg = m := by
  have source : Body.vote (encodeVote m) token ∈
        (Simulation.stateAt S epochOf rho hn v i).envelope.outbox ∨
      ∃ e, rho.events[i]? = some e ∧
        Body.vote (encodeVote m) token ∈
          emitted (Simulation.stateAt S epochOf rho hn v i).envelope.voteIO
            (Simulation.engineEventCuts S epochOf rho hn v (rho.stateBefore i) e) := by
    rcases hs with he | ⟨o, he⟩
    · simp only [Model.Run.releasesAt, he] at hm
      rcases tick_vote_source S epochOf rho hn v t _ m token hm with hm | hm
      · exact Or.inl hm
      · exact Or.inr ⟨_, he, by
          simpa only [Simulation.engineEventCuts_tick, ite_true] using hm⟩
    · simp only [Model.Run.releasesAt, he] at hm
      rcases deliver_vote_source S epochOf rho hn v t _ o m token hm with hm | hm
      · exact Or.inl hm
      · exact Or.inr ⟨_, he, by
          simpa only [Simulation.engineEventCuts_deliver, ite_true] using hm⟩
  rcases source with hm | ⟨e, he, hm⟩
  · obtain ⟨k, hk, em, hv, hm⟩ := outbox_vote_before S epochOf rho hn v i m token hm
    exact ⟨k, lt_of_lt_of_le hk (Simulation.nativeCutMap_mono S epochOf rho hn (by omega)),
      em, hv, hm⟩
  · exact vote_of_event_emitted S epochOf rho hn he m token hm

/-- Actual receipt credentials are the receiver's installed engine credentials,
through restarts, recursive receipts and late publication. -/
theorem engine_voteIO (v : V) (i : Nat) :
    (Simulation.stateAt S epochOf rho hn v i).envelope.voteIO = rho.voteIO v := by
  let Q := fun st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E).State =>
    (st.1 hn).envelope.voteIO = rho.voteIO v
  have hr : ∀ st o hs, Q st →
      Q
          ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).recordOwn
              st o
          hs) := by
    intro st o hs h
    exact (recordOwn_voteIO (st.1 hn) o hs).trans h
  have ha : ∀ st d, Q st →
      Q ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
          d).1 := by
    intro st d h
    exact (act_voteIO S epochOf hn st d).trans h
  induction i with
  | zero => rfl
  | succ i ih =>
    cases he : rho.events[i]? with
    | none =>
      simpa only [Simulation.stateAt, Model.Run.stateBefore, List.take_add_one, he,
        Option.toList_none, List.append_nil] using ih
    | some e =>
      rw [show Simulation.stateAt S epochOf rho hn v (i + 1) =
          (rho.step (rho.stateBefore i) e v).st.1 hn from
        congrArg (fun w => (w v).st.1 hn) (rho.stateBefore_succ he)]
      cases e with
      | tick u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          apply rho.tick_invariant Q _ v t
          · intro st d _ h; exact ha st d h
          · intro st o hs _ h; exact hr st o hs h
          · exact ih
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
      | deliver u o t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          apply rho.deliver_invariant Q _ v o t
          · intro st d _ h; exact ha st d h
          · intro st o hs _ h; exact hr st o hs h
          · exact (visit_voteIO _ _ _ o).trans ih
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih
      | restart u t =>
        by_cases huv : u = v
        · subst u
          simp only [Model.Run.step, Function.update_self]
          dsimp only [protoOf, compiled, compile, withMempool,
            Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
            Goldilocks.NodeAsChainShape.familyOps]
          dsimp only [AsChainShape.nodeOps, NodeAsChainShape.restore, AsChainShape.adapter]
          change (Simulation.stateAt S epochOf rho hn v i).envelope.voteIO = rho.voteIO v
          exact ih
        · simpa only [Model.Run.step, Function.update_of_ne (Ne.symm huv)] using ih

omit [DecidableEq V] in
theorem actCuts_not_message
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn)))
    (m : AC.Vote (Fintype.card V))
    (hl : Cut.ac l ∈ Simulation.actCuts S epochOf hn st d) : l.call ≠ .message m := by
  cases d with
  | act s k => rw [Simulation.actCuts_act] at hl; cases hl
  | propose s hs =>
    rw [Simulation.actCuts_propose] at hl
    exact proposalCuts_not_message _ l m hl
  | pollPropose t =>
    rw [Simulation.actCuts_pollPropose] at hl
    exact tickCuts_not_message _ l m hl
  | poll t =>
    rw [Simulation.actCuts_poll] at hl
    exact pollCuts_not_message _ _ l m hl

omit [DecidableEq V] in
theorem releaseCuts_not_message (k : Model.Key (Model.pubOf E))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (cs : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn)))
    (m : AC.Vote (Fintype.card V))
    (hl : Cut.ac l ∈ Simulation.releaseCuts S epochOf rho hn k nd cs) :
    l.call ≠ .message m := by
  induction cs generalizing nd with
  | nil => rw [Simulation.releaseCuts_nil] at hl; cases hl
  | cons c cs ih =>
    rw [Simulation.releaseCuts_cons] at hl
    split at hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact recordOwnCuts_not_message _ c _ l m hl
      · exact ih _ hl
    · exact ih nd hl

omit [DecidableEq V] in
theorem dutyCuts_not_message (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn)))
    (m : AC.Vote (Fintype.card V))
    (hl : Cut.ac l ∈ Simulation.dutyCuts S epochOf rho hn v nd d) :
    l.call ≠ .message m := by
  classical
  rw [Simulation.dutyCuts_eq] at hl
  split at hl
  · dsimp only at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact actCuts_not_message S epochOf hn nd.st d l m hl
    · exact releaseCuts_not_message S epochOf rho hn _ _ _ l m hl
  · cases hl

omit [DecidableEq V] in
theorem dutiesCuts_not_message (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn)))
    (m : AC.Vote (Fintype.card V))
    (hl : Cut.ac l ∈ Simulation.dutiesCuts S epochOf rho hn v nd ds) :
    l.call ≠ .message m := by
  induction ds generalizing nd with
  | nil => rw [Simulation.dutiesCuts_nil] at hl; cases hl
  | cons d ds ih =>
    rw [Simulation.dutiesCuts_cons] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact dutyCuts_not_message S epochOf rho hn v nd d l m hl
    · exact ih _ hl

omit [DecidableEq V] in
theorem dutiesGossipCuts_not_message (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn)))
    (m : AC.Vote (Fintype.card V))
    (hl : Cut.ac l ∈ Simulation.dutiesGossipCuts S epochOf rho hn v t nd ds) :
    l.call ≠ .message m := by
  rw [Simulation.dutiesGossipCuts_eq] at hl
  dsimp only at hl
  rcases List.mem_append.mp hl with hl | hl
  · exact dutiesCuts_not_message S epochOf rho hn v nd ds l m hl
  · exact releaseCuts_not_message S epochOf rho hn _ _ _ l m hl

omit [DecidableEq V] in
theorem engineTickCuts_not_message (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn)))
    (m : AC.Vote (Fintype.card V))
    (hl : Cut.ac l ∈ Simulation.engineTickCuts S epochOf rho hn v t nd) :
    l.call ≠ .message m := by
  classical
  rw [Simulation.engineTickCuts_eq] at hl
  split at hl
  · exact dutiesGossipCuts_not_message S epochOf rho hn v t _ _ l m hl
  · cases hl

omit [DecidableEq V] in
/-- Delivery duties and their own publications add no received messages, so
the checked recursive receipt is the only possible source. -/
theorem engineDeliveryCuts_message_verified (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn)))
    (m : AC.Vote (Fintype.card V))
    (hl : Cut.ac l ∈ Simulation.engineDeliveryCuts S epochOf rho hn v t nd o)
    (hm : l.call = .message m) :
    ∃ w ∈ o.parts, ∃ data token,
      decodeVote (Fintype.card V) data = some m ∧
      (nd.st.1 hn).envelope.voteIO.check m.val (S.vote.voteRole m.slot) data token = true ∧
      w = voteObj m token := by
  rw [Simulation.engineDeliveryCuts_eq] at hl
  rcases List.mem_append.mp hl with hl | hl
  · exact visitCuts_message_verified _ _ _ o l m hl hm
  · exact False.elim (dutiesGossipCuts_not_message S epochOf rho hn v t _ _ l m hl hm)

/-- A message cut at an engine event is authenticated by an object carried by
that event's actual receipt, not by an unrelated held object. -/
theorem timedCutsAt_message_verified (i j : Nat)
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object)
    (he : rho.events[i]? = some e) (t : Time)
    (l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn)))
    (m : AC.Vote (Fintype.card V))
    (hl : (Simulation.timedCutsAt S epochOf rho hn e.node i)[j]? = some (t, .ac l))
    (hm : l.call = .message m) :
    ∃ o receiptTime, e = .deliver e.node o receiptTime ∧
      ∃ w ∈ o.parts, ∃ data token,
        decodeVote (Fintype.card V) data = some m ∧
        (Simulation.stateAt S epochOf rho hn e.node i).envelope.voteIO.check
          m.val (S.vote.voteRole m.slot) data token = true ∧ w = voteObj m token := by
  have hmem := List.mem_of_getElem? hl
  cases e with
  | tick v et =>
    simp only [Model.Event.node] at hmem
    rw [Simulation.timedCutsAt_tick S epochOf rho hn v i et he] at hmem
    obtain ⟨c, hc, heq⟩ := List.mem_map.mp hmem
    cases heq
    exact False.elim (engineTickCuts_not_message S epochOf rho hn v t _ l m hc hm)
  | restart v et =>
    simp only [Model.Event.node] at hmem
    rw [Simulation.timedCutsAt_restart S epochOf rho hn v i et he] at hmem
    obtain ⟨c, hc, heq⟩ := List.mem_map.mp hmem
    cases heq
    exact False.elim (restartCuts_not_message _ _ _ l m hc hm)
  | deliver v o et =>
    simp only [Model.Event.node] at hmem ⊢
    rw [Simulation.timedCutsAt_deliver S epochOf rho hn v i et o he] at hmem
    obtain ⟨c, hc, heq⟩ := List.mem_map.mp hmem
    cases heq
    refine ⟨o, et, rfl, ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact visitCuts_message_verified _ _ _ o l m hc hm
    · exact False.elim (dutiesGossipCuts_not_message S epochOf rho hn v et _ _ l m hc hm)

/-- Flattening retains the delivery event, its receiver, and its recursively
carried checked vote at every native message call. -/
theorem nativeACTrace_message_verified (y : Fin (Fintype.card V)) (k : Nat)
    (l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn)))
    (m : AC.Vote (Fintype.card V))
    (hc : (Simulation.nativeACTrace S epochOf rho hn).CallAt y k l)
    (hm : l.call = .message m) :
    ∃ i j v o receiptTime,
      rho.events[i]? = some (.deliver v o receiptTime) ∧
      k = Simulation.nativeCutMap S epochOf rho hn i + j ∧ y = rho.ownKey v ∧
      ∃ w ∈ o.parts, ∃ data token,
        decodeVote (Fintype.card V) data = some m ∧
        (Simulation.stateAt S epochOf rho hn v i).envelope.voteIO.check
          m.val (S.vote.voteRole m.slot) data token = true ∧ w = voteObj m token := by
  have hl := (Simulation.nativeACTrace_label_some_iff S epochOf rho hn k l).mp hc.2
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := Simulation.nativeTrace_origin S epochOf rho hn hl
  obtain ⟨o, receiptTime, hd, hw⟩ :=
    timedCutsAt_message_verified S epochOf rho hn i j e he _ l m hg hm
  have hy : y = rho.ownKey e.node := by
    have hn' := hc.1
    rw [Simulation.nativeACTrace_node_eq] at hn'
    exact hn'.symm.trans hnode
  cases e <;> cases hd
  exact ⟨i, j, _, o, receiptTime, he, hk, hy, hw⟩

/-- An honest received vote was actually released by its signer before this
receipt. The release event ends no later than the receiving flattened cut. -/
theorem nativeACTrace_message_released (hv : rho.ExecutionValid)
    (y : Fin (Fintype.card V)) (k : Nat)
    (l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn)))
    (m : AC.Vote (Fintype.card V))
    (hc : (Simulation.nativeACTrace S epochOf rho hn).CallAt y k l)
    (hm : l.call = .message m)
    (hh : rho.key m.val ∉ rho.faultyAt ((Simulation.nativeACTrace S epochOf rho hn).time k)) :
    ∃ j t token, rho.SendsAt (rho.key m.val) j t ∧
      voteObj m token ∈ rho.releasesAt j ∧
      Simulation.nativeCutMap S epochOf rho hn (j + 1) ≤ k := by
  have hl := (Simulation.nativeACTrace_label_some_iff S epochOf rho hn k l).mp hc.2
  obtain ⟨i, p, e, he, hg, hk, _⟩ := Simulation.nativeTrace_origin S epochOf rho hn hl
  have ht := Simulation.timedCutsAt_clock S epochOf rho hn hv he rfl
    (List.mem_of_getElem? hg)
  obtain ⟨o, receiptTime, hd, w, hw, data, token, _, _, hobj⟩ :=
    timedCutsAt_message_verified S epochOf rho hn i p e he _ l m hg hm
  cases e <;> cases hd
  have hhon : rho.key m.val ∉ rho.faultyAt receiptTime := by
    rw [Simulation.nativeACTrace_time_eq] at hh
    change (Simulation.nativeTrace S epochOf rho hn).time k = receiptTime at ht
    rwa [ht] at hh
  have hsign : rho.signerOf w = some (rho.key m.val) := by
    rw [hobj]
    rfl
  obtain ⟨j, t, hj, hs, hr⟩ := hv.unforgeable i _ o receiptTime he w hw _ hsign hhon
  refine ⟨j, t, token, hs, hobj ▸ hr, ?_⟩
  have hle := Simulation.nativeCutMap_mono S epochOf rho hn (show j + 1 ≤ i by omega)
  omega

/-- Honest received messages have an earlier emission by their claimed signer
in the actual native trace, including delayed releases from durable queues. -/
theorem nativeACTrace_message_vote (hv : rho.ExecutionValid)
    (y : Fin (Fintype.card V)) (k : Nat)
    (l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn)))
    (m : AC.Vote (Fintype.card V))
    (hc : (Simulation.nativeACTrace S epochOf rho hn).CallAt y k l)
    (hm : l.call = .message m)
    (hh : rho.key m.val ∉ rho.faultyAt ((Simulation.nativeACTrace S epochOf rho hn).time k)) :
    ∃ j < k, ∃ em,
      AC.VoteAt (Simulation.nativeACTrace S epochOf rho hn) m.val j em ∧ em.msg = m := by
  obtain ⟨i, t, token, hs, hr, hle⟩ :=
    nativeACTrace_message_released S epochOf rho hn hv y k l m hc hm hh
  obtain ⟨j, hj, em, he, hm⟩ := released_vote_before S epochOf rho hn hs m token hr
  have hkey : rho.ownKey (rho.key m.val) = m.val := rho.key.symm_apply_apply m.val
  rw [hkey] at he
  exact ⟨j, lt_of_lt_of_le hj hle, em, he, hm⟩

/-- Received votes belong to the actual selected committee, including when
the signer is faulty. Credential membership does not require signer honesty. -/
theorem nativeACTrace_message_member (hv : rho.ExecutionValid)
    (y : Fin (Fintype.card V)) (k : Nat)
    (l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn)))
    (m : AC.Vote (Fintype.card V))
    (hc : (Simulation.nativeACTrace S epochOf rho hn).CallAt y k l)
    (hm : l.call = .message m) : m.val ∈ (voteK S epochOf rho).committee m.slot := by
  obtain ⟨i, _, v, _, _, _, _, _, _, _, data, token, _, hcheck, _⟩ :=
    nativeACTrace_message_verified S epochOf rho hn y k l m hc hm
  rw [engine_voteIO] at hcheck
  have hmem := ((hv.credentials.1.2 m.val (S.vote.voteRole m.slot) data token).mp hcheck).2.1
  rw [((voteK S epochOf rho).bindsSel_iff rho S.vote.voteRole).mp
    (voteK_bindsSel S epochOf rho) m.slot m.val]
  exact hmem

/-- Pool provenance at the actual flattened indices: a vote was received or
emitted by this reader at an earlier cut. Blocks introduce no pool votes and
restarts erase the pools. No honest-object or FG execution premise is needed. -/
theorem nativeACTrace_pool_source (y : Fin (Fintype.card V)) (i s : Nat)
    (v : AC.Vote (Fintype.card V))
    (hv : v ∈ ((Simulation.nativeACTrace S epochOf rho hn).state y i).pool s) :
    ∃ k < i, ∃ l, (Simulation.nativeACTrace S epochOf rho hn).CallAt y k l ∧
      (l.call = .message v ∨ ∃ e ∈ l.emits, e.msg = v) := by
  induction i with
  | zero =>
    change v ∈ ((Simulation.nativeACTrace S epochOf rho hn).init y).pool s at hv
    rw [nativeACTrace_init_pool] at hv
    cases hv
  | succ i ih =>
    by_cases hc : ∃ l, (Simulation.nativeACTrace S epochOf rho hn).CallAt y i l
    · obtain ⟨l, hc⟩ := hc
      rw [Trace.state_succ_of_call _ hc] at hv
      have he := Simulation.nativeACTrace_exec S epochOf rho hn hc.2
      rw [hc.1] at he
      have hs := AC.step_pool_cap y
        ((Simulation.nativeACTrace S epochOf rho hn).state y i) l.frame
        ((Simulation.nativeACTrace S epochOf rho hn).time i) l.call
        (nativeACTrace_pool_cap S epochOf rho hn y i)
      rw [he] at hs
      have hslot := (hs s).1 v hv
      by_cases hold : v ∈ ((Simulation.nativeACTrace S epochOf rho hn).state y i).pool s
      · obtain ⟨k, hk, l, hc, hsrc⟩ := ih hold
        exact ⟨k, Nat.lt_succ_of_lt hk, l, hc, hsrc⟩
      · have hnr : l.call ≠ .restart := by
          intro hr
          have hp : (Simulation.nativeACTrace S epochOf rho hn).post i =
              (AC.acRestart (S.params (Model.pubOf E) hn) y
                ((Simulation.nativeACTrace S epochOf rho hn).state y i) l.frame
                ((Simulation.nativeACTrace S epochOf rho hn).time i)).1 := by
            exact (congrArg Prod.fst (hr ▸ he)).symm
          rw [hp] at hv
          exact List.not_mem_nil hv
        have hsrc := Compose.step_pool_insertion_source y
          ((Simulation.nativeACTrace S epochOf rho hn).state y i) l.frame
          ((Simulation.nativeACTrace S epochOf rho hn).time i) l.call hnr v
          (hslot ▸ hold) (by rw [he, hslot]; exact hv)
        rw [he] at hsrc
        exact ⟨i, Nat.lt_succ_self i, l, hc, hsrc⟩
    · rw [Trace.state_succ_of_not _ (fun l h => hc ⟨l, h⟩)] at hv
      obtain ⟨k, hk, l, hc, hsrc⟩ := ih hv
      exact ⟨k, Nat.lt_succ_of_lt hk, l, hc, hsrc⟩

/-- Checked-message membership and the installed own-emission gate cover all
native pool votes, including Byzantine signers and post-history cuts. -/
theorem nativeACTrace_pool_member (hv : rho.ExecutionValid)
    (y : Fin (Fintype.card V)) (i s : Nat) (v : AC.Vote (Fintype.card V))
    (hp : v ∈ ((Simulation.nativeACTrace S epochOf rho hn).state y i).pool s) :
    v.val ∈ (voteK S epochOf rho).committee s := by
  have hs := (nativeACTrace_pool_cap S epochOf rho hn y i s).1 v hp
  obtain ⟨k, _, l, hc, hm | ⟨e, he, hev⟩⟩ :=
    nativeACTrace_pool_source S epochOf rho hn y i s v hp
  · exact hs ▸ nativeACTrace_message_member S epochOf rho hn hv y k l v hc hm
  · have hex := Simulation.nativeACTrace_exec S epochOf rho hn hc.2
    rw [hc.1] at hex
    have hsign := AC.step_emission_signer (sp := S.params (Model.pubOf E) hn)
      (FGP := List (FG.Att (Fintype.card V))) y
      ((Simulation.nativeACTrace S epochOf rho hn).state y k) l.frame
      ((Simulation.nativeACTrace S epochOf rho hn).time k) l.call
      (nativeACTrace_frame_ok S epochOf rho hn hc)
      (by rw [Simulation.nativeACTrace_time_eq];
          exact Simulation.nativeTrace_time_nonneg S epochOf rho hn hv k)
      (show e ∈ ((goldilocksNode (S.params (Model.pubOf E) hn)).step y
        ((Simulation.nativeACTrace S epochOf rho hn).state y k) l.frame
        ((Simulation.nativeACTrace S epochOf rho hn).time k) l.call).2 from
          by rw [hex]; exact he)
    have hmem := nativeACTrace_vote_member S epochOf rho hn hv hc he
    rw [← hsign, hev, hs] at hmem
    exact hmem

/-- Received honest-signature provenance extends to every stored honest vote.
Honesty is transported back to the insertion cut, not assumed permanent into
the future. The only missing source is the native message-authentication law. -/
theorem nativeACTrace_pool_vote (hv : rho.ExecutionValid)
    {H : Time → Set (Fin (Fintype.card V))} (hanti : Antitone H)
    (hm : Monotone (Simulation.nativeACTrace S epochOf rho hn).time)
    (hmsg : ∀ y i l v, y ∈ H ((Simulation.nativeACTrace S epochOf rho hn).time i) →
      (Simulation.nativeACTrace S epochOf rho hn).CallAt y i l → l.call = .message v →
      v.val ∈ H ((Simulation.nativeACTrace S epochOf rho hn).time i) →
      ∃ j < i, ∃ e, AC.VoteAt (Simulation.nativeACTrace S epochOf rho hn) v.val j e ∧ e.msg = v)
    (y : Fin (Fintype.card V)) (i s : Nat)
    (hy : y ∈ H ((Simulation.nativeACTrace S epochOf rho hn).time i))
    (v : AC.Vote (Fintype.card V))
    (hp : v ∈ ((Simulation.nativeACTrace S epochOf rho hn).state y i).pool s)
    (hval : v.val ∈ H ((Simulation.nativeACTrace S epochOf rho hn).time i)) :
    ∃ j < i, ∃ e, AC.VoteAt (Simulation.nativeACTrace S epochOf rho hn) v.val j e ∧ e.msg = v := by
  obtain ⟨k, hk, l, hc, hmessage | ⟨e, he, hev⟩⟩ :=
    nativeACTrace_pool_source S epochOf rho hn y i s v hp
  · obtain ⟨j, hj, e, he⟩ := hmsg y k l v (hanti (hm hk.le) hy) hc hmessage
      (hanti (hm hk.le) hval)
    exact ⟨j, hj.trans hk, e, he⟩
  · have hex := Simulation.nativeACTrace_exec S epochOf rho hn hc.2
    rw [hc.1] at hex
    have hsign := AC.step_emission_signer (sp := S.params (Model.pubOf E) hn)
      (FGP := List (FG.Att (Fintype.card V))) y
      ((Simulation.nativeACTrace S epochOf rho hn).state y k) l.frame
      ((Simulation.nativeACTrace S epochOf rho hn).time k) l.call
      (nativeACTrace_frame_ok S epochOf rho hn hc)
      (by rw [Simulation.nativeACTrace_time_eq];
          exact Simulation.nativeTrace_time_nonneg S epochOf rho hn hv k)
      (show e ∈ ((goldilocksNode (S.params (Model.pubOf E) hn)).step y
        ((Simulation.nativeACTrace S epochOf rho hn).state y k) l.frame
        ((Simulation.nativeACTrace S epochOf rho hn).time k) l.call).2 from
          by rw [hex]; exact he)
    have hsign' : v.val = y := hev ▸ hsign
    exact ⟨k, hk, e, hsign'.symm ▸ ⟨l, hc, he⟩, hev⟩

end Consensus.Goldilocks.Dynasty
end
