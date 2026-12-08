module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedPool
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Publication
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ProposalRelease
import ConsensusLean.Lemmas.Model.Candidates

public section

/-! # Payload validity of native receipt and own-proposal block cuts

Receipt decoding validates every payload before its block call. Own proposal
releases instead inherit validity from the actual native AC pool, without
assuming a local-run contract or replaying a stock FG block handler.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

theorem native_proposal_decoded_payload_valid
    (st : AsChainShape.State (S.params (pubOf E) hn)
        (canonicalRegistry (Fintype.card V) epochOf) S.vote)
    (y : Fin (Fintype.card V)) (k s : Nat)
    (ha : st.node.ac = (nativeACTrace S epochOf rho hn).state y k)
    (ht : st.envelope.now = (S.params (pubOf E) hn).toParams.slotTime s)
    (par : Blocks.ParentRef) (info : Info) (cs : List (Wire (Fintype.card V) S.vote))
    (hp : (NodeAsChainShape.propose (wireCodec (S.params (pubOf E) hn) S.vote st.envelope.voteIO)
      (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E))) st s).2 =
        some (par, info, cs))
    (atts : List (FG.Att (Fintype.card V))) (p : AC.Payload (Fintype.card V))
    (hd : decodeInfo (Fintype.card V) info = some (atts, p))
    (b : (goldilocksNode (S.params (pubOf E) hn)).Blk)
    (hs : b.slot = s) (hb : b.acPayload = p) :
    (goldilocksNode (S.params (pubOf E) hn)).validPayload b := by
  unfold NodeAsChainShape.propose at hp
  dsimp only at hp
  split at hp
  · cases hp
  · rename_i dp he
    cases hp
    dsimp only [wireCodec] at hd
    rw [Goldilocks.Simulation.decodeInfo_encodeInfo] at hd
    cases hd
    change ((goldilocksNode (S.params (pubOf E) hn)).proposal st.node.ac
      st.node.fg.toStore.toFrame st.envelope.now).2 = some (_, p) at he
    rw [ha, ht] at he
    exact nativeACTrace_proposal_payload_valid S epochOf rho hn y k s _ he hs hb

section Receipt

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

theorem canonEvent_block_payload_valid (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (o : Wire sp.n binding)
    (b : (goldilocksNode sp).Blk)
    (he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o =
      some (.block b)) : (goldilocksNode sp).validPayload b := by
  unfold Goldilocks.NodeAsChainShape.canonEvent at he
  split at he
  · rename_i b' hd
    cases he
    unfold Goldilocks.NodeAsChainShape.decodeBlock at hd
    split at hd
    · split at hd
      · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hd
        obtain ⟨⟨_, _, _, hv⟩, rfl⟩ := hd
        exact hv
      · cases hd
    · cases hd
  · cases he
  · cases he
  · cases he

theorem onBlock_ac_payload_valid (st : NodeState (goldilocksNode sp) R)
    (self : Fin sp.n) (t : Time) (b : (goldilocksNode sp).Blk)
    (hv : (goldilocksNode sp).validPayload b)
    (l : ACLabel (goldilocksNode sp))
    (hc : Cut.ac l ∈ (Node.onBlock AsChainShape.encodeAC self st t b).2)
    (c : (goldilocksNode sp).Blk) (hl : l.call = .block c) :
    (goldilocksNode sp).validPayload c := by
  rcases Node.onBlock_cuts_cases AsChainShape.encodeAC self t st b with
      he | he | ⟨fg, _, _, he⟩ <;> rw [he] at hc
  · simp at hc
  · simp at hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false,
      reduceCtorEq, false_or] at hc
    have hcall := congrArg ACLabel.call (Cut.ac.inj hc)
    change l.call = .block b at hcall
    have hbc : c = b := ACInterface.Call.block.inj (hl.symm.trans hcall)
    exact hbc ▸ hv

theorem processOneCuts_block_payload_valid (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (l : ACLabel (goldilocksNode sp))
    (hc : Cut.ac l ∈ processOneCuts io hs st o)
    (b : (goldilocksNode sp).Blk) (hl : l.call = .block b) :
    (goldilocksNode sp).validPayload b := by
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => rw [processOneCuts_none io hs st o he] at hc; simp at hc
  | some e =>
    cases e with
    | block c =>
      rw [processOneCuts_block io hs st o c he] at hc
      exact onBlock_ac_payload_valid st.node _ _ c
        (canonEvent_block_payload_valid io hs o c he) l hc b hl
    | message m =>
      rw [processOneCuts_message io hs st o m he] at hc
      simp only [Node.onMessage, List.mem_singleton] at hc
      have hcall := congrArg ACLabel.call (Cut.ac.inj hc)
      change l.call = .message m at hcall
      rw [hl] at hcall
      cases hcall
    | attestation a =>
      rw [processOneCuts_attestation io hs st o a he] at hc
      simp [Node.onAttestation] at hc
    | tick x due => rw [processOneCuts_tick io hs st o x due he] at hc; simp at hc
    | restart => rw [processOneCuts_restart io hs st o he] at hc; simp at hc

mutual
theorem visitCuts_block_payload_valid (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (l : ACLabel (goldilocksNode sp))
    (hc : Cut.ac l ∈ visitCuts io hs st o)
    (b : (goldilocksNode sp).Blk) (hl : l.call = .block b) :
    (goldilocksNode sp).validPayload b := by
  classical
  cases o with
  | mk a m cs =>
    rw [visitCuts_mk] at hc
    dsimp only at hc
    split at hc
    · exact processOneCuts_block_payload_valid io hs st _ l hc b hl
    · rcases List.mem_append.mp hc with hc | hc
      · exact processOneCuts_block_payload_valid io hs st _ l hc b hl
      · exact visitListCuts_block_payload_valid io hs _ cs l hc b hl

theorem visitListCuts_block_payload_valid (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) (l : ACLabel (goldilocksNode sp))
    (hc : Cut.ac l ∈ visitListCuts io hs st os)
    (b : (goldilocksNode sp).Blk) (hl : l.call = .block b) :
    (goldilocksNode sp).validPayload b := by
  cases os with
  | nil => rw [visitListCuts_nil] at hc; simp at hc
  | cons o os =>
    rw [visitListCuts_cons] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact visitCuts_block_payload_valid io hs st o l hc b hl
    · exact visitListCuts_block_payload_valid io hs _ os l hc b hl
end

theorem recordBlockCuts_payload_valid (st : AsChainShape.State sp R binding)
    (key : Fin sp.n) (h : Blocks.Header Info) (hs : List (Blocks.Header Info × Nat))
    (hv : ∀ atts p, decodeInfo sp.n h.info = some (atts, p) → ∀ d,
      (goldilocksNode sp).validPayload
        (Goldilocks.NodeAsChainShape.blockOf (P := sp.toParams) d h key atts p))
    (l : ACLabel (goldilocksNode sp)) (hc : Cut.ac l ∈ recordBlockCuts st key h hs)
    (b : (goldilocksNode sp).Blk) (hl : l.call = .block b) :
    (goldilocksNode sp).validPayload b := by
  rw [recordBlockCuts_eq] at hc
  split at hc
  · rename_i atts p d hd _
    exact onBlock_ac_payload_valid st.node _ _ _ (hv atts p hd d) l hc b hl
  · simp at hc

end Receipt

omit [DecidableEq V] in
theorem releaseCuts_block_origin (key : Fin (Fintype.card V))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (os : List (Wire (Fintype.card V) S.vote))
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hc : Cut.ac l ∈ releaseCuts S epochOf rho hn key nd os) :
    ∃ o ∈ os, ∃ post : AsChainShape.State (S.params (pubOf E) hn)
      (canonicalRegistry (Fintype.card V) epochOf) S.vote,
      Cut.ac l ∈ recordOwnCuts post o (Model.digests rho.hash o) := by
  induction os generalizing nd with
  | nil => rw (config := { transparency := .default }) [releaseCuts_nil] at hc; simp at hc
  | cons o os ih =>
    rw (config := { transparency := .default }) [releaseCuts_cons] at hc
    split at hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact ⟨o, List.mem_cons_self, nd.st.1 hn, hc⟩
      · obtain ⟨c, hm, post, hp⟩ := ih _ hc
        exact ⟨c, List.mem_cons_of_mem _ hm, post, hp⟩
    · obtain ⟨c, hm, post, hp⟩ := ih _ hc
      exact ⟨c, List.mem_cons_of_mem _ hm, post, hp⟩

theorem native_proposal_recordBlock_payload_valid
    (pre post : AsChainShape.State (S.params (pubOf E) hn)
      (canonicalRegistry (Fintype.card V) epochOf) S.vote)
    (y : Fin (Fintype.card V)) (k s : Nat)
    (ha : pre.node.ac = (nativeACTrace S epochOf rho hn).state y k)
    (ht : pre.envelope.now = (S.params (pubOf E) hn).toParams.slotTime s)
    (par : Blocks.ParentRef) (info : Info) (cs : List (Wire (Fintype.card V) S.vote))
    (hp : (NodeAsChainShape.propose (wireCodec (S.params (pubOf E) hn) S.vote pre.envelope.voteIO)
      (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E))) pre s).2 =
        some (par, info, cs))
    (key : Fin (Fintype.card V)) (x : Nat) (hs : List (Blocks.Header Info × Nat))
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hc : Cut.ac l ∈ recordBlockCuts post key ⟨par, s, x, info⟩ hs)
    (b : (goldilocksNode (S.params (pubOf E) hn)).Blk) (hl : l.call = .block b) :
    (goldilocksNode (S.params (pubOf E) hn)).validPayload b := by
  apply recordBlockCuts_payload_valid post key _ hs _ l hc b hl
  intro atts p hd d
  exact native_proposal_decoded_payload_valid S epochOf rho hn pre y k s ha ht par info cs hp
    atts p hd _ rfl rfl

omit [DecidableEq V] in
include hn in
theorem signedCandidate_item_duty (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (o : Wire (Fintype.card V) S.vote)
    (ho : o ∈ rho.signedCandidate v d
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st d).2)
    (key : Fin (Fintype.card V)) (s : Nat) (h : Blocks.Header Info)
    (cs : List (Wire (Fintype.card V) S.vote))
    (he : o = .mk (.signed key (.proposer s)) (.item h) cs) :
    ∃ r hr, d = .propose r hr := by
  obtain ⟨m, children, hm, _, _, heq⟩ := rho.mem_signedCandidate.mp ho
  cases d with
  | propose r hr => exact ⟨r, hr, rfl⟩
  | act s k => exact (List.not_mem_nil hm).elim
  | pollPropose t =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps] at hm
    simp only [dite_eq_left hn, Option.map_none, Option.toList_none] at hm
    exact (List.not_mem_nil hm).elim
  | poll t =>
    obtain ⟨⟨b, ch⟩, _, hm'⟩ := List.mem_map.mp hm
    injection hm' with hmsg
    have h := congrArg Model.Obj.msg (heq.symm.trans he)
    rw [← hmsg] at h
    cases h

section OwnOrigin
variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

theorem recordOwnCuts_item_origin (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat))
    (l : ACLabel (goldilocksNode sp)) (hc : Cut.ac l ∈ recordOwnCuts st o hs) :
    ∃ key s h cs, o = .mk (.signed key (.proposer s)) (.item h) cs := by
  rw [recordOwnCuts_eq] at hc
  split at hc
  · exact ⟨_, _, _, _, rfl⟩
  · simp at hc

end OwnOrigin

theorem native_proposal_release_payload_valid
    (v : V)
        (nd : Model.Node
            (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (y : Fin (Fintype.card V)) (k s : Nat) (hs : 0 < s)
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (ha : (nd.st.1 hn).node.ac = (nativeACTrace S epochOf rho hn).state y k)
    (ht : (nd.st.1 hn).envelope.now = (S.params (pubOf E) hn).toParams.slotTime s)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hc : Cut.ac l ∈ releaseCuts S epochOf rho hn (rho.ownKey v)
      ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
          (.propose s hs)).1,
        nd.seen⟩
      (rho.signedCandidate v (.propose s hs)
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            (.propose s hs)).2))
    (b : (goldilocksNode (S.params (pubOf E) hn)).Blk) (hl : l.call = .block b) :
    (goldilocksNode (S.params (pubOf E) hn)).validPayload b := by
  obtain ⟨o, ho, post, hp⟩ := releaseCuts_block_origin S epochOf rho hn _ _ _ l hc
  rw [proposal_candidates S epochOf rho hn v nd s hs hsel] at ho
  cases he : (NodeAsChainShape.propose
      (wireCodec (S.params (pubOf E) hn) S.vote (nd.st.1 hn).envelope.voteIO)
      (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E))) (nd.st.1 hn) s).2 with
  | none => rw [he] at ho; exact (List.not_mem_nil ho).elim
  | some q =>
    rcases q with ⟨par, info, cs⟩
    rw [he] at ho
    simp only [Option.map_some, Option.toList_some] at ho
    have ho' := List.mem_singleton.mp ho
    change o = _ at ho'
    cases ho'
    rw (config := { transparency := .default }) [recordOwnCuts_eq] at hp
    exact native_proposal_recordBlock_payload_valid S epochOf rho hn (nd.st.1 hn) post
      y k s ha ht par info cs he _ _ _ l hp b hl

omit [DecidableEq V] in
theorem releaseCuts_gossip_no_ac
    (key : Fin (Fintype.card V))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
        (t : Time)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn))) :
    Cut.ac l ∉ releaseCuts S epochOf rho hn key nd
      (Model.gossipCandidates
          (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) st t) := by
  intro hc
  obtain ⟨o, ho, post, hp⟩ := releaseCuts_block_origin S epochOf rho hn key nd _ l hc
  obtain ⟨k, s, h, cs, he⟩ := recordOwnCuts_item_origin post o _ l hp
  obtain ⟨mc, _, hm⟩ := Model.mem_gossipCandidates.mp ho
  have ha := congrArg Model.Obj.auth (hm.symm.trans he)
  cases ha

omit [DecidableEq V] in
theorem releaseCuts_nonproposal_no_ac
    (v : V)
        (nd : Model.Node
            (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (hd : ∀ s hs, d ≠ .propose s hs)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn))) :
    Cut.ac l ∉ releaseCuts S epochOf rho hn (rho.ownKey v)
      ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
          nd.st d).1,
          nd.seen⟩
      (rho.signedCandidate v d
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
            nd.st d).2) :=
            by
  intro hc
  obtain ⟨o, ho, post, hp⟩ := releaseCuts_block_origin S epochOf rho hn _ _ _ l hc
  obtain ⟨key, s, h, cs, he⟩ := recordOwnCuts_item_origin post o _ l hp
  obtain ⟨r, hr, h⟩ := signedCandidate_item_duty S epochOf rho hn v nd d o ho key s h cs he
  exact hd r hr h

end Consensus.Goldilocks.Dynasty.Simulation
