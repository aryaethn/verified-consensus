module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLean.Lemmas.Model.Objects

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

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
      io.check v.val (binding.voteRole v.slot) data token = true := by
  obtain ⟨w, hw, hd⟩ := visitCuts_message_origin io hs st o l v hl hv
  have hm : decodeVoteObj sp io w = some v := by
    unfold Goldilocks.NodeAsChainShape.canonEvent at hd
    split at hd <;> cases hd
    assumption
  obtain ⟨data, token, hd, hc⟩ := Goldilocks.Simulation.decodeVoteObj_verified io hm
  exact ⟨w, hw, data, token, hd, hc⟩

end Receipt

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Pool provenance at the actual flattened indices: a vote was received or
emitted by this reader at an earlier cut. Blocks introduce no pool votes and
restarts erase the pools. No honest-object or FG execution premise is needed. -/
theorem nativeACTrace_pool_source (y : Fin (Fintype.card V)) (i s : Nat)
    (v : AC.Vote (Fintype.card V))
    (hv : v ∈ ((Simulation.nativeACTrace S P rho hn).state y i).pool s) :
    ∃ k < i, ∃ l, (Simulation.nativeACTrace S P rho hn).CallAt y k l ∧
      (l.call = .message v ∨ ∃ e ∈ l.emits, e.msg = v) := by
  induction i with
  | zero =>
    change v ∈ ((Simulation.nativeACTrace S P rho hn).init y).pool s at hv
    rw [nativeACTrace_init_pool] at hv
    cases hv
  | succ i ih =>
    by_cases hc : ∃ l, (Simulation.nativeACTrace S P rho hn).CallAt y i l
    · obtain ⟨l, hc⟩ := hc
      rw [Trace.state_succ_of_call _ hc] at hv
      have he := Simulation.nativeACTrace_exec S P rho hn hc.2
      rw [hc.1] at he
      have hs := AC.step_pool_cap y
        ((Simulation.nativeACTrace S P rho hn).state y i) l.frame
        ((Simulation.nativeACTrace S P rho hn).time i) l.call
        (nativeACTrace_pool_cap S P rho hn y i)
      rw [he] at hs
      have hslot := (hs s).1 v hv
      by_cases hold : v ∈ ((Simulation.nativeACTrace S P rho hn).state y i).pool s
      · obtain ⟨k, hk, l, hc, hsrc⟩ := ih hold
        exact ⟨k, Nat.lt_succ_of_lt hk, l, hc, hsrc⟩
      · have hnr : l.call ≠ .restart := by
          intro hr
          have hp : (Simulation.nativeACTrace S P rho hn).post i =
              (AC.acRestart (S.params (Model.pubOf E) hn) y
                ((Simulation.nativeACTrace S P rho hn).state y i) l.frame
                ((Simulation.nativeACTrace S P rho hn).time i)).1 := by
            exact (congrArg Prod.fst (hr ▸ he)).symm
          rw [hp] at hv
          exact List.not_mem_nil hv
        have hsrc := Compose.step_pool_insertion_source y
          ((Simulation.nativeACTrace S P rho hn).state y i) l.frame
          ((Simulation.nativeACTrace S P rho hn).time i) l.call hnr v
          (hslot ▸ hold) (by rw [he, hslot]; exact hv)
        rw [he] at hsrc
        exact ⟨i, Nat.lt_succ_self i, l, hc, hsrc⟩
    · rw [Trace.state_succ_of_not _ (fun l h => hc ⟨l, h⟩)] at hv
      obtain ⟨k, hk, l, hc, hsrc⟩ := ih hv
      exact ⟨k, Nat.lt_succ_of_lt hk, l, hc, hsrc⟩

/-- Checked-message membership and the installed own-emission gate cover all
native pool votes, including Byzantine signers and post-history cuts. -/
theorem nativeACTrace_pool_member (hv : rho.ExecutionValid)
    (hmsg : ∀ y i l v, (Simulation.nativeACTrace S P rho hn).CallAt y i l →
      l.call = .message v → v.val ∈ (voteK S P rho).committee v.slot)
    (y : Fin (Fintype.card V)) (i s : Nat) (v : AC.Vote (Fintype.card V))
    (hp : v ∈ ((Simulation.nativeACTrace S P rho hn).state y i).pool s) :
    v.val ∈ (voteK S P rho).committee s := by
  have hs := (nativeACTrace_pool_cap S P rho hn y i s).1 v hp
  obtain ⟨k, _, l, hc, hm | ⟨e, he, hev⟩⟩ :=
    nativeACTrace_pool_source S P rho hn y i s v hp
  · exact hs ▸ hmsg y k l v hc hm
  · have hex := Simulation.nativeACTrace_exec S P rho hn hc.2
    rw [hc.1] at hex
    have hsign := AC.step_emission_signer (sp := S.params (Model.pubOf E) hn)
      (FGP := List (FG.Att (Fintype.card V))) y
      ((Simulation.nativeACTrace S P rho hn).state y k) l.frame
      ((Simulation.nativeACTrace S P rho hn).time k) l.call
      (nativeACTrace_frame_ok S P rho hn hc)
      (by rw [Simulation.nativeACTrace_time_eq];
          exact Simulation.nativeTrace_time_nonneg S P rho hn hv k)
      (show e ∈ ((goldilocksNode (S.params (Model.pubOf E) hn)).step y
        ((Simulation.nativeACTrace S P rho hn).state y k) l.frame
        ((Simulation.nativeACTrace S P rho hn).time k) l.call).2 from
          by rw [hex]; exact he)
    have hmem := nativeACTrace_vote_member S P rho hn hv hc he
    rw [← hsign, hev, hs] at hmem
    exact hmem

/-- Received honest-signature provenance extends to every stored honest vote.
Honesty is transported back to the insertion cut, not assumed permanent into
the future. The only missing source is the native message-authentication law. -/
theorem nativeACTrace_pool_vote (hv : rho.ExecutionValid)
    {H : Time → Set (Fin (Fintype.card V))} (hanti : Antitone H)
    (hm : Monotone (Simulation.nativeACTrace S P rho hn).time)
    (hmsg : ∀ y i l v, y ∈ H ((Simulation.nativeACTrace S P rho hn).time i) →
      (Simulation.nativeACTrace S P rho hn).CallAt y i l → l.call = .message v →
      v.val ∈ H ((Simulation.nativeACTrace S P rho hn).time i) →
      ∃ j < i, ∃ e, AC.VoteAt (Simulation.nativeACTrace S P rho hn) v.val j e ∧ e.msg = v)
    (y : Fin (Fintype.card V)) (i s : Nat)
    (hy : y ∈ H ((Simulation.nativeACTrace S P rho hn).time i))
    (v : AC.Vote (Fintype.card V))
    (hp : v ∈ ((Simulation.nativeACTrace S P rho hn).state y i).pool s)
    (hval : v.val ∈ H ((Simulation.nativeACTrace S P rho hn).time i)) :
    ∃ j < i, ∃ e, AC.VoteAt (Simulation.nativeACTrace S P rho hn) v.val j e ∧ e.msg = v := by
  obtain ⟨k, hk, l, hc, hmessage | ⟨e, he, hev⟩⟩ :=
    nativeACTrace_pool_source S P rho hn y i s v hp
  · obtain ⟨j, hj, e, he⟩ := hmsg y k l v (hanti (hm hk.le) hy) hc hmessage
      (hanti (hm hk.le) hval)
    exact ⟨j, hj.trans hk, e, he⟩
  · have hex := Simulation.nativeACTrace_exec S P rho hn hc.2
    rw [hc.1] at hex
    have hsign := AC.step_emission_signer (sp := S.params (Model.pubOf E) hn)
      (FGP := List (FG.Att (Fintype.card V))) y
      ((Simulation.nativeACTrace S P rho hn).state y k) l.frame
      ((Simulation.nativeACTrace S P rho hn).time k) l.call
      (nativeACTrace_frame_ok S P rho hn hc)
      (by rw [Simulation.nativeACTrace_time_eq];
          exact Simulation.nativeTrace_time_nonneg S P rho hn hv k)
      (show e ∈ ((goldilocksNode (S.params (Model.pubOf E) hn)).step y
        ((Simulation.nativeACTrace S P rho hn).state y k) l.frame
        ((Simulation.nativeACTrace S P rho hn).time k) l.call).2 from
          by rw [hex]; exact he)
    have hsign' : v.val = y := hev ▸ hsign
    exact ⟨k, hk, e, hsign'.symm ▸ ⟨l, hc, he⟩, hev⟩

end Consensus.Goldilocks.Dynasty
end
