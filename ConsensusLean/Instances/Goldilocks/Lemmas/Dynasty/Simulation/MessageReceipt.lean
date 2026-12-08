module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierIndex
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDelivery
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Receipt dispatch always records a decoded AC message, even when it was
already held and the AC state itself does not change. -/
theorem visitCuts_message (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) (m : AC.Vote sp.n)
    (hd : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o =
      some (.message m)) :
    ∃ l, .ac l ∈ visitCuts io hs st o ∧ l.call = .message m := by
  have hm : ∃ l, .ac l ∈ processOneCuts io hs st o ∧ l.call = .message m := by
    rw [processOneCuts_message io hs st o m hd]
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  obtain ⟨l, hl, he⟩ := hm
  refine ⟨l, ?_, he⟩
  cases o with
  | mk a msg cs =>
    rw [visitCuts_mk]
    dsimp only
    classical
    split
    · exact hl
    · exact List.mem_append_left _ hl

/-- A vote-forward envelope cannot refuse its carried vote. Authentication is
checked by the recipient's actual vote verifier, not by the envelope signer. -/
theorem visitCuts_voteForward_message (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (x : Fin sp.n) (t : Time)
    (m : AC.Vote sp.n) (z : Nat)
    (hc : io.check m.val (binding.voteRole m.slot) (encodeVote m) z = true) :
    ∃ l, .ac l ∈ visitCuts io hs st
      (.mk (.signed x .poll) (.data (.voteForward t (encodeVote m)))
        [voteObj m z]) ∧ l.call = .message m := by
  classical
  have hd : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs
      (.mk (.signed x .poll) (.data (.voteForward t (encodeVote m)))
        [voteObj m z]) = none := by
    change canonEvent sp io hs _ = none
    cases hp : binding.participationKind <;>
      simp [canonEvent_eq, decodeBlock_eq, decodeVoteObj, decodeAttObj, presented]
  have hr : ¬ NodeAsChainShape.Refuses (wireCodec sp binding io)
      (AsChainShape.adapter (R := R) (fun _ _ => true) (fun _ _ => true)) hs st
      (.mk (.signed x .poll) (.data (.voteForward t (encodeVote m)))
        [voteObj m z]) := by
    rintro ⟨h, -⟩
    exact h
  rw [visitCuts_mk]
  dsimp only
  rw [ite_eq_right hr, processOneCuts_none io hs st _ hd]
  simp only [List.nil_append, visitListCuts_cons, visitListCuts_nil, List.append_nil]
  exact visitCuts_message io hs _ _ m (by
    change canonEvent sp io hs (voteObj m z) = some (.message m)
    rw [Goldilocks.Simulation.canonEvent_voteObj, hc, ite_eq_left rfl])

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Any message cut in a recursive receipt supplies an indexed processing call
inside that delivery event, retaining the actual receipt clock. -/
theorem received_message_cut_processAt {v : V} {i : Nat}
    {o : Wire (Fintype.card V) S.vote} {t : Time}
    (he : rho.events[i]? = some (.deliver v o t)) {m : AC.Vote (Fintype.card V)}
    (hm : ∃ l, .ac l ∈ visitCuts (stateAt S epochOf rho hn v i).envelope.voteIO
      (Model.digests rho.hash o) (stateAt S epochOf rho hn v i) o ∧ l.call = .message m) :
    ∃ k, nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (nativeACTrace S epochOf rho hn).ProcessAt (rho.ownKey v) k m ∧
      (nativeACTrace S epochOf rho hn).time k = (stateAt S epochOf rho hn v i).envelope.now := by
  obtain ⟨l, hl, hcall⟩ := hm
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hl
  have hc : (timedCutsAt S epochOf rho hn v i)[j]? =
      some ((stateAt S epochOf rho hn v i).envelope.now, .ac l) := by
    rw [timedCutsAt_deliver S epochOf rho hn v i t o he]
    simp only [List.getElem?_map]
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1, hj]
    rfl
  have ht := nativeTrace_at S epochOf rho hn he hc
  refine ⟨nativeCutMap S epochOf rho hn i + j, Nat.le_add_right _ _, ?_, ?_, ?_⟩
  · rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he]
    simp only [Model.Event.node]
    have := (List.getElem?_eq_some_iff.mp hc).1
    omega
  · exact ⟨l, (nativeACTrace_callAt S epochOf rho hn _ _ _).mpr ⟨ht.1, ht.2.2.2.2.1⟩,
      Or.inl hcall⟩
  · rw [nativeACTrace_time_eq]
    exact ht.2.1

/-- A real native message receipt supplies an indexed processing call in that
same delivery event, with the exact retained clock. -/
theorem received_message_processAt {v : V} {i : Nat}
    {o : Wire (Fintype.card V) S.vote} {t : Time}
    (he : rho.events[i]? = some (.deliver v o t)) {m : AC.Vote (Fintype.card V)}
    (hd : Goldilocks.NodeAsChainShape.canonEvent
      (wireCodec (S.params (pubOf E) hn) S.vote (stateAt S epochOf rho hn v i).envelope.voteIO)
      (Model.digests rho.hash o) o = some (.message m)) :
    ∃ k, nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (nativeACTrace S epochOf rho hn).ProcessAt (rho.ownKey v) k m ∧
      (nativeACTrace S epochOf rho hn).time k = (stateAt S epochOf rho hn v i).envelope.now :=
  received_message_cut_processAt S epochOf rho hn he
    (visitCuts_message _ _ _ _ _ hd)

/-- Canonical forwarded votes reach the native AC trace in the delivery that
unpacks them, including votes already present in the receiver's pool. -/
theorem received_voteForward_processAt {v : V} {i : Nat}
    {x : Fin (Fintype.card V)} {u t : Time} {m : AC.Vote (Fintype.card V)} {z : Nat}
    (he : rho.events[i]? = some (.deliver v
      (.mk (.signed x .poll) (.data (.voteForward u (encodeVote m))) [voteObj m z]) t))
    (hc : (stateAt S epochOf rho hn v i).envelope.voteIO.check m.val
      (S.vote.voteRole m.slot) (encodeVote m) z = true) :
    ∃ k, nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (nativeACTrace S epochOf rho hn).ProcessAt (rho.ownKey v) k m ∧
      (nativeACTrace S epochOf rho hn).time k = (stateAt S epochOf rho hn v i).envelope.now :=
  received_message_cut_processAt S epochOf rho hn he
    (visitCuts_voteForward_message (sp := S.params (pubOf E) hn) _ _ _ x u m z hc)

end Consensus.Goldilocks.Dynasty.Simulation

end
