module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.VoteQueueStamp
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Envelope
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLaw
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSourceRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACEmissionRelease
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions

public section

/-! # Checked carriers for native message service

The native traversal retains the verifier's evidence for the very carrier it
queues. Only envelope application is shared with the stock traversal.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} (S : Setup)

private theorem queuedChecked_apply (st : AsChainShape.State sp R S.vote) origin
    (r : NodeState (goldilocksNode sp) R × List (Cut (goldilocksNode sp)))
    (h : Goldilocks.Simulation.QueuedChecked S st.envelope)
    (hown : Goldilocks.Simulation.OwnChecks S st.envelope)
    (hcuts : ∀ l, Cut.ac l ∈ r.2 → ∀ e ∈ l.emits, e.msg.val = st.envelope.self)
    (horig : ∀ (w : Wire sp.n S.vote) (v : AC.Vote sp.n), origin = some w →
      (∃ l, Cut.ac l ∈ r.2 ∧ l.call = .message v) →
      ∃ z, w = voteObj v z ∧ st.envelope.voteIO.check v.val
        (S.vote.voteRole v.slot) (encodeVote v) z = true) :
    Goldilocks.Simulation.QueuedChecked S (AsChainShape.apply st origin r).envelope :=
  Goldilocks.Simulation.queuedChecked_apply S st.envelope origin
    (⟨r.1.fg.toStore, r.1.ac, r.1.record⟩, r.2) h hown hcuts horig

private theorem acCall_emits_val (self : Fin sp.n)
    (st : NodeState (goldilocksNode sp) R) (t : Time) c {l}
    (hc : Cut.ac l = (Node.acCall self st t c).2) :
    ∀ e ∈ l.emits, e.msg.val = self := by
  cases Cut.ac.inj hc
  exact Goldilocks.Simulation.emits_val self st.ac st.fg.toStore.toFrame t c

private theorem onBlock_emits_val (self : Fin sp.n)
    (st : NodeState (goldilocksNode sp) R) (t : Time) B {l}
    (hc : Cut.ac l ∈ (Node.onBlock AsChainShape.encodeAC self st t B).2) :
    ∀ e ∈ l.emits, e.msg.val = self := by
  rcases Node.onBlock_cuts_cases AsChainShape.encodeAC self t st B with
      h | h | ⟨fg, _, _, h⟩ <;> rw [h] at hc
  · cases hc
  · cases hc with
    | tail _ h => cases h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | hc
    · cases hc
    · exact acCall_emits_val self _ t (.block B) hc

private theorem queuedChecked_processOne hs (st : AsChainShape.State sp R S.vote) o
    (h : Goldilocks.Simulation.QueuedChecked S st.envelope)
    (hown : Goldilocks.Simulation.OwnChecks S st.envelope) :
    Goldilocks.Simulation.QueuedChecked S
      (NodeAsChainShape.processOne (wireCodec sp S.vote st.envelope.voteIO)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  have relay (st : Goldilocks.AsChainShape.State sp S.vote) (c : Prop) [Decidable c]
      (h : Goldilocks.Simulation.QueuedChecked S st) :
      Goldilocks.Simulation.QueuedChecked S (relayIf st c o) := by
    rw [Goldilocks.Simulation.queuedChecked_iff] at h ⊢
    unfold relayIf
    split <;> exact h
  unfold NodeAsChainShape.processOne
  split
  · dsimp only [AsChainShape.adapter]
    apply relay
    exact queuedChecked_apply S st none _ h hown
      (fun l hl => onBlock_emits_val _ _ _ _ hl) (fun _ _ he => by cases he)
  · rename_i m he
    apply queuedChecked_apply S st (some o) _ h hown
    · intro l hl
      simp only [Node.onMessage, Node.acCall, List.mem_singleton] at hl
      cases Cut.ac.inj hl
      exact Goldilocks.Simulation.emits_val _ _ _ _ _
    · rintro w v hw ⟨l, hl, hc⟩
      cases Option.some.inj hw
      simp only [Node.onMessage, Node.acCall, List.mem_singleton] at hl
      cases Cut.ac.inj hl
      cases hc
      have he' : canonEvent sp st.envelope.voteIO hs o = some (.message m) := he
      rcases Goldilocks.Simulation.canonEvent_eq_some he' with
        ⟨B, hB, _⟩ | ⟨v', z, hv, ho, hck⟩ | ⟨a, ha, _⟩
      · cases hB
      · cases hv
        exact ⟨z, ho, hck⟩
      · cases ha
  · dsimp only [AsChainShape.adapter]
    apply relay
    apply queuedChecked_apply S st none _ h hown
    · intro l hl
      simp [Node.onAttestation] at hl
    · intro _ _ he
      cases he
  · exact h

private theorem ownChecks_of_fields {st st' : Goldilocks.AsChainShape.State sp S.vote}
    (h : Goldilocks.Simulation.OwnChecks S st)
    (hio : st'.voteIO = st.voteIO) (hself : st'.self = st.self) :
    Goldilocks.Simulation.OwnChecks S st' := by
  rw [Goldilocks.Simulation.ownChecks_iff] at h ⊢
  intro m z hm hz
  rw [hio] at hz ⊢
  exact h m z (hm.trans hself) hz

mutual
private theorem queuedChecked_visit hs (st : AsChainShape.State sp R S.vote) o
    (h : Goldilocks.Simulation.QueuedChecked S st.envelope)
    (hown : Goldilocks.Simulation.OwnChecks S st.envelope) :
    Goldilocks.Simulation.QueuedChecked S
      (NodeAsChainShape.visit (wireCodec sp S.vote st.envelope.voteIO)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact queuedChecked_processOne S hs st _ h hown
    · let next := NodeAsChainShape.processOne (wireCodec sp S.vote st.envelope.voteIO)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st (.mk a m cs)
      have hio : next.envelope.voteIO = st.envelope.voteIO :=
        processOne_voteIO st.envelope.voteIO hs st _
      have hs' := congrArg Prod.fst
        (processOne_identity st.envelope.voteIO hs st (.mk a m cs))
      have hn := queuedChecked_visitList hs next cs
        (queuedChecked_processOne S hs st _ h hown)
        (ownChecks_of_fields S hown hio hs')
      simpa only [hio] using hn

private theorem queuedChecked_visitList hs (st : AsChainShape.State sp R S.vote) os
    (h : Goldilocks.Simulation.QueuedChecked S st.envelope)
    (hown : Goldilocks.Simulation.OwnChecks S st.envelope) :
    Goldilocks.Simulation.QueuedChecked S
      (NodeAsChainShape.visitList (wireCodec sp S.vote st.envelope.voteIO)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    have hn := queuedChecked_visitList hs _ os (queuedChecked_visit hs st o h hown)
      (ownChecks_of_fields S hown (visit_voteIO _ _ _ _)
        (congrArg Prod.fst (visit_identity _ _ _ _)))
    simpa only [visit_voteIO] using hn
end

open Shape
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Every carrier queued by a native delivery contains the same token that
the installed verifier accepts, not an unrelated existential token. -/
theorem delivery_voteForward_checked (hv : rho.ExecutionValid) (v : V) (i : Nat)
    (o : Wire (Fintype.card V) S.vote) :
    ∀ q ∈ (AsChainShape.process (stateAt S epochOf rho hn v i) o
      (Model.digests rho.hash o)).envelope.voteForwards,
      ∃ z, q.2.2 = voteObj q.2.1 z ∧
        rho.verify (q.2.1.val, S.vote.voteRole q.2.1.slot, encodeVote q.2.1) z = true := by
  have hown : Goldilocks.Simulation.OwnChecks S (stateAt S epochOf rho hn v i).envelope := by
    rw [Goldilocks.Simulation.ownChecks_iff]
    intro m z hm hz
    rw [stateAt_voteIO] at hz ⊢
    rw [hm, self_eq_ownKey S epochOf rho hn v i]
    apply rho.voteIO_own_check hv.credentials.1 hz
    change (Goldilocks.AsChainShape.decodeVote _ (encodeVote m)).map _ = _
    rw [Goldilocks.Simulation.decodeVote_encodeVote, ← self_eq_ownKey S epochOf rho hn v i, ← hm]
    rfl
  have h := queuedChecked_visit S (Model.digests rho.hash o) (stateAt S epochOf rho hn v i) o
    ((Goldilocks.Simulation.queuedChecked_iff S _).mpr (by
      intro q hq
      rw [stateAt_voteForwards_empty S epochOf rho hn hv v i] at hq
      cases hq)) hown
  intro q hq
  obtain ⟨z, hz, hc⟩ := (Goldilocks.Simulation.queuedChecked_iff S _).mp h q hq
  refine ⟨z, hz, ?_⟩
  rw (config := { transparency := .default }) [visit_voteIO, stateAt_voteIO] at hc
  exact hc

end Consensus.Goldilocks.Dynasty.Simulation
