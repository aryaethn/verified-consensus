module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ProposalRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Only attestations are carried by a proposal. Votes need no pool inventory here. -/
def AttInventory (available : Wire sp.n binding → Prop)
    (st : Store sp.toParams (AC.Payload sp.n) R) : Prop :=
  ∀ a ∈ st.atts, available (attObj a)

theorem attInventory_iff (available : Wire sp.n binding → Prop)
    (st : Store sp.toParams (AC.Payload sp.n) R) :
    AttInventory available st ↔ ∀ a ∈ st.atts, available (attObj a) := by rfl

theorem attInventory_mono {available available' : Wire sp.n binding → Prop}
    {st : Store sp.toParams (AC.Payload sp.n) R}
    (h : AttInventory available st) (hm : ∀ o, available o → available' o) :
    AttInventory available' st := fun a ha => hm _ (h a ha)

theorem attInventory_init (available : Wire sp.n binding → Prop) (acp : AC.Payload sp.n) :
    AttInventory available (Store.init acp : Store sp.toParams (AC.Payload sp.n) R) := by
  intro a ha
  cases ha

theorem attInventory_onAttestation {available : Wire sp.n binding → Prop}
    {st : Store sp.toParams (AC.Payload sp.n) R} (h : AttInventory available st)
    (a : FG.Att sp.n) (ha : available (attObj a)) :
    AttInventory available {st with toStore := st.toStore.onAttestation a} := by
  intro b hb
  rcases (Goldilocks.Store.onAttestation_fields st.toStore a).2.2 b hb with hb | rfl
  · exact h b hb
  · exact ha

theorem attInventory_onBlock {available : Wire sp.n binding → Prop}
    {st next : Store sp.toParams (AC.Payload sp.n) R} {b : Blk sp}
    (h : AttInventory available st) (hb : ∀ a ∈ b.fgPayload, available (attObj a))
    (ha : st.onBlock AsChainShape.encodeAC b = some next) : AttInventory available next := by
  obtain ⟨pr, next, _, _, _, _, _, rfl⟩ := Store.onBlock_eq_some ha
  intro a ha
  rcases (Goldilocks.Store.addAtts_fields _ b.fgPayload).2.2 a ha with ha | ha
  · rw [(Goldilocks.Store.updateFinality_spec _ _).2.2.1] at ha
    exact h a ha
  · exact hb a ha

theorem attInventory_node_onBlock {available : Wire sp.n binding → Prop}
    (st : NodeState (goldilocksNode sp) R) self t b
    (h : AttInventory available st.fg) (hb : ∀ a ∈ b.fgPayload, available (attObj a)) :
    AttInventory available (Node.onBlock AsChainShape.encodeAC self st t b).1.fg := by
  classical
  unfold Node.onBlock
  split
  · exact h
  · split
    · exact h
    · exact attInventory_onBlock h hb ‹_›

/-- A locally admitted attestation has either already been seen or is queued for publication. -/
def AttAvailable (seen : List (Wire sp.n binding)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) : Prop :=
  o ∈ seen.flatMap Model.Obj.parts ∨
    ∃ a, o = attObj a ∧ .att (encodeAtt a) ∈ st.envelope.outbox

theorem attAvailable_iff (seen : List (Wire sp.n binding)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) : AttAvailable seen st o ↔
      o ∈ seen.flatMap Model.Obj.parts ∨
        ∃ a, o = attObj a ∧ .att (encodeAtt a) ∈ st.envelope.outbox := by rfl

theorem attAvailable_mono {seen seen' : List (Wire sp.n binding)}
    {st st' : AsChainShape.State sp R binding}
    (hs : seen.flatMap Model.Obj.parts ⊆ seen'.flatMap Model.Obj.parts)
    (hq : st.envelope.outbox ⊆ st'.envelope.outbox) {o : Wire sp.n binding} :
    AttAvailable seen st o → AttAvailable seen' st' o := by
  rintro (ho | ⟨a, rfl, ha⟩)
  · exact Or.inl (hs ho)
  · exact Or.inr ⟨a, rfl, hq ha⟩

/-- AC emissions append to the queue and do not alter the FG pool. -/
theorem attInventory_apply (seen : List (Wire sp.n binding))
    (st : AsChainShape.State sp R binding) origin r
    (h : AttInventory (AttAvailable seen st) r.1.fg) :
    AttInventory (AttAvailable seen (AsChainShape.apply st origin r))
      (AsChainShape.apply st origin r).fg := by
  intro a ha
  exact attAvailable_mono (fun _ h => h) (List.subset_append_left _ _) (h a ha)

theorem attInventory_nodeTick (seen : List (Wire sp.n binding))
    (st : AsChainShape.State sp R binding) sign release
    (h : AttInventory (AttAvailable seen st) st.fg) :
    AttInventory (AttAvailable seen
      (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st))
      (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).fg := by
  classical
  unfold NodeAsChainShape.nodeTick
  split
  · exact attInventory_apply seen st none _ h
  · exact h

theorem attInventory_propose (seen : List (Wire sp.n binding))
    (st : AsChainShape.State sp R binding) sign release s
    (h : AttInventory (AttAvailable seen st) st.fg) :
    AttInventory (AttAvailable seen
      (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
        (AsChainShape.adapter sign release) st s).1)
      (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
        (AsChainShape.adapter sign release) st s).1.fg := by
  unfold NodeAsChainShape.propose
  dsimp only
  split <;> exact h

/-- An FG update admits its own attestation only when it also queues that attestation. -/
theorem attInventory_fgUpdate (seen : List (Wire sp.n binding))
    (st : AsChainShape.State sp R binding) sign release
    (h : AttInventory (AttAvailable seen st) st.fg) :
    AttInventory (AttAvailable seen
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st))
      (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).fg := by
  classical
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · exact h
  · split
    · exact h
    · dsimp only [AsChainShape.adapter]
      split
      · apply attInventory_onAttestation
        · intro a ha
          exact attAvailable_mono (fun _ h => h) (List.subset_append_left _ _) (h a ha)
        · exact Or.inr ⟨_, rfl, List.mem_append_right _ (List.mem_singleton_self _)⟩
      · exact h

set_option maxHeartbeats 800000 in
-- Reducing the shared adapter through registry-indexed state needs additional elaboration.
/-- Pool inventory through a canonical receipt. No stock FG transition is substituted. -/
theorem attInventory_processOne {available : Wire sp.n binding → Prop}
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding) o
    (h : AttInventory available st.fg)
    (ho : ∀ w, Model.Obj.Contains o w → available w) :
    AttInventory available (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · rename_i b he
    have hd := Goldilocks.Simulation.decodeBlock_of_canonEvent he
    have heq := Goldilocks.Simulation.eq_blockObj_of_decodeBlock hd
    apply attInventory_node_onBlock st.node _ _ _ h
    intro a ha
    apply ho _
    rw [heq]
    exact .step (List.mem_map.mpr ⟨a, ha, rfl⟩) (.refl _)
  · exact h
  · rename_i a he
    apply attInventory_onAttestation h a
    have heq : o = attObj a := by
      rcases Goldilocks.Simulation.canonEvent_eq_some he with
        ⟨b, hb, _⟩ | ⟨v, z, hv, _⟩ | ⟨a', ha, ho⟩
      · cases hb
      · cases hv
      · cases ha; exact ho
    exact ho _ (heq ▸ Model.Obj.Contains.refl o)
  · exact h

mutual
theorem attInventory_visit {available : Wire sp.n binding → Prop}
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding) o
    (h : AttInventory available st.fg)
    (ho : ∀ w, Model.Obj.Contains o w → available w) :
    AttInventory available (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact attInventory_processOne io hs st _ h ho
    · exact attInventory_visitList io hs _ cs (attInventory_processOne io hs st _ h ho)
        (fun c hc w hw => ho w (.step hc hw))

theorem attInventory_visitList {available : Wire sp.n binding → Prop}
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding) os
    (h : AttInventory available st.fg)
    (ho : ∀ o ∈ os, ∀ w, Model.Obj.Contains o w → available w) :
    AttInventory available (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).fg := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact attInventory_visitList io hs _ os
      (attInventory_visit io hs st o h (ho o List.mem_cons_self))
      (fun c hc => ho c (List.mem_cons_of_mem _ hc))
end

/-- Empty pending queues turn the available-or-pending invariant into proposal guards. -/
theorem proposal_guards_of_attInventory (st : AsChainShape.State sp R binding) sign release s
    (seen : List (Wire sp.n binding))
    (h : AttInventory (AttAvailable seen st) st.fg) (hq : st.envelope.outbox = [])
    {par : Blocks.ParentRef} {info : Info} {cs : List (Wire sp.n binding)}
    (hp : (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st s).2 = some (par, info, cs))
    (k : Fin sp.n) (x : Nat) :
    cs.all (fun o => decide (o ∈ seen.flatMap Model.Obj.parts)) = true ∧
      (dependencies sp.n).ready (seen.flatMap Model.Obj.parts)
        (Model.Obj.mk (.signed k (.proposer s)) (.item ⟨par, s, x, info⟩) cs) = true := by
  apply proposal_guards st sign release s seen ?_ hp k x
  intro a ha
  rcases h a ha with h | ⟨b, _, hb⟩
  · exact h
  · rw [hq] at hb
    cases hb

end Consensus.Goldilocks.Dynasty.Simulation

end
