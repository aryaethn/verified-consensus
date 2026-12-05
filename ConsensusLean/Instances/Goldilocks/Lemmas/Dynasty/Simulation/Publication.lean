module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Engine
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Visit
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Non-genesis blocks are authenticated by the exact canonical objects held locally. -/
def Published (available : Wire sp.n binding → Prop) (st : Store sp.toParams (AC.Payload sp.n) R) :
    Prop := ∀ b ∈ st.tree, b.root ≠ sp.genesisRoot → available (blockObj sp b)

theorem published_iff (available : Wire sp.n binding → Prop)
    (st : Store sp.toParams (AC.Payload sp.n) R) : Published available st ↔
      ∀ b ∈ st.tree, b.root ≠ sp.genesisRoot → available (blockObj sp b) := by rfl

theorem published_mono {available available' : Wire sp.n binding → Prop}
    {st : Store sp.toParams (AC.Payload sp.n) R}
    (h : Published available st) (hm : ∀ o, available o → available' o) :
    Published available' st := fun b hb hg => hm _ (h b hb hg)

theorem published_onBlock {available : Wire sp.n binding → Prop}
    {st next : Store sp.toParams (AC.Payload sp.n) R} {b : Blk sp}
    (h : Published available st) (hb : available (blockObj sp b))
    (ha : st.onBlock AsChainShape.encodeAC b = some next) : Published available next := by
  classical
  unfold Store.onBlock at ha
  split at ha
  · cases ha
  · split at ha
    · cases ha
    · dsimp only at ha
      split at ha
      · cases ha
      · cases ha
        intro c hc hg
        change ((Goldilocks.Store.updateFinality _ _).addAtts b.fgPayload).blocks c.root =
          some c at hc
        rw (config := { transparency := .default }) [(Goldilocks.Store.addAtts_fields _ _).1,
          (Goldilocks.Store.updateFinality_spec _ _).1] at hc
        change Function.update st.blocks b.root (some b) c.root = some c at hc
        by_cases he : c.root = b.root
        · rw [he, Function.update_self] at hc
          cases Option.some.inj hc
          exact hb
        · rw [Function.update_of_ne he] at hc
          exact h c hc hg

theorem published_onAttestation {available : Wire sp.n binding → Prop}
    {st : Store sp.toParams (AC.Payload sp.n) R} (h : Published available st) (a : FG.Att sp.n) :
    Published available { st with toStore := st.toStore.onAttestation a } := by
  intro b hb hg
  apply h b _ hg
  change (st.toStore.onAttestation a).blocks b.root = some b at hb
  rwa [(Goldilocks.Store.onAttestation_fields _ _).1] at hb

theorem published_node_onBlock {available : Wire sp.n binding → Prop}
    (st : NodeState (goldilocksNode sp) R) self t b
    (h : Published available st.fg) (hb : available (blockObj sp b)) :
    Published available (Node.onBlock AsChainShape.encodeAC self st t b).1.fg := by
  classical
  unfold Node.onBlock
  split
  · exact h
  · split
    · exact h
    · rename_i next ha
      exact published_onBlock h hb ha

set_option maxHeartbeats 800000 in
-- Reducing the shared adapter through registry-indexed state requires additional elaboration.
theorem published_processOne {available : Wire sp.n binding → Prop}
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding) o
    (h : Published available st.fg) (ho : available o) :
    Published available (NodeAsChainShape.processOne (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · rename_i b he
    have hd := Goldilocks.Simulation.decodeBlock_of_canonEvent he
    have ho' : available (blockObj sp b) :=
      (Goldilocks.Simulation.eq_blockObj_of_decodeBlock hd) ▸ ho
    exact published_node_onBlock st.node _ _ b h ho'
  · exact h
  · exact published_onAttestation h _
  · exact h

mutual
theorem published_visit {available : Wire sp.n binding → Prop}
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (h : Published available st.fg) (ho : ∀ w, Model.Obj.Contains o w → available w) :
    Published available (NodeAsChainShape.visit (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).fg := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact published_processOne io hs st _ h (ho _ (.refl _))
    · apply published_visitList io hs _ cs
        (published_processOne io hs st _ h (ho _ (.refl _)))
      intro c hc w hw
      exact ho w (.step hc hw)

theorem published_visitList {available : Wire sp.n binding → Prop}
    (io : VoteAuth sp.n binding) hs (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) (h : Published available st.fg)
    (ho : ∀ o ∈ os, ∀ w, Model.Obj.Contains o w → available w) :
    Published available (NodeAsChainShape.visitList (wireCodec sp binding io)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).fg := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    exact published_visitList io hs _ os
      (published_visit io hs st o h (ho o List.mem_cons_self))
      (fun c hc => ho c (List.mem_cons_of_mem _ hc))
end

theorem published_process {available : Wire sp.n binding → Prop}
    (st : AsChainShape.State sp R binding) o hs (h : Published available st.fg)
    (ho : ∀ w, Model.Obj.Contains o w → available w) :
    Published available (AsChainShape.process st o hs).fg :=
  published_visit _ hs st o h ho

theorem published_fgUpdate {available : Wire sp.n binding → Prop}
    (st : AsChainShape.State sp R binding) sign release (h : Published available st.fg) :
    Published available (NodeAsChainShape.fgUpdate (AsChainShape.adapter sign release) st).fg := by
  unfold NodeAsChainShape.fgUpdate
  dsimp only
  split
  · exact h
  · split
    · exact h
    · dsimp only [AsChainShape.adapter]
      split
      · exact published_onAttestation h _
      · exact h

theorem published_pollBatch {available : Wire sp.n binding → Prop}
    (st : AsChainShape.State sp R binding) release t (h : Published available st.fg) :
    Published available (AsChainShape.pollBatch release st t).1.fg := by
  have fold : ∀ (as : List (FG.Att sp.n)) (node : NodeState (goldilocksNode sp) R),
      Published available node.fg → Published available
        (as.foldl (fun n a => (Node.onAttestation n a).1) node).fg := by
    intro as
    induction as with
    | nil => exact fun _ h => h
    | cons a as ih =>
      exact fun node h => ih _ (published_onAttestation h a)
  have hf := fold st.envelope.held st.node h
  unfold AsChainShape.pollBatch
  dsimp only
  split <;> split
  · exact published_fgUpdate _ _ _ hf
  · exact hf
  · exact published_fgUpdate _ _ _ h
  · exact h

/-- Own recording requires the generated candidate's exact encoding, not just its header. -/
def CanonicalOwn (o : Wire sp.n binding) : Prop :=
  ∀ k s hd cs, o = .mk (.signed k (.proposer s)) (.item hd) cs →
    ∀ atts p d, decodeInfo sp.n hd.info = some (atts, p) →
      blockObj sp (blockOf sp d hd k atts p) = o

theorem canonicalOwn_iff (o : Wire sp.n binding) : CanonicalOwn o ↔
    ∀ k s hd cs, o = .mk (.signed k (.proposer s)) (.item hd) cs →
      ∀ atts p d, decodeInfo sp.n hd.info = some (atts, p) →
        blockObj sp (blockOf sp d hd k atts p) = o := by rfl

theorem published_recordOwn {available : Wire sp.n binding → Prop}
    (st : AsChainShape.State sp R binding) o hs (h : Published available st.fg)
    (ho : available o) (hc : CanonicalOwn o) :
    Published available (AsChainShape.recordOwn st o hs).fg := by
  classical
  unfold AsChainShape.recordOwn
  split
  · exact h
  · rename_i k s hd cs
    unfold NodeAsChainShape.recordBlock
    split
    · rename_i atts p d hdec _
      exact published_node_onBlock st.node _ _ _ h ((hc k s hd cs rfl atts p d hdec) ▸ ho)
    · exact h
  · exact h

theorem proposal_canonical (st : AsChainShape.State sp R binding) sign release s
    par info cs (hp : (NodeAsChainShape.propose (wireCodec sp binding st.envelope.voteIO)
      (AsChainShape.adapter sign release) st s).2 = some (par, info, cs))
    k x d atts p (hd : decodeInfo sp.n info = some (atts, p)) :
    blockObj sp (blockOf sp d ⟨par, s, x, info⟩ k atts p) =
      .mk (.signed k (.proposer s)) (.item ⟨par, s, x, info⟩) cs := by
  unfold NodeAsChainShape.propose at hp
  dsimp only at hp
  split at hp
  · cases hp
  · cases hp
    dsimp only [wireCodec] at hd ⊢
    rw [Goldilocks.Simulation.decodeInfo_encodeInfo] at hd
    cases hd
    simp only [blockObj_eq, blockOf_eq, headerOf_eq]
    rw [show NodeAsChainShape.parentRef sp.toParams.genesisRoot = parentRef sp.genesisRoot
      from rfl, Goldilocks.Simulation.parentRoot_parentRef]

end Consensus.Goldilocks.Dynasty.Simulation

end
