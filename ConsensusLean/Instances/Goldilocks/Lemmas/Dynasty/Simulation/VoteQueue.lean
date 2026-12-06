module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ProposalQueue
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Outbox
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Envelope

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- A received AC call cannot queue a second vote after this slot's vote. -/
theorem apply_oneVote (st : AsChainShape.State sp R binding) origin
    (node : NodeState (goldilocksNode sp) R) (c : (goldilocksNode sp).Call)
    (ht : 0 ≤ st.envelope.now) (hc : c ≠ .restart)
    (ha : node.ac = st.node.ac)
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    Goldilocks.Simulation.OneVote st.envelope.now
      (AsChainShape.apply st origin
        ((Node.acCall st.envelope.self node st.envelope.now c).1,
          [(Node.acCall st.envelope.self node st.envelope.now c).2])).envelope := by
  classical
  have hv := Goldilocks.Simulation.step_voteStep st.envelope.self node.ac
    node.fg.toStore.toFrame st.envelope.now ht c
  rcases hv with ⟨he, _⟩ | hv
  · exact False.elim (hc he)
  rw [ha] at hv
  rw [Goldilocks.Simulation.voteStep_iff] at hv
  obtain ⟨_, hslot, hlen, hemit⟩ := hv
  rw [Goldilocks.Simulation.oneVote_iff] at h ⊢
  dsimp only [AsChainShape.apply, Goldilocks.AsChainShape.apply, Node.acCall, emitted,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [ha]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change (∀ b ∈ st.envelope.outbox ++
      (((goldilocksNode sp).step st.envelope.self st.node.ac node.fg.toStore.toFrame
        st.envelope.now c).2.filterMap fun e =>
          (ownToken st.envelope.voteIO e.msg).map fun z => Body.vote (encodeVote e.msg) z),
      ∃ w z, b = .vote w z) ∧ _
  constructor
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact h.1 b hb
    · obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hb
      obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.mp he
      exact ⟨_, _, rfl⟩
  · rcases h.2 with he | ⟨b, he, hs⟩
    · rw [he, List.nil_append]
      cases hes : ((goldilocksNode sp).step st.envelope.self st.node.ac
          node.fg.toStore.toFrame st.envelope.now c).2 with
      | nil => exact Or.inl rfl
      | cons e es =>
        rw [hes] at hlen
        cases es with
        | cons => simp at hlen
        | nil =>
          cases hz : ownToken st.envelope.voteIO e.msg with
          | none => exact Or.inl (by simp [hz])
          | some z =>
            refine Or.inr ⟨.vote (encodeVote e.msg) z, by simp [hz], ?_⟩
            exact (hemit e (by rw [hes]; exact List.mem_cons_self)).2.2
    · have hnil : ((goldilocksNode sp).step st.envelope.self st.node.ac
          node.fg.toStore.toFrame st.envelope.now c).2 = [] := by
        by_contra hn
        obtain ⟨e, hm⟩ := List.exists_mem_of_ne_nil _ hn
        exact (hemit e hm).2.1 hs
      refine Or.inr ⟨b, ?_, ?_⟩
      · simp only [hnil, List.filterMap_nil, List.append_nil, he]
      · rcases hslot with hslot | hslot
        · exact hslot.trans hs
        · exact hslot

/-- A block receipt may use a different dynasty frame, but its shared AC call
still has the same one-vote contract. -/
theorem onBlock_oneVote (st : AsChainShape.State sp R binding) b
    (ht : 0 ≤ st.envelope.now)
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    Goldilocks.Simulation.OneVote st.envelope.now
      (AsChainShape.apply st none
        (Node.onBlock AsChainShape.encodeAC st.envelope.self st.node st.envelope.now b)
        ).envelope := by
  classical
  unfold Node.onBlock
  split
  · rw [Goldilocks.Simulation.oneVote_iff] at h ⊢
    simpa only [AsChainShape.apply, Goldilocks.AsChainShape.apply, emitted,
      List.flatMap_nil, List.append_nil, AsChainShape.State.node] using h
  · split
    · rw [Goldilocks.Simulation.oneVote_iff] at h ⊢
      simpa only [AsChainShape.apply, Goldilocks.AsChainShape.apply, emitted,
        List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
        AsChainShape.State.node] using h
    · rename_i fg he
      have hi := apply_oneVote st none {st.node with fg} (.block b) ht (by simp) rfl h
      simpa only [Goldilocks.Simulation.oneVote_iff, AsChainShape.apply,
        Goldilocks.AsChainShape.apply, emitted, List.flatMap_cons, List.flatMap_nil,
        List.nil_append] using hi

private theorem oneVote_relay (st : Goldilocks.AsChainShape.State sp binding)
    (t : Time) (c : Prop) [Decidable c] o
    (h : Goldilocks.Simulation.OneVote t st) :
    Goldilocks.Simulation.OneVote t (relayIf st c o) := by
  rw [Goldilocks.Simulation.oneVote_iff] at h ⊢
  unfold relayIf
  split <;> exact h

/-- Canonical receipt dispatch preserves the shared one-vote queue property. -/
theorem processOne_oneVote (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) o (ht : 0 ≤ st.envelope.now)
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    Goldilocks.Simulation.OneVote st.envelope.now
      (NodeAsChainShape.processOne (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  unfold NodeAsChainShape.processOne
  split
  · apply oneVote_relay
    exact onBlock_oneVote st _ ht h
  · exact apply_oneVote st (some o) st.node _ ht (by simp) rfl h
  · dsimp only [AsChainShape.adapter]
    apply oneVote_relay
    rw [Goldilocks.Simulation.oneVote_iff] at h ⊢
    simpa only [AsChainShape.apply, Goldilocks.AsChainShape.apply, Node.onAttestation,
      emitted, List.flatMap_cons, List.flatMap_nil, List.nil_append,
      List.append_nil, AsChainShape.State.node] using h
  · exact h

mutual
theorem visit_oneVote (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding)
    (ht : 0 ≤ st.envelope.now)
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    Goldilocks.Simulation.OneVote st.envelope.now
      (NodeAsChainShape.visit (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st o).envelope := by
  classical
  cases o with
  | mk a m cs =>
    rw [NodeAsChainShape.visit]
    split
    · exact processOne_oneVote io hs st _ ht h
    · have he := congrArg Prod.snd (processOne_identity io hs st (.mk a m cs))
      dsimp only at he
      have hi := visitList_oneVote io hs _ cs (by rwa [he])
        (by rw [he]; exact processOne_oneVote io hs st _ ht h)
      simpa only [he] using hi

theorem visitList_oneVote (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (os : List (Wire sp.n binding))
    (ht : 0 ≤ st.envelope.now)
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    Goldilocks.Simulation.OneVote st.envelope.now
      (NodeAsChainShape.visitList (wireCodec sp binding io)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true)) hs st os).envelope := by
  cases os with
  | nil => exact h
  | cons o os =>
    rw [NodeAsChainShape.visitList]
    have he := congrArg Prod.snd (visit_identity io hs st o)
    dsimp only at he
    have hi := visitList_oneVote io hs _ os (by rwa [he])
      (by rw [he]; exact visit_oneVote io hs st o ht h)
    simpa only [he] using hi
end

/-- Full recursive delivery queues at most one vote, regardless of dynasty
acceptance decisions or the number of carried objects. -/
theorem process_oneVote (st : AsChainShape.State sp R binding) o hs
    (ht : 0 ≤ st.envelope.now)
    (h : Goldilocks.Simulation.OneVote st.envelope.now st.envelope) :
    Goldilocks.Simulation.OneVote st.envelope.now (AsChainShape.process st o hs).envelope :=
  visit_oneVote st.envelope.voteIO hs st o ht h

end Consensus.Goldilocks.Dynasty.Simulation

end
