module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Governing
public import ConsensusLean.Lemmas.Model.Canonical.Construction
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.PolicyReplay
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Source
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.HeldInput
import ConsensusLean.Lemmas.Blocks.Facts

public section

/-! # Committed requests of authentic sources come from held blocks

Every request entry of an authentic source's log (governing, read-path and test sources are all
authentic) decodes from the input of a non-genesis block held by an honest node; when that
block's proposer is honest at the read, the request is in the proposer's mempool. -/

namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V]

set_option backward.isDefEq.respectTransparency false in
/-- **A committed request of an authentic source decodes from a held block.** -/
theorem authentic_request_held (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (s : Valset.Source V) (ha : (AsChainShape.interface S epochOf).authentic r s)
    {x t : Nat} (hm : Valset.Entry.request x t ∈ s.log) :
    ∃ (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat), i ≤ r.2.events.length ∧
      r.2.point.HonestAt v (r.2.cutTime i) ∧
      ∃ X ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
        X.root ≠ S.genesisRoot ∧ x ∈ Blocks.decodeTxs X.input := by
  classical
  change AsChainShape.authentic S _ r s at ha
  unfold AsChainShape.authentic at ha
  split at ha
  · rename_i hn
    obtain ⟨chain, ⟨v, i, hi, hh, held⟩, -, -, p, -, rfl⟩ := ha
    have hs := Simulation.engine_reachable S epochOf r.2 hn v i
    change Valset.Entry.request x t ∈ AsChainShape.committedLog _ _ _ at hm
    obtain ⟨b, hb, hx⟩ := committedLog_requests _ _ _ hm
    have hbc : b ∈ chain := (prefixThrough_prefix _ _ _).subset hb
    have mem : ∀ b ∈ chain, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
        Store.blockView AsChainShape.encodeAC B = b := by
      rcases held with ⟨root, rfl⟩ | ⟨receipt, hmrc, rfl⟩
      · intro b hb
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hb
        exact ⟨B, Store.chains_mem hs root B hB, rfl⟩
      · exact Simulation.consumed_candidate_held S epochOf
          r.2 hn v i receipt hmrc
    have ng : ∀ B ∈ chain, B.root ≠ S.genesisRoot := by
      rcases held with ⟨root, rfl⟩ | ⟨receipt, hmrc, rfl⟩
      · exact held_chain_non_genesis hs root
      · exact (AsChainShape.receipt_origin_facts
          (Simulation.consumed_origin S epochOf
            r.2 hn v i receipt hmrc)).2.2.2.2.2.2.2.2
    obtain ⟨X, hX, rfl⟩ := mem b hbc
    refine ⟨hn, v, i, hi, hh, X, hX, ng _ hbc, ?_⟩
    exact hx
  · cases ha

/-- **A committed request of an authentic source is in an honest proposer's mempool**, when every
non-genesis block an honest node holds has a proposer honest at that read. -/
theorem authentic_request_mempool (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hv : r.2.ExecutionValid)
    (hprop : ∀ (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat), i ≤ r.2.events.length →
      r.2.point.HonestAt v (r.2.cutTime i) →
      ∀ X ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree, X.root ≠ S.genesisRoot →
        r.2.key X.proposer ∉ r.2.faultyAt (r.2.cutTime i))
    (s : Valset.Source V) (ha : (AsChainShape.interface S epochOf).authentic r s)
    {x t : Nat} (hm : Valset.Entry.request x t ∈ s.log) :
    ∃ u τ, x ∈ Model.mempool r.2.inbox u τ := by
  obtain ⟨hn, v, i, hi, hh, X, hX, hg, hx⟩ := authentic_request_held S epochOf r s ha hm
  obtain ⟨τ, he⟩ := Simulation.held_input_at S epochOf r.2 hn hv v i hi hX hg
    (hprop hn v i hi hh X hX hg)
  rw [he, Blocks.decode_encodeTxs] at hx
  exact ⟨_, τ, hx⟩

/-- **On a causal run with the eager relay, every committed request of an authentic source was
submitted.** No proposer honesty is assumed: a held block's proposer acted
(`Simulation.held_input_causal`). -/
theorem authentic_request_submitted (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hv : r.2.ExecutionValid) (hc : r.2.Causal)
    (hrel : r.2.relay = Model.eagerRelay r.1 r.2.faultyAt r.2.submit)
    (s : Valset.Source V) (ha : (AsChainShape.interface S epochOf).authentic r s)
    {x t : Nat} (hm : Valset.Entry.request x t ∈ s.log) :
    ∃ w τ, x ∈ r.2.submit w τ := by
  obtain ⟨hn, v, i, -, -, X, hX, hg, hx⟩ := authentic_request_held S epochOf r s ha hm
  obtain ⟨τ, -, he⟩ := Simulation.held_input_causal S epochOf r.2 hn hv hc
    v i hX hg
  rw [he, Blocks.decode_encodeTxs] at hx
  exact Model.mempool_submitted_of_eager r.2 hrel hx

set_option backward.isDefEq.respectTransparency false in
/-- **On a causal run with the eager relay, every request in any reader's final log was
submitted.** The decoder reads each root's input from the block of its first honest holder;
read roots are never genesis. Neither the reader's honesty nor collision-freeness is assumed. -/
theorem final_request_submitted (S : Setup) (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hv : r.2.ExecutionValid) (hc : r.2.Causal)
    (hrel : r.2.relay = Model.eagerRelay r.1 r.2.faultyAt r.2.submit)
    (g : Out) (v : V) (i : Nat) {x t : Nat}
    (hm : Valset.Entry.request x t ∈ (AsChainShape.interface S epochOf).finalLog r g v i) :
    ∃ w τ, x ∈ r.2.submit w τ := by
  classical
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  change Valset.Entry.request x t ∈ (AsChainShape.readChain S epochOf r g v i).flatMap
    (AsChainShape.decoder S epochOf r).entries at hm
  obtain ⟨root, hroot, he⟩ := List.mem_flatMap.mp hm
  have hdec : x ∈ (AsChainShape.decoder S epochOf r).decode
      ((AsChainShape.decoder S epochOf r).input root) := by
    simp only [Valset.Decoder.entries, List.mem_append, List.mem_map] at he
    rcases he with ⟨y, hy, hxy⟩ | ⟨_, _, hxy⟩
    · cases hxy
      exact hy
    · cases hxy
  have hgen : root ≠ S.genesisRoot := by
    obtain ⟨B, _, _, hroots⟩ := read_stored S epochOf r hn g v i
    rw [hroots] at hroot
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hroot
    exact held_chain_non_genesis (Simulation.engine_reachable S epochOf r.2 hn v i) B.root
      (Store.blockView AsChainShape.encodeAC X) (List.mem_map.mpr ⟨X, hX, rfl⟩)
  have hnil : Blocks.decodeTxs 0 = [] := Blocks.decode_encodeTxs []
  simp only [AsChainShape.decoder, dite_eq_left hn, AsChainShape.heldBlock] at hdec
  cases hf : AsChainShape.firstHolder S epochOf r hn root with
  | none => simp [hf, hnil] at hdec
  | some ik =>
    cases hY : ((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.blocks root with
    | none => simp [hf, hY, hnil] at hdec
    | some Y =>
      simp only [hf, hY, Option.bind_some, Option.map_some, Option.getD_some] at hdec
      have hs := Simulation.engine_reachable S epochOf r.2 hn (r.2.key ik.2) ik.1
      have hr := Store.root_eq_key hs hY
      have mem : Y ∈ ((r.2.stateBefore ik.1 (r.2.key ik.2)).st.1 hn).fg.toStore.tree := by
        change _ = _
        rwa [hr]
      rw [← hr] at hgen
      obtain ⟨τ, -, hin⟩ := Simulation.held_input_causal S epochOf r.2 hn hv hc
        (r.2.key ik.2) ik.1 mem hgen
      rw [hin, Blocks.decode_encodeTxs] at hdec
      exact Model.mempool_submitted_of_eager r.2 hrel hdec

end Consensus.Goldilocks.Dynasty.Binding

end
