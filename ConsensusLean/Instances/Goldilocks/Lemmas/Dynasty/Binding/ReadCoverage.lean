module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.ReadAcceptance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.BatchConsumed

public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus Shape Goldilocks.AsChainShape
open Consensus.Goldilocks.Dynasty.Simulation (stateAt)

set_option backward.isDefEq.respectTransparency false in
/-- A non-genesis final read is accepted at an earlier actual consumed cut by
its selected finality event, retaining the original candidate and installed pair. -/
theorem read_accepted_by_finality {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat)
    (hg : (stateAt S epochOf run.2 hn v i).fg.F.root ≠ S.genesisRoot) :
    let sp := S.params (Model.pubOf run.1) hn
    let reader := stateAt S epochOf run.2 hn v i
    ∃ Y ∈ reader.fg.toStore.tree, ∃ j s votes candidate,
      FinalityEvent { sp.toParams.fg with registry := canonicalRegistry _ epochOf }
        ((reader.fg.chains Y.root).map (Store.blockView AsChainShape.encodeAC))
        j reader.fg.F.root s votes candidate ∧
      ∃ k, k < i ∧ ∃ receipt ∈ (stateAt S epochOf run.2 hn v (k + 1)).consumed.drop
          (stateAt S epochOf run.2 hn v k).consumed.length,
        receipt.candidate = candidate ∧ receipt.preState = s ∧
        receipt.test.height = j ∧ receipt.test.signers = votes ∧
        receipt.test.previous = s.cfg.previous ∧ receipt.test.current = s.cfg.current ∧
        receipt.test.passed = true ∧ receipt.checkpoint = some reader.fg.F.root ∧
        AsChainShape.accepted epochOf run.2.key
          (stateAt S epochOf run.2 hn v k) (stateAt S epochOf run.2 hn v (k + 1))
          (AsChainShape.reindexEvent run.2.key (AsChainShape.testEvent sp epochOf receipt)) =
            some ((reader.fg.chains reader.fg.F.root).map (·.root)) := by
  classical
  dsimp only
  let reader := stateAt S epochOf run.2 hn v i
  have hs := Simulation.engine_reachable S epochOf run.2 hn v i
  obtain ⟨Y, hY, j, s, votes, candidate, hf⟩ := cached_finality_event hs hg
  have hl := Store.parentLinked_of_linked AsChainShape.encodeAC (Store.chains_linked hs Y.root)
  have hm : ∀ b ∈ (reader.fg.chains Y.root).map (Store.blockView AsChainShape.encodeAC),
      ∃ B ∈ reader.fg.toStore.tree, Store.blockView AsChainShape.encodeAC B = b := by
    intro b hb
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hb
    exact ⟨B, Store.chains_mem hs Y.root B hB, rfl⟩
  obtain ⟨B, hB, hcan⟩ := AsChainShape.countedAt_ancestry hs
    (finalityEvent_facts _ hf).1 hl hm
  have hnon : B ≠ (S.params (Model.pubOf run.1) hn).toParams.genesisBlock
      (goldilocksNode (S.params (Model.pubOf run.1) hn)).genesisPayload := by
    intro he
    have empty := (Store.genesis_tables hs).1
    rw [he] at hcan
    change candidate = (reader.fg.chains S.genesisRoot).map _ at hcan
    rw [empty, List.map_nil] at hcan
    obtain ⟨prior, b, suffix, t, _, hc, _⟩ := (finalityEvent_iff _ _ _ _ _ _ _).mp hf
    rw [hc] at hcan
    simp at hcan
  obtain ⟨k, hk, st, next, before, after, hst, htime, hadmit, hseg, htips, hchain⟩ :=
    Simulation.receipts_batch_consumed S epochOf run.2 hn v i B hB hnon
  have hcan' : candidate = (st.fg.chains (B.parent.getD S.genesisRoot)).map
      (Store.blockView AsChainShape.encodeAC) ++ [Store.blockView AsChainShape.encodeAC B] := by
    rw [hcan, hchain, List.map_append, List.map_singleton]
  obtain ⟨r, hr, hrc, hrp, hh, hv, hp, hq, hpass, hroot, ha⟩ :=
    finality_batch_acceptance epochOf run.2.key _ _ st B hst htime hadmit hf hcan'
      before after hseg (by
        intro q hq
        simpa only [List.getLast?_map] using htips q hq)
  have ho := Simulation.consumed_origin S epochOf run.2 hn v (k + 1) r
    (List.mem_of_mem_drop hr)
  have hu := (AsChainShape.receipt_origin_facts ho).2.2.2.2.2.2.2.1
  have he := finality_prefixThrough hs hf hl hm (hrc ▸ hu) hg
  refine ⟨Y, hY, j, s, votes, candidate, hf, k, hk, r, hr,
    hrc, hrp, hh, hv, hp, hq, hpass, hroot, ?_⟩
  rw [ha, he, List.map_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The fixed interface's final read is empty or is exactly authenticated by
a passed event at an earlier consumed cut. -/
theorem read_test_coverage {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (cfg : AsChainShape.AdapterConfig V)
    (M : Valset.Policy (Valset.Slot V))
    (run : (WSys (AsChainShape.goldilocks S
      cfg.epochOf) V).Run)
    (g : Out) (v : V) (i : Nat)
    (hfinal : schema.output .final = some g) :
    (AsChainShape.interface S cfg.epochOf).readChain run g v i = [] ∨
    ∃ j e, j ≤ i ∧ e ∈ (AsChainShape.interface S cfg.epochOf).events run v j ∧
      e.passed = true ∧ (AsChainShape.execution S cfg M).acceptedCheckpoint run v j e =
        some ((AsChainShape.interface S cfg.epochOf).readChain run g v i) ∧
      (AsChainShape.interface S cfg.epochOf).readChain run g v i <+: e.candidate := by
  classical
  have hg : g = .finalized := (Option.some.inj hfinal).symm
  subst g
  let epochOf := cfg.epochOf
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hread : (AsChainShape.interface S cfg.epochOf).readChain run .finalized v i =
      ((stateAt S epochOf run.2 hn v i).fg.chains
        (stateAt S epochOf run.2 hn v i).fg.F.root).map (·.root) := by
    simp only [AsChainShape.interface, AsChainShape.readChain, dite_eq_left hn]
  by_cases hz : (stateAt S epochOf run.2 hn v i).fg.F.root = S.genesisRoot
  · left
    rw [hread, hz, (Store.genesis_tables (Simulation.engine_reachable S epochOf run.2 hn v i)).1]
    rfl
  · right
    obtain ⟨Y, hY, height, s, votes, candidate, hf, k, hk, r, hr,
      hc, hp, hh, hv, hprev, hcurr, hpass, hroot, ha⟩ :=
      read_accepted_by_finality S epochOf run hn v i hz
    let e := AsChainShape.reindexEvent run.2.key
      (AsChainShape.testEvent (S.params (Model.pubOf run.1) hn) epochOf r)
    refine ⟨k + 1, e, by omega, Simulation.receipt_engine_event S epochOf run hn v k r hr,
      hpass, ?_, ?_⟩
    · change (AsChainShape.engineReadouts S epochOf V).acceptance run v (k + 1) e = _
      rw [receipt_engine_acceptance S epochOf run hn v k r hr, ha, hread]
    · have hpref := prefixThrough_prefix S.genesisRoot
        (stateAt S epochOf run.2 hn v i).fg.F.root candidate
      have ho := Simulation.consumed_origin S epochOf run.2 hn v (k + 1) r
        (List.mem_of_mem_drop hr)
      obtain ⟨hl, _, _, _, _, _, _, hu, _⟩ := AsChainShape.receipt_origin_facts ho
      have hs := Simulation.engine_reachable S epochOf run.2 hn v i
      have linked := Store.parentLinked_of_linked AsChainShape.encodeAC
        (Store.chains_linked hs Y.root)
      have held : ∀ b ∈ (stateAt S epochOf run.2 hn v i).fg.chains Y.root |>.map
          (Store.blockView AsChainShape.encodeAC),
          ∃ B ∈ (stateAt S epochOf run.2 hn v i).fg.toStore.tree,
            Store.blockView AsChainShape.encodeAC B = b := by
        intro b hb
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hb
        exact ⟨B, Store.chains_mem hs Y.root B hB, rfl⟩
      have he := finality_prefixThrough hs hf linked held (hc ▸ hu) hz
      change AsChainShape.prefixThrough S.genesisRoot _ candidate = _ at he
      have hmap := hpref.map (·.root)
      rw [he] at hmap
      rw [hread]
      change _ <+: r.candidate.map (·.root)
      dsimp only [epochOf, Params.fg] at hmap ⊢
      simpa only [hc, List.map_map, Function.comp_def, Store.blockView, Block.fgView] using hmap

end Consensus.Goldilocks.Dynasty.Binding
end
