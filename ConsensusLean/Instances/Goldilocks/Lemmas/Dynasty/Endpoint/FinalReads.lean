module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.ReadCoverage
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.ReadPaths
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.Conviction

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open Consensus.Goldilocks.Dynasty.Simulation (stateAt)

/-- A non-genesis actual read has a held certifying candidate with exact final
checkpoint, while the read remains only its accepted prefix. -/
theorem final_read_candidate {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hi : i ≤ run.2.events.length) (hh : run.2.point.HonestAt v (run.2.cutTime i))
    (hg : (stateAt S epochOf run.2 hn v i).fg.F.root ≠ S.genesisRoot) :
    let gp : FGParams := { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf }
    let st := (stateAt S epochOf run.2 hn v i).fg
    let read := (st.chains st.F.root).map (Store.blockView AsChainShape.encodeAC)
    ∃ c s, replay gp c = some s ∧ s.F = st.F.root ∧
      read.IsPrefix c ∧ s.hF ≤ (st.chainState st.F.root).h ∧
      ParentLinked S.genesisRoot c ∧
      (∀ b ∈ c, ∃ B ∈ st.toStore.tree, Store.blockView AsChainShape.encodeAC B = b) := by
  classical
  dsimp only
  let st := (stateAt S epochOf run.2 hn v i).fg
  let gp : FGParams := { (S.params (Model.pubOf run.1) hn).toParams.fg with
    registry := canonicalRegistry _ epochOf }
  have hs := Simulation.engine_reachable S epochOf run.2 hn v i
  obtain ⟨Y, _, j, u, votes, candidate, hf, k, _, receipt, hr,
    hcan, _, _, _, _, _, _, _, _⟩ := Binding.read_accepted_by_finality S epochOf run hn v i hg
  have linked := Store.parentLinked_of_linked AsChainShape.encodeAC (Store.chains_linked hs Y.root)
  have held : ∀ b ∈ (st.chains Y.root).map (Store.blockView AsChainShape.encodeAC),
      ∃ B ∈ st.toStore.tree, Store.blockView AsChainShape.encodeAC B = b := by
    intro b hb
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hb
    exact ⟨B, Store.chains_mem hs Y.root B hB, rfl⟩
  have cp := (countedAt_candidate gp (finalityEvent_facts gp hf).1).1
  have cl : ParentLinked S.genesisRoot candidate := by
    obtain ⟨tail, he⟩ := cp
    exact ((parentLinked_append S.genesisRoot candidate tail).mp (he ▸ linked)).1
  have cm := fun b hb => held b (cp.subset hb)
  have origin := Simulation.consumed_origin S epochOf run.2 hn v (k + 1) receipt
    (List.mem_of_mem_drop hr)
  have nodup := (AsChainShape.receipt_origin_facts origin).2.2.2.2.2.2.2.1
  have prefixEq := Binding.finality_prefixThrough hs hf linked held (hcan ▸ nodup) hg
  have hprefix : (st.chains st.F.root).map (Store.blockView AsChainShape.encodeAC) <+:
      candidate := by
    rw [← prefixEq]
    exact Binding.prefixThrough_prefix S.genesisRoot st.F.root candidate
  obtain ⟨t, ht, hj, hroot⟩ := finalityEvent_candidate gp hf
  have auth := Binding.held_chains_auth S epochOf run hn hv hcol v v i i hi hi hh hh cl cl
    (fun b hb => by
      rcases List.mem_append.mp hb with hb | hb
      all_goals
        exact Binding.held_chain_non_genesis hs Y.root b (cp.subset hb)) cm cm
  refine ⟨candidate, t, ht, hroot, hprefix, ?_, cl, cm⟩
  rw [hj]
  apply origin_prefix_height gp ht (Store.chains_replay hs st.F.root) auth hprefix
    (finalityEvent_facts gp hf).2.2.2.1
  have last := Store.chains_last hs (Store.cache_invariants hs).1
  change (st.chains st.F.root).getLast?.getD _ = st.F at last
  cases he : (st.chains st.F.root).getLast? with
  | none =>
    have eq : st.F = (S.params (Model.pubOf run.1) hn).toParams.genesisBlock
        (goldilocksNode (S.params (Model.pubOf run.1) hn)).genesisPayload := by
      simpa only [he, Option.getD_none] using last.symm
    exact (hg (congrArg (·.root) eq)).elim
  | some X =>
    have eq : X = st.F := by simpa only [he, Option.getD_some] using last
    exact ⟨Store.blockView AsChainShape.encodeAC X,
      List.mem_map.mpr ⟨X, List.mem_of_getLast? he, rfl⟩,
      by change X.root = st.F.root; rw [eq]⟩

/-- Conflicting actual final reads share a captured positive snapshot. Its
one-third evidence is already in the two read views, and both divergent opening
tests lie on the reads, not on their later certifying candidates. -/
theorem final_reads_accountability {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (u v : V) (i k : Nat)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hi : i ≤ run.2.events.length) (hk : k ≤ run.2.events.length)
    (hu : run.2.point.HonestAt u (run.2.cutTime i))
    (hw : run.2.point.HonestAt v (run.2.cutTime k))
    (gu : (stateAt S epochOf run.2 hn u i).fg.F.root ≠ S.genesisRoot)
    (gv : (stateAt S epochOf run.2 hn v k).fg.F.root ≠ S.genesisRoot) :
    let gp : FGParams := { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf }
    let left := ((stateAt S epochOf run.2 hn u i).fg.chains
      (stateAt S epochOf run.2 hn u i).fg.F.root).map (Store.blockView AsChainShape.encodeAC)
    let right := ((stateAt S epochOf run.2 hn v k).fg.chains
      (stateAt S epochOf run.2 hn v k).fg.F.root).map (Store.blockView AsChainShape.encodeAC)
    ¬ Consensus.Compatible left right →
    ∃ j p, 2 ≤ j ∧ Captured gp left p ∧ Captured gp right p ∧
      0 < total p.weights ∧
      (1 / 3 : ℚ) * (total (Valset.pull run.2.key p.weights) : ℚ) ≤
        (mass (Valset.pull run.2.key p.weights)
          (convicted run.2.Slashable (run.2.ViewIdx u i ∪ run.2.ViewIdx v k)) : ℚ) ∧
      (∃ pre B suf s votes, left = pre ++ B :: suf ∧ replay gp pre = some s ∧
        CountedAt gp left (j - 1) s.cfg votes (pre ++ [B]) ∧
        Uses s.cfg p ∧ ¬ (pre ++ [B]).IsPrefix right) ∧
      (∃ pre B suf s votes, right = pre ++ B :: suf ∧ replay gp pre = some s ∧
        CountedAt gp right (j - 1) s.cfg votes (pre ++ [B]) ∧
        Uses s.cfg p ∧ ¬ (pre ++ [B]).IsPrefix left) := by
  dsimp only
  intro incompatible
  let a := (stateAt S epochOf run.2 hn u i).fg
  let b := (stateAt S epochOf run.2 hn v k).fg
  let gp : FGParams := { (S.params (Model.pubOf run.1) hn).toParams.fg with
    registry := canonicalRegistry _ epochOf }
  have ha := Simulation.engine_reachable S epochOf run.2 hn u i
  have hb := Simulation.engine_reachable S epochOf run.2 hn v k
  obtain ⟨c, s, hc, fs, pl, heightL, linkedL, heldL⟩ :=
    final_read_candidate S epochOf run hn u i hv hcol hi hu gu
  obtain ⟨d, t, hd, ft, pr, heightR, linkedR, heldR⟩ :=
    final_read_candidate S epochOf run hn v k hv hcol hk hw gv
  have ancestryL := AsChainShape.held_replay_ancestry ha hc linkedL heldL
  have ancestryR := AsChainShape.held_replay_ancestry hb hd linkedR heldR
  have auth := Binding.held_chains_auth S epochOf run hn hv hcol u v i k hi hk hu hw
    linkedL linkedR (by
      intro B mem
      rcases List.mem_append.mp mem with mem | mem
      · exact Binding.held_chain_non_genesis ha s.L B (ancestryL ▸ mem)
      · exact Binding.held_chain_non_genesis hb t.L B (ancestryR ▸ mem)) heldL heldR
  have readTip : ∀ st : Store (S.params (Model.pubOf run.1) hn).toParams
      (AC.Payload (Fintype.card V)) (canonicalRegistry _ epochOf),
      Store.Reachable AsChainShape.encodeAC
      (goldilocksNode (S.params (Model.pubOf run.1) hn)).genesisPayload st →
      st.F.root ≠ S.genesisRoot →
      ∃ B ∈ (st.chains st.F.root).map (Store.blockView
        (AsChainShape.encodeAC (sp := S.params (Model.pubOf run.1) hn))),
        B.root = (st.chainState st.F.root).L := by
    intro st reachable nonGenesis
    have last := Store.chains_last reachable (Store.cache_invariants reachable).1
    have latest := Binding.held_chain_latest reachable
      (Store.cache_invariants reachable).1 nonGenesis
    cases he : (st.chains st.F.root).getLast? with
    | none =>
      have eq := last
      rw [he] at eq
      exact (nonGenesis (congrArg (·.root) eq.symm)).elim
    | some B =>
      refine ⟨Store.blockView
        (AsChainShape.encodeAC (sp := S.params (Model.pubOf run.1) hn)) B,
        List.mem_map.mpr ⟨B, List.mem_of_getLast? he, rfl⟩, ?_⟩
      rw [he] at last
      change B.root = _
      simpa only [Option.getD_some] using (congrArg (·.root) last).trans latest.symm
  have conflict := read_prefix_conflict gp hc hd
    (Store.chains_replay ha a.F.root) (Store.chains_replay hb b.F.root)
    auth pl pr (fs.trans (Binding.held_chain_latest ha
      (Store.cache_invariants ha).1 gu).symm)
    (ft.trans (Binding.held_chain_latest hb (Store.cache_invariants hb).1 gv).symm)
    (readTip a ha gu) (readTip b hb gv) incompatible
  obtain ⟨j, p, E, hj, capL, capR, positive, evidence, bound, openL, openR⟩ :=
    read_path_accountability gp hc hd auth conflict
      (Store.chains_replay ha a.F.root) (Store.chains_replay hb b.F.root)
      pl pr heightL heightR
  exact ⟨j, p, hj, capL, capR, positive,
    Simulation.evidence_weight_bound S epochOf run.2 hn u v i k heldL heldR
      p.weights E evidence bound, openL, openR⟩

end Consensus.Goldilocks.Dynasty
end
