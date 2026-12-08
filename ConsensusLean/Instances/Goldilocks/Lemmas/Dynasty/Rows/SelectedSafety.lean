module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.Conviction
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.ClientHistory
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open Consensus.Goldilocks.Dynasty.Simulation (stateAt)

variable {V : Type} [Fintype V] [DecidableEq V]
  (S : Setup) (P : ∀ n, PolicyConfig n)
  (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
  (hn : 1 ≤ Fintype.card V)

/-- Accountability cannot select an over-budget common snapshot from actual
held histories: its evidence is contained in the horizon fault set. -/
private theorem held_evidence_false (u v : V) (i k : Nat)
    (hi : i ≤ run.2.events.length) (hk : k ≤ run.2.events.length)
    (hv : run.2.ExecutionValid)
    {c d : List (FGBlock (Fintype.card V))} {j : Nat}
    (heldC : ∀ b ∈ c, ∃ B ∈
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn u i).fg.tree,
      Store.blockView AsChainShape.encodeAC B = b)
    (heldD : ∀ b ∈ d, ∃ B ∈
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v k).fg.tree,
      Store.blockView AsChainShape.encodeAC B = b)
    (pa : Snapshot (Fin (Fintype.card V))) (E : Finset (Fin (Fintype.card V)))
    (below : Valset.Below pa.weights
      ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) (1 / 3))
    (evidence : ∀ x ∈ E, EvidenceAt c d j x)
    (margin : 2 * ((2 * total pa.weights + 2) / 3) - total pa.weights ≤ mass pa.weights E) :
    False := by
  classical
  have sub : convicted run.2.Slashable (run.2.ViewIdx u i ∪ run.2.ViewIdx v k) ⊆
      run.2.faultyAt run.2.horizon := by
    intro x hx
    by_contra honest
    have safe := run.2.honestNeverSlashed hv
      (Guard.engine_guardIdle S (fun n => (P n).toFGPolicy) run.2 hv)
      x run.2.horizon honest
    simp only [convicted, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨o, ho, o', ho', hs, hs', slash⟩ := hx
    have obs : ∀ o ∈ run.2.ViewIdx u i ∪ run.2.ViewIdx v k,
        ∃ w n, n ≤ run.2.events.length ∧ run.2.cutTime n ≤ run.2.horizon ∧
          o ∈ run.2.ViewIdx w n := by
      intro o ho
      rcases ho with ho | ho
      · exact ⟨u, i, hi,
          ((Model.sysOf_laws AsChainShape.schema _ V).trace run hv).cutTime_le_horizon i hi, ho⟩
      · exact ⟨v, k, hk,
          ((Model.sysOf_laws AsChainShape.schema _ V).trace run hv).cutTime_le_horizon k hk, ho⟩
    exact safe ⟨o, obs o ho, o', obs o' ho', hs, hs', slash⟩
  have upper : mass (Valset.pull run.2.key pa.weights)
      (convicted run.2.Slashable (run.2.ViewIdx u i ∪ run.2.ViewIdx v k)) ≤
      mass (Valset.pull run.2.key pa.weights) (run.2.faultyAt run.2.horizon) :=
    Finset.sum_le_sum_of_subset sub
  have lower := Simulation.evidence_weight_bound S (fun n => (P n).toFGPolicy)
    run.2 hn u v i k heldC heldD pa.weights E evidence margin
  rw [Valset.total_pull] at lower
  have upperQ : (mass (Valset.pull run.2.key pa.weights)
      (convicted run.2.Slashable (run.2.ViewIdx u i ∪ run.2.ViewIdx v k)) : ℚ) ≤
      (mass pa.weights ((run.2.faultyAt run.2.horizon).map
        run.2.key.symm.toEmbedding) : ℚ) := by
    rw [Valset.mass_pull run.2.key pa.weights (run.2.faultyAt run.2.horizon)] at upper
    exact_mod_cast upper
  linarith [below.2]

private theorem held_badAt_false (u v : V) (i k : Nat)
    (hi : i ≤ run.2.events.length) (hk : k ≤ run.2.events.length)
    (hv : run.2.ExecutionValid)
    (hu : run.2.point.HonestAt u (run.2.cutTime i))
    (hb : Valset.HorizonBudget _ (AsChainShape.interface S P) run)
    {c d : List (FGBlock (Fintype.card V))} {j : Nat}
    (linked : ParentLinked S.genesisRoot c)
    (heldC : ∀ b ∈ c, ∃ B ∈
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn u i).fg.tree,
      Store.blockView AsChainShape.encodeAC B = b)
    (heldD : ∀ b ∈ d, ∃ B ∈
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v k).fg.tree,
      Store.blockView AsChainShape.encodeAC B = b)
    (bad : BadAt { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } c d j) : False := by
  classical
  obtain ⟨a, b, pa, pb, qa, qb, E, cc, cd, hc, _, _, _, ua, _, _, _, rfl,
    _, _, evidence, margin⟩ := (badAt_iff _ _ _ _).mp bad
  have budget := Simulation.countedAt_observation_budget S P run hn u i hi hv hu hb
    hc linked heldC
  rw [QuorumFamily.installed_budget] at budget
  have below : Valset.Below pa.weights
      ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) (1 / 3) := by
    rcases ua with rfl | rfl
    · exact budget.1
    · exact budget.2
  exact held_evidence_false S P run hn u v i k hi hk hv heldC heldD pa E below evidence margin

/-- A selected finalized root occurs on every higher actual held history.
The accountability induction may reselect earlier tests; the observation budget
charges those tests, not an assumed-compatible pair of input configurations. -/
theorem selected_finality_mem (u v : V) (i k : Nat)
    (hi : i ≤ run.2.events.length) (hk : k ≤ run.2.events.length)
    (hv : run.2.ExecutionValid)
    (hu : run.2.point.HonestAt u (run.2.cutTime i))
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    {c d : List (FGBlock (Fintype.card V))}
    {s t : ChainState (Fintype.card V) (policyRegistry (P _).toFGPolicy).App}
    (hc : replay { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } c = some s)
    (hd : replay { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } d = some t)
    (auth : OuterAuthenticated { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := policyRegistry (P _).toFGPolicy } c d)
    (heldC : ∀ b ∈ c, ∃ B ∈
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn u i).fg.tree,
      Store.blockView AsChainShape.encodeAC B = b)
    (heldD : ∀ b ∈ d, ∃ B ∈
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v k).fg.tree,
      Store.blockView AsChainShape.encodeAC B = b)
    (hroot : ∃ B ∈ c, B.root = s.F) (hlt : s.hF < t.h) :
    ∃ B ∈ d, B.root = s.F := by
  by_contra missing
  let gp : FGParams := { (S.params (Model.pubOf run.1) hn).toParams.fg with
    registry := policyRegistry (P _).toFGPolicy }
  have pos : 1 ≤ s.hF := by
    by_contra hn
    have zero := (replay_ordered gp hc).final_zero (by omega)
    obtain ⟨B, hB, he⟩ := hroot
    exact auth.2.2.1 B (List.mem_append_left d hB) (he.trans zero)
  have fin : Finality gp c s.hF s.F :=
    (finality_iff gp _ _ _).mpr ⟨c, [], s, List.append_nil c |>.symm, hc, pos, rfl, rfl⟩
  obtain ⟨j, _, _, bad⟩ := (safetyAt_iff gp s.hF).mp (safetyAt gp s.hF)
    c d s t s.F hc hd auth fin hroot
    (fun B hB he => missing ⟨B, hB, he⟩) hlt
  exact held_badAt_false S P run hn u v i k hi hk hv hu hb.1 auth.1 heldC heldD bad

/-- Native selected finality covers a higher held carrier, with neither a
compatibility supplier nor a fixed snapshot assumption. -/
theorem selected_finalized_cover (u v : V) (i k : Nat)
    (hi : i ≤ run.2.events.length) (hk : k ≤ run.2.events.length)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hu : run.2.point.HonestAt u (run.2.cutTime i))
    (hw : run.2.point.HonestAt v (run.2.cutTime k))
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    {B X W : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (_hB : B ∈ (stateAt S (fun n => (P n).toFGPolicy) run.2 hn u i).fg.tree)
    (hX : X ∈ (stateAt S (fun n => (P n).toFGPolicy) run.2 hn u i).fg.tree)
    (hW : W ∈ (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v k).fg.tree)
    (hroot : X.root = ((stateAt S (fun n => (P n).toFGPolicy) run.2 hn u i).fg.σ B.root).F)
    (hlt : ((stateAt S (fun n => (P n).toFGPolicy) run.2 hn u i).fg.σ B.root).hF <
      ((stateAt S (fun n => (P n).toFGPolicy) run.2 hn v k).fg.σ W.root).h) :
    (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v k).fg.toStore.Anc X W := by
  let policy := fun n => (P n).toFGPolicy
  let a := (stateAt S policy run.2 hn u i).fg
  let b := (stateAt S policy run.2 hn v k).fg
  let gp : FGParams := { (S.params (Model.pubOf run.1) hn).toParams.fg with
    registry := policyRegistry (P _).toFGPolicy }
  have ha := Simulation.engine_reachable S policy run.2 hn u i
  have hb' := Simulation.engine_reachable S policy run.2 hn v k
  have coh := Simulation.honest_blocks_coherent S policy run.2 hn hv hcol
  have subA : a.tree ⊆ Simulation.HonestBlocks S policy run.2 hn :=
    fun Y hY => (Simulation.honestBlocks_iff S policy run.2 hn).mpr ⟨u, i, hi, hu, hY⟩
  have subB : b.tree ⊆ Simulation.HonestBlocks S policy run.2 hn :=
    fun Y hY => (Simulation.honestBlocks_iff S policy run.2 hn).mpr ⟨v, k, hk, hw, hY⟩
  by_cases genesis : X = (S.params (Model.pubOf run.1) hn).toParams.genesisBlock
      (goldilocksNode (S.params (Model.pubOf run.1) hn)).genesisPayload
  · subst X
    exact Store.genesis_anc hb' hW
  have rootNonGenesis : X.root ≠ S.genesisRoot := by
    intro he
    exact genesis ((Store.tree_coherent ha).2.1.1 hX (Store.tree_coherent ha).2.2 he)
  have mem : ∃ Z ∈ (a.chains B.root).map (Store.blockView AsChainShape.encodeAC),
      Z.root = (a.chainState B.root).F := by
    have roots := Store.replay_roots (Store.chains_replay ha B.root)
    have root := roots.2.2.1
    rcases List.mem_cons.mp root with root | root
    · exact (rootNonGenesis (hroot.trans root)).elim
    · obtain ⟨Z, hZ, he⟩ := List.mem_map.mp root
      exact ⟨Z, hZ, he⟩
  have heldA : ∀ Z ∈ (a.chains B.root).map (Store.blockView AsChainShape.encodeAC),
      ∃ Y ∈ a.tree, Store.blockView AsChainShape.encodeAC Y = Z := by
    intro Z hZ
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hZ
    exact ⟨Y, Store.chains_mem ha B.root Y hY, rfl⟩
  have heldB : ∀ Z ∈ (b.chains W.root).map (Store.blockView AsChainShape.encodeAC),
      ∃ Y ∈ b.tree, Store.blockView AsChainShape.encodeAC Y = Z := by
    intro Z hZ
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hZ
    exact ⟨Y, Store.chains_mem hb' W.root Y hY, rfl⟩
  obtain ⟨Z, hZ, he⟩ := selected_finality_mem S P run hn u v i k hi hk hv hu hb
    (Store.chains_replay ha B.root) (Store.chains_replay hb' W.root)
    (Simulation.held_chains_outerAuthenticated S policy run hn hv hcol u v i k
      hi hk hu hw B.root W.root) heldA heldB mem hlt
  obtain ⟨Y, hY, hview⟩ := List.mem_map.mp hZ
  have hYr : Y.root = X.root := (congrArg (·.root) hview).trans (he.trans hroot.symm)
  have eq : Y = X := coh.1 (subB (Store.chains_mem hb' W.root Y hY)) (subA hX) hYr
  have anc := Store.linked_anc (Store.tree_coherent hb').2.2
    (Store.chains_mem hb' W.root) (Store.chains_linked hb' W.root) (Or.inr hY)
  rwa [Store.chains_last hb' hW, eq] at anc

/-- Two selected finalizations in an actual observed store are compatible.
The old cache is supplied by its retained carrier, so this also applies after
insertion once the old carrier's replay state has been transported. -/
theorem selected_finalized_pair_compatible (v : V) (i : Nat)
    (hi : i ≤ run.2.events.length)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hh : run.2.point.HonestAt v (run.2.cutTime i))
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    {B X Z Y : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hB : B ∈ (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.tree)
    (hX : X ∈ (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.tree)
    (hZ : Z ∈ (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.tree)
    (hY : Y ∈ (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.tree)
    (hXF : X.root = ((stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.σ B.root).F)
    (hYF : Y.root = ((stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.σ Z.root).F) :
    (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.toStore.Anc X Y ∨
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.toStore.Anc Y X := by
  have hr := Simulation.engine_reachable S (fun n => (P n).toFGPolicy) run.2 hn v i
  let st := (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg
  have finalAnc (A T : AsChainShape.Blk (S.params (Model.pubOf run.1) hn))
      (hA : A ∈ st.tree) (hT : T ∈ st.tree) (he : T.root = (st.σ A.root).F) :
      st.toStore.Anc T A := by
    obtain ⟨T', hT', he', ha⟩ := (Store.checkpoint_anc hr hA).2.2
    have eq := (Store.tree_coherent hr).2.1.1 hT' hT (he'.trans he.symm)
    exact eq ▸ ha
  have bOrder := replay_ordered _ (Store.chains_replay hr B.root)
  have zOrder := replay_ordered _ (Store.chains_replay hr Z.root)
  by_cases le : (st.σ B.root).hF ≤ (st.σ Z.root).hF
  · have height : (st.σ B.root).hF < (st.σ Z.root).h :=
      lt_of_le_of_lt (le.trans zOrder.hF_le_hj) zOrder.hj_lt_h
    have cover := selected_finalized_cover S P run hn v v i i hi hi hv hcol hh hh hb
      hB hX hZ hXF height
    exact cover.total (Store.tree_coherent hr).2.1 (finalAnc Z Y hZ hY hYF)
  · have height : (st.σ Z.root).hF < (st.σ B.root).h :=
      lt_of_le_of_lt ((Nat.le_of_not_ge le).trans bOrder.hF_le_hj) bOrder.hj_lt_h
    have cover := selected_finalized_cover S P run hn v v i i hi hi hv hcol hh hh hb
      hZ hY hB hYF height
    exact (cover.total (Store.tree_coherent hr).2.1 (finalAnc B X hB hX hXF)).symm

/-- A replayed finalization is compatible with the pre-insertion cache.
Only the old cache's retained carrier and its unchanged replay field are needed
from the insertion; no safety conclusion is supplied as a premise. -/
theorem selected_finalized_compatible (v : V) (i : Nat)
    (hi : i ≤ run.2.events.length)
    (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hh : run.2.point.HonestAt v (run.2.cutTime i))
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (pre : Goldilocks.Store (S.params (Model.pubOf run.1) hn).toParams
      (AC.Payload (Fintype.card V)))
    {B X Z : AsChainShape.Blk (S.params (Model.pubOf run.1) hn)}
    (hB : B ∈ (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.tree)
    (hX : X ∈ (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.tree)
    (hZ : Z ∈ (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.tree)
    (hF : pre.F ∈ (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.tree)
    (hXF : X.root = ((stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.σ B.root).F)
    (hcache : (pre.σ Z.root).F = pre.F.root)
    (hkeep : ((stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.σ Z.root).F =
      (pre.σ Z.root).F) :
    (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.toStore.Anc X pre.F ∨
      (stateAt S (fun n => (P n).toFGPolicy) run.2 hn v i).fg.toStore.Anc pre.F X := by
  exact selected_finalized_pair_compatible S P run hn v i hi hv hcol hh hb
    hB hX hZ hF hXF (hkeep.trans hcache).symm

end Consensus.Goldilocks.Dynasty
end
