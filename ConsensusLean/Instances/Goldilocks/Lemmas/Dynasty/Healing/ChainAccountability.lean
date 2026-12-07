module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Compatibility
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedAccountable
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
section NativeAccountability
open ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V]
  (S : Setup) (P : ∀ n, PolicyConfig n)
  (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
  (hn : 1 ≤ Fintype.card V)

/-- The shared snapshot belongs to accepted certificates on these exact two
stored ancestries, not merely to two equal weight functions. -/
def nativeChainShared (y : Fin (Fintype.card V)) (i : Nat)
    (z : Fin (Fintype.card V)) (k : Nat)
    (X W : (goldilocksNode (S.params (Model.pubOf run.1) hn)).Blk)
    (p : Snapshot (Fin (Fintype.card V))) : Prop :=
  let a := ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg
  let b := ((Simulation.nativeTrace S (fun n => (P n).toFGPolicy) run.2 hn).state z k).fg
  let E := FGExecution.dynasty { (S.params (Model.pubOf run.1) hn).toParams.fg with
    registry := policyRegistry (P _).toFGPolicy }
  ∃ pair pair' Q Q' r j,
    SelectedCountedQuorum E ((a.chains X.root).map (Store.blockView AsChainShape.encodeAC))
      pair j ((a.σ X.root).F) Q ∧
    SelectedCountedQuorum E ((b.chains W.root).map (Store.blockView AsChainShape.encodeAC))
      pair' j r Q' ∧
    (p = pair.1 ∨ p = pair.2) ∧ (p = pair'.1 ∨ p = pair'.2)

set_option backward.isDefEq.respectTransparency false in
private theorem nativeEvidenceBelow (hv : run.2.ExecutionValid)
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (y z : Fin (Fintype.card V)) (i k : Nat) (t : Time) (ht : 0 ≤ t)
    (hi : ∀ q < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t)
    {X W : (goldilocksNode (S.params (Model.pubOf run.1) hn)).Blk}
    (hX : X ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.tree)
    (p : Snapshot (Fin (Fintype.card V))) (hs : nativeChainShared S P run hn y i z k X W p)
    (bad : Finset (Fin (Fintype.card V)))
    (he : ∀ v ∈ bad,
      ∃ a ∈ BlockFinality.ChainAtts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) y i X ∪
        BlockFinality.ChainAtts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) z k W,
      ∃ b ∈ BlockFinality.ChainAtts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) y i X ∪
        BlockFinality.ChainAtts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) z k W,
        a.val = v ∧ FG.slashable a b) :
    3 * mass p.weights bad < total p.weights := by
  classical
  let policy := fun n => (P n).toFGPolicy
  obtain ⟨pair, pair', Q, Q', r, j, hc, _, hp, _⟩ := hs
  rw [projectedTrace_state, Simulation.project_eq] at hX
  have budget := native_heldCounted_budget S P run hn hv hb.1 y i t ht
    (by simpa only [projectedTrace_time] using hi) hy
    ((heldCounted_iff _ _ _ _ _ _).mpr ⟨X, hX, hc⟩)
  rw [QuorumFamily.installed_budget] at budget
  have below : Valset.Below p.weights
      ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) (1 / 3) := by
    rcases hp with rfl | rfl
    exacts [budget.1, budget.2]
  have sub : bad ⊆ ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) := by
    intro v hvb
    by_contra hf
    have honest : run.2.key v ∉ run.2.faultyAt run.2.horizon := by
      simpa only [Finset.mem_map_equiv, Equiv.symm_symm] using hf
    have safe := run.2.honestNeverSlashed hv
      (Guard.engine_guardIdle S policy run.2 hv) (run.2.key v) run.2.horizon honest
    obtain ⟨a, ha, b, hb, hav, hab⟩ := he v hvb
    have heldAtt (att : FG.Att (Fintype.card V))
        (hat : att ∈ BlockFinality.ChainAtts (projectedTrace S policy run.2 hn) y i X ∪
          BlockFinality.ChainAtts (projectedTrace S policy run.2 hn) z k W) :
        ∃ w n, n ≤ run.2.events.length ∧ run.2.cutTime n ≤ run.2.horizon ∧
          AsChainShape.attObj att ∈ run.2.ViewIdx w n := by
      rcases hat with ⟨B, hB, _, haB⟩ | ⟨B, hB, _, haB⟩
      · have hheld := projectedTrace_tree_subset_engine_horizon S policy run.2 hn y i hB
        exact ⟨run.2.key y, _, le_rfl,
          ((Model.sysOf_laws AsChainShape.schema _ V).trace run hv).cutTime_le_horizon _ le_rfl,
          Simulation.held_att_in_view_at S policy run.2 hn _ _ hheld haB⟩
      · have hheld := projectedTrace_tree_subset_engine_horizon S policy run.2 hn z k hB
        exact ⟨run.2.key z, _, le_rfl,
          ((Model.sysOf_laws AsChainShape.schema _ V).trace run hv).cutTime_le_horizon _ le_rfl,
          Simulation.held_att_in_view_at S policy run.2 hn _ _ hheld haB⟩
    have hsigner (att : FG.Att (Fintype.card V)) (h : att.val = v) :
        run.2.signerOf (AsChainShape.attObj att) = some (run.2.key v) := by
      simp [Model.Run.signerOf, AsChainShape.attObj, Model.Obj.signer?, Model.Obj.auth, h]
    exact safe ⟨_, heldAtt a ha, _, heldAtt b hb, hsigner a hav,
      hsigner b (hab.1.symm.trans hav),
      (Goldilocks.Simulation.conflictsIff_iff.mp
        Goldilocks.Simulation.conflicts_iff S.vote _ _ _).mpr ⟨a, b, rfl, rfl, hab⟩⟩
  have hm : mass p.weights bad ≤ mass p.weights
      ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) :=
    Finset.sum_le_sum_of_subset sub
  have hmQ : (mass p.weights bad : ℚ) ≤ mass p.weights
      ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) := by exact_mod_cast hm
  have bound : (3 : ℚ) * mass p.weights bad < total p.weights := by linarith [below.2]
  exact_mod_cast bound

set_option backward.isDefEq.respectTransparency false in
private theorem nativeEvidence (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run)
    (y z : Fin (Fintype.card V)) (i k : Nat) (t u : Time) (ht : 0 ≤ t)
    (hi : ∀ q < i, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ t)
    (hy : run.2.key y ∉ run.2.faultyAt t) (hu : 0 ≤ u)
    (hk : ∀ q < k, (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).time q ≤ u)
    (hz : run.2.key z ∉ run.2.faultyAt u)
    {X F W : (goldilocksNode (S.params (Model.pubOf run.1) hn)).Blk}
    (hX : X ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.tree)
    (hF : F ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.tree)
    (hFr : F.root =
      (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.σ X.root).F)
    (hW : W ∈ ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state z k).fg.tree)
    (hlt : (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state y i).fg.σ X.root).hF <
      (((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).state z k).fg.σ W.root).h)
    (hoff : ¬ Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
      (fun t => {v | run.2.key v ∉ run.2.faultyAt t})) F W) :
    ∃ p bad, nativeChainShared S P run hn y i z k X W p ∧
      total p.weights ≤ 3 * mass p.weights bad ∧
      ∀ v ∈ bad,
        ∃ a ∈
          BlockFinality.ChainAtts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) y i X ∪
          BlockFinality.ChainAtts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) z k W,
        ∃ b ∈
          BlockFinality.ChainAtts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) y i X ∪
          BlockFinality.ChainAtts (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) z k W,
          a.val = v ∧ FG.slashable a b := by
  classical
  let policy := fun n => (P n).toFGPolicy
  let tr := projectedTrace S policy run.2 hn
  let H := fun t => {v | run.2.key v ∉ run.2.faultyAt t}
  have subA : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨y, i, t, ht, hi, hy, h⟩
  have subB : (tr.state z k).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨z, k, u, hu, hk, hz, h⟩
  have inj := Simulation.projectedTrace_honest_blocks_root_injective S policy run.2 hn hv hcol
  have ha := Simulation.nativeTrace_store_reachable S policy run.2 hn y i
  have hb' := Simulation.nativeTrace_store_reachable S policy run.2 hn z k
  have state (v : Fin (Fintype.card V)) (q : Nat) :
      ((projectedTrace S policy run.2 hn).state v q).fg =
        ((Simulation.nativeTrace S policy run.2 hn).state v q).fg.toStore := by
    rw [projectedTrace_state, Simulation.project_eq]
  have off : ∀ Y ∈ ((Simulation.nativeTrace S policy run.2 hn).state z k).fg.tree,
      ((Simulation.nativeTrace S policy run.2 hn).state z k).fg.toStore.Anc Y W →
      Y.root ≠ F.root := by
    intro Y hY hYW he
    have hY' : Y ∈ (tr.state z k).fg.tree := by
      change Y ∈ ((projectedTrace S policy run.2 hn).state z k).fg.tree
      rw [state]
      exact hY
    have eq : Y = F := inj (subB hY') (subA hF) he
    subst Y
    apply hoff
    apply Anc.mono subB
    change Anc ((projectedTrace S policy run.2 hn).state z k).fg.tree F W
    rw [state]
    exact hYW
  change X ∈ ((projectedTrace S policy run.2 hn).state y i).fg.tree at hX
  rw [state] at hX
  rw [state] at hFr hW
  rw [state, state] at hlt
  obtain ⟨r, pair, pair', Q, Q', hc, hd, votes⟩ :=
    (store_execution ha).finalized_counted_crossing (store_execution hb')
      (Store.tree_coherent ha).2.2 (Store.tree_coherent hb').2.2 hX hFr hW hlt off
  simp only [store_execution_chains, store_execution_embed] at hc hd
  have heldA : HeldCounted AsChainShape.encodeAC
      ((Simulation.nativeTrace S policy run.2 hn).state y i).fg pair Q _ _ :=
    (heldCounted_iff _ _ _ _ _ _).mpr ⟨X, hX, hc⟩
  have heldB : HeldCounted AsChainShape.encodeAC
      ((Simulation.nativeTrace S policy run.2 hn).state z k).fg pair' Q' _ _ :=
    (heldCounted_iff _ _ _ _ _ _).mpr ⟨W, hW, hd⟩
  have compat := native_heldCounted_compatible S P run hn hv hcol hb
    y z i k t u ht hi hy hu hk hz heldA heldB
  obtain ⟨p, hp, hp'⟩ := (QuorumFamily.installed_compatible pair pair').mp compat
  have qa := heldCounted_quorum ha heldA
  have qb := heldCounted_quorum hb' heldB
  let cfg : Cfg (Fintype.card V) Unit := ⟨0, 0, pair.1, pair.2, pair.2, ()⟩
  let cfg' : Cfg (Fintype.card V) Unit := ⟨0, 0, pair'.1, pair'.2, pair'.2, ()⟩
  have qa' := (congrFun (QuorumFamily.installed_quorum cfg) Q).mp qa
  have qb' := (congrFun (QuorumFamily.installed_quorum cfg') Q').mp qb
  have qp : quorum p Q := by
    rcases hp with rfl | rfl
    exacts [qa'.1, qa'.2]
  have qp' : quorum p Q' := by
    rcases hp' with rfl | rfl
    exacts [qb'.1, qb'.2]
  have margin := quorum_intersection p Q Q' qp qp'
  have lower : total p.weights ≤ 3 * mass p.weights (Q ∩ Q') := by omega
  refine ⟨p, Q ∩ Q', ⟨pair, pair', Q, Q', r, _, hc, hd, hp, hp'⟩, lower, ?_⟩
  intro v hvQ
  obtain ⟨a, ha', b, hb'', hav, hab⟩ := votes v hvQ
  refine ⟨a, Or.inl ?_, b, Or.inr ?_, hav, hab⟩
  · change ∃ Y ∈ ((projectedTrace S policy run.2 hn).state y i).fg.tree,
      ((projectedTrace S policy run.2 hn).state y i).fg.Anc Y X ∧ a ∈ Y.fgPayload
    rw [state]
    exact ha'
  · change ∃ Y ∈ ((projectedTrace S policy run.2 hn).state z k).fg.tree,
      ((projectedTrace S policy run.2 hn).state z k).fg.Anc Y W ∧ b ∈ Y.fgPayload
    rw [state]
    exact hb''

/-- The native registry-indexed run supplies evidence and its exclusion budget
for the same captured snapshot, without stock replay or an honest quorum. -/
theorem nativeChainAccountabilityFacts (hv : run.2.ExecutionValid) (hcol : ¬ run.2.HashCollision)
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S P) run) (b : Time) :
    Healing.Growing.ChainAccountabilityFacts
      (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn)
      (fun t => {v | run.2.key v ∉ run.2.faultyAt t}) b
      (fun p : Snapshot (Fin (Fintype.card V)) => p.weights)
      (nativeChainShared S P run hn) where
  evidence := by
    intro y z i k t u ht _ hi hy hu _ hk hz X hX F hF hFr W hW hlt hoff
    exact nativeEvidence S P run hn hv hcol hb y z i k t u ht hi hy hu hk hz
      hX hF hFr hW hlt hoff
  budget := by
    intro y z i k t u ht _ hi hy _ _ _ _ X hX W _ p hs bad he
    exact nativeEvidenceBelow S P run hn hv hb y z i k t ht hi hy hX p hs bad he

end NativeAccountability
end Consensus.Goldilocks.Dynasty
end
