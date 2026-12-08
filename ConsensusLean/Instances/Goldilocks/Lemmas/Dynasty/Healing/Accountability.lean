module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.ClientHistory
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.Conviction
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Acceptance
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.FG.Execution

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open Consensus.Goldilocks.Dynasty.Simulation (stateAt)

/-- Every reader's held micro-state is contained in the actual event-end
engine tree. The projection forgets bookkeeping; it does not identify the
intermediate state with the event boundary. -/
theorem projectedTrace_tree_subset_engine_end {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V} (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (y : Fin (Fintype.card V)) {i j : Nat}
    {e : Model.Event V
        (Model.protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e)
    (hj : j ≤ (Simulation.timedCutsAt S epochOf rho hn e.node i).length) :
    ((projectedTrace S epochOf rho hn).state y
        (Simulation.nativeCutMap S epochOf rho hn i + j)).fg.tree ⊆
      (stateAt S epochOf rho hn (rho.key y) (i + 1)).fg.tree := by
  classical
  rw [projectedTrace_state, Simulation.project_eq,
    Simulation.nativeTrace_micro S epochOf rho hn he j hj
      (Simulation.nativeTrace_state_boundary S epochOf rho hn i)]
  split
  · rename_i h
    have hm := Simulation.timedMicroState_tree_mono S epochOf rho hn (rho.key y) i
      (show j ≤ (Simulation.timedCutsAt S epochOf rho hn (rho.key y) i).length by
        simpa only [← h] using hj)
    rw [Simulation.timedMicroState_end] at hm
    exact hm
  · exact Simulation.stateAt_tree_mono S epochOf rho hn (rho.key y) (Nat.le_succ i)

/-- Flattened indices beyond the last event are covered as well: absent
labels retain the preceding tree, and every real post-state is bounded. -/
theorem projectedTrace_tree_subset_engine_horizon {V : Type} [Fintype V] [DecidableEq V]
    {E : Env V} (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (y : Fin (Fintype.card V)) (k : Nat) :
    ((projectedTrace S epochOf rho hn).state y k).fg.tree ⊆
      (stateAt S epochOf rho hn (rho.key y) rho.events.length).fg.tree := by
  classical
  rw [projectedTrace_state, Simulation.project_eq]
  induction k with
  | zero =>
    rw [Trace.state, Simulation.nativeTrace_init_eq]
    exact Simulation.stateAt_tree_mono S epochOf rho hn (rho.key y) (Nat.zero_le _)
  | succ k ih =>
    rw [Trace.state]
    split
    · rename_i h
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h.2
      obtain ⟨i, j, e, he, hj, hk, hnode⟩ := Simulation.nativeTrace_origin S epochOf rho hn hc
      have hkey : e.node = rho.key y := by
        exact (rho.key.apply_symm_apply e.node).symm.trans
          (congrArg rho.key (hnode.symm.trans h.1))
      have hi : i < rho.events.length := (List.getElem?_eq_some_iff.mp he).1
      have hend := Simulation.timedMicroState_tree_mono S epochOf rho hn e.node i
        (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp hj).1)
      rw [Simulation.timedMicroState_end] at hend
      rw [Simulation.nativeTrace_post_eq]
      have ha := Simulation.nativeAddress_at S epochOf rho hn he
        (List.getElem?_eq_some_iff.mp hj).1
      rw [← hk] at ha
      simp only [ha, he]
      rw [hkey] at hend ⊢
      exact hend.trans (Simulation.stateAt_tree_mono S epochOf rho hn (rho.key y) (by omega))
    · exact ih

/-- A snapshot used by an actual counted test excludes one-third evidence in
any two bounded views. The budget is the horizon budget for that same snapshot,
not an inferred equality of weight functions or an honest quorum premise. -/
theorem counted_snapshot_evidence_budget {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (u v : V) (i k : Nat)
    (hi : i ≤ run.2.events.length) (hk : k ≤ run.2.events.length)
    (hv : run.2.ExecutionValid)
    (hu : run.2.point.HonestAt u (run.2.cutTime i))
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S epochOf) run)
    {chain candidate : List (FGBlock (Fintype.card V))} {j : Nat}
    {cfg : Cfg (Fintype.card V) (canonicalRegistry (Fintype.card V) epochOf).App}
    {Q : Finset (Fin (Fintype.card V))}
    (hc : CountedAt { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := canonicalRegistry (Fintype.card V) epochOf } chain j cfg Q candidate)
    (hl : ParentLinked S.genesisRoot chain)
    (held : ∀ b ∈ chain, ∃ B ∈
      (stateAt S epochOf run.2 hn u i).fg.tree,
      Store.blockView AsChainShape.encodeAC B = b)
    (p : Snapshot (Fin (Fintype.card V))) (hp : Uses cfg p)
    (E : Finset (Fin (Fintype.card V)))
    (he : ∀ x ∈ E, run.2.key x ∈
      convicted run.2.Slashable (run.2.ViewIdx u i ∪ run.2.ViewIdx v k)) :
    3 * mass p.weights E < total p.weights := by
  classical
  have budgets := Simulation.countedAt_observation_budget S epochOf run hn u i hi hv hu hb.1
    hc hl held
  rw [QuorumFamily.installed_budget] at budgets
  have below : Valset.Below p.weights
      ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) (1 / 3) := by
    rcases hp with rfl | rfl
    exacts [budgets.1, budgets.2]
  have sub : E ⊆ (run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding := by
    intro x hx
    have fault : run.2.key x ∈ run.2.faultyAt run.2.horizon := by
      by_contra honest
      have safe := run.2.honestNeverSlashed hv
        (Guard.engine_guardIdle S epochOf run.2 hv)
        (run.2.key x) run.2.horizon honest
      have evidence := he x hx
      simp only [convicted, Finset.mem_filter, Finset.mem_univ, true_and] at evidence
      obtain ⟨a, ha, b, hb, has, hbs, slash⟩ := evidence
      have observed : ∀ o ∈ run.2.ViewIdx u i ∪ run.2.ViewIdx v k,
          ∃ w n, n ≤ run.2.events.length ∧ run.2.cutTime n ≤ run.2.horizon ∧
            o ∈ run.2.ViewIdx w n := by
        intro o ho
        rcases ho with ho | ho
        · exact ⟨u, i, hi,
            ((Model.sysOf_laws AsChainShape.schema _ V).trace run hv).cutTime_le_horizon i hi, ho⟩
        · exact ⟨v, k, hk,
            ((Model.sysOf_laws AsChainShape.schema _ V).trace run hv).cutTime_le_horizon k hk, ho⟩
      exact safe ⟨a, observed a ha, b, observed b hb, has, hbs, slash⟩
    exact Finset.mem_map.mpr ⟨run.2.key x, fault, by simp⟩
  have upper : mass p.weights E ≤ mass p.weights
      ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) :=
    Finset.sum_le_sum_of_subset sub
  have bound : (3 : ℚ) * mass p.weights E < total p.weights := by
    have upperQ : (mass p.weights E : ℚ) ≤ mass p.weights
        ((run.2.faultyAt run.2.horizon).map run.2.key.symm.toEmbedding) := by
      exact_mod_cast upper
    linarith [below.2]
  exact_mod_cast bound

/-- Earlier accountability branches are impossible under the observation
budget, even when the counted witness is not on either selected read path. -/
theorem held_badAt_excluded {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (u v : V) (i k : Nat)
    (hi : i ≤ run.2.events.length) (hk : k ≤ run.2.events.length)
    (hv : run.2.ExecutionValid)
    (hu : run.2.point.HonestAt u (run.2.cutTime i))
    (hb : Valset.FGObservationBudget _ (AsChainShape.interface S epochOf) run)
    {c d : List (FGBlock (Fintype.card V))} {j : Nat}
    (linked : ParentLinked S.genesisRoot c)
    (heldC : ∀ b ∈ c, ∃ B ∈
      (stateAt S epochOf run.2 hn u i).fg.tree,
      Store.blockView AsChainShape.encodeAC B = b)
    (heldD : ∀ b ∈ d, ∃ B ∈
      (stateAt S epochOf run.2 hn v k).fg.tree,
      Store.blockView AsChainShape.encodeAC B = b) :
    ¬ BadAt { (S.params (Model.pubOf run.1) hn).toParams.fg with
      registry := canonicalRegistry _ epochOf } c d j := by
  intro bad
  obtain ⟨a, b, pa, pb, qa, qb, E, cc, cd, hc, _, _, _, ua, _, _, _, rfl,
    _, _, evidence, margin⟩ := (badAt_iff _ _ _ _).mp bad
  have budget := counted_snapshot_evidence_budget S epochOf run hn u v i k hi hk hv hu hb
    hc linked heldC pa ua E (fun x hx =>
      Simulation.evidence_convicts S epochOf run.2 hn u v i k
        heldC heldD (evidence x hx))
  change 2 * ((2 * total pa.weights + 2) / 3) - total pa.weights ≤ mass pa.weights E at margin
  have arithmetic : ∀ n m : Nat, 3 * m < n → 2 * ((2 * n + 2) / 3) - n ≤ m → False := by
    omega
  exact arithmetic (total pa.weights) (mass pa.weights E) budget margin

/-- Payload evidence in either held tree convicts the actual validator key.
Restricting those trees to `ChainAtts` only strengthens this hypothesis. -/
theorem held_payload_evidence_convicts {V : Type} [Fintype V] [DecidableEq V]
    (S : Setup) (epochOf : Nat → Nat)
    (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
    (hn : 1 ≤ Fintype.card V) (u v : V) (i k : Nat)
    {x : Fin (Fintype.card V)} {a b : FG.Att (Fintype.card V)}
    (ha : (∃ B ∈ (stateAt S epochOf run.2 hn u i).fg.tree, a ∈ B.fgPayload) ∨
      (∃ B ∈ (stateAt S epochOf run.2 hn v k).fg.tree, a ∈ B.fgPayload))
    (hb : (∃ B ∈ (stateAt S epochOf run.2 hn u i).fg.tree, b ∈ B.fgPayload) ∨
      (∃ B ∈ (stateAt S epochOf run.2 hn v k).fg.tree, b ∈ B.fgPayload))
    (hx : a.val = x) (slash : FG.slashable a b) :
    run.2.key x ∈ convicted run.2.Slashable (run.2.ViewIdx u i ∪ run.2.ViewIdx v k) := by
  classical
  have observed : ∀ att : FG.Att (Fintype.card V),
      ((∃ B ∈ (stateAt S epochOf run.2 hn u i).fg.tree, att ∈ B.fgPayload) ∨
        (∃ B ∈ (stateAt S epochOf run.2 hn v k).fg.tree, att ∈ B.fgPayload)) →
      AsChainShape.attObj att ∈ run.2.ViewIdx u i ∪ run.2.ViewIdx v k := by
    intro att h
    rcases h with ⟨B, hB, hatt⟩ | ⟨B, hB, hatt⟩
    · exact Or.inl (Simulation.held_att_in_view_at S epochOf run.2 hn u i hB hatt)
    · exact Or.inr (Simulation.held_att_in_view_at S epochOf run.2 hn v k hB hatt)
  have hbx : b.val = x := slash.1.symm.trans hx
  simp only [convicted, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨AsChainShape.attObj a, observed a ha, AsChainShape.attObj b, observed b hb, ?_, ?_, ?_⟩
  · simp [Model.Run.signerOf, AsChainShape.attObj, Model.Obj.signer?, Model.Obj.auth, hx]
  · simp [Model.Run.signerOf, AsChainShape.attObj, Model.Obj.signer?, Model.Obj.auth, hbx]
  · exact (Goldilocks.Simulation.conflictsIff_iff.mp
      Goldilocks.Simulation.conflicts_iff S.vote _ _ _).mpr ⟨a, b, rfl, rfl, slash⟩

end Consensus.Goldilocks.Dynasty
end
