module
public import ConsensusLean.Dynamic.Spec.Shape
public import ConsensusLean.Dynamic.Statements
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus

theorem mass_unit {V : Type} (A : Finset V) : mass unit A = A.card := by
  simp [mass, unit]

theorem total_unit {V : Type} [Fintype V] : total (unit : Weight V) = Fintype.card V := by
  simp [total, mass_unit]

end Consensus

namespace Consensus.Valset
noncomputable section
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V]
variable {S : WSystem V}

omit [Fintype V] [DecidableEq V] in
theorem default_unitWeights (S : WSystem V)
    (h : ∀ r v i, S.weights r v i = {}) : UnitWeights S := by
  refine ⟨unitSnapshot V, rfl, ?_⟩
  intro r v i
  rw [h]
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro g p hp
    have he : p = unitSnapshot V := hp
    subst p
    rfl
  · intro p q hpq
    exact False.elim hpq

omit [DecidableEq V] in
theorem card_slot : Fintype.card (Slot V) = Fintype.card V := Fintype.card_fin _

omit [DecidableEq V] in
theorem pull_ones (e : Slot V ≃ V) : pull e (fun _ => 1) = fun _ => 1 := by
  rfl

omit [DecidableEq V] in
theorem pull_reindex (e : Slot V ≃ V) (w : Weight V) : pull e (w ∘ e) = w := by
  funext v
  simp only [pull, Function.comp_apply, Equiv.apply_symm_apply]

omit [DecidableEq V] in
theorem mass_pull (e : Slot V ≃ V) (w : Weight (Slot V)) (A : Finset V) :
    mass (pull e w) A = mass w (A.map e.symm.toEmbedding) := by
  simp only [mass, pull, Finset.sum_map, Equiv.toEmbedding_apply]

omit [DecidableEq V] in
theorem total_pull (e : Slot V ≃ V) (w : Weight (Slot V)) :
    total (pull e w) = total w := by
  rw [total, mass_pull]
  simp only [Equiv.toEmbedding, Finset.map_univ_equiv, total]

/-- With at least four slots and positive total, some slot carries less than a third. -/
theorem exists_light {n : Nat} (w : Weight (Fin n)) (hn : 4 ≤ n) (hw : 0 < total w) :
    ∃ v, 3 * w v < total w := by
  by_contra hall
  push Not at hall
  have hsum : n * total w ≤ 3 * total w := by
    have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin n)) (fun v => 3 * w v) (total w)
      (fun v _ => hall v)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
      ← Finset.mul_sum] at this
    exact this
  have : 4 * total w ≤ 3 * total w := (Nat.mul_le_mul_right _ hn).trans hsum
  omega

/-- With at least five slots all carrying stake, some slot outside a set of at most two is
light: at most two slots reach a third. -/
theorem exists_light_outside {n : Nat} (w : Weight (Fin n)) (hn : 5 ≤ n) (hpos : ∀ v, 0 < w v)
    (T : Finset (Fin n)) (hT : T.card ≤ 2) : ∃ v ∉ T, 3 * w v < total w := by
  classical
  by_contra hall
  push Not at hall
  have hout : 3 ≤ (Finset.univ \ T).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq hout
  have hheavy : 3 * total w ≤ 3 * mass w U := by
    have := Finset.card_nsmul_le_sum U (fun v => 3 * w v) (total w)
      (fun v hv => hall v (Finset.mem_sdiff.mp (hU hv)).2)
    simp only [hUc, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum] at this
    exact this
  obtain ⟨u, hu⟩ : ∃ u, u ∉ U := by
    by_contra hnone
    push Not at hnone
    have : U = Finset.univ := Finset.eq_univ_of_forall hnone
    rw [this, Finset.card_univ, Fintype.card_fin] at hUc
    omega
  have hsplit : mass w U + w u ≤ total w := by
    have hsub : insert u U ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.sum_le_sum_of_subset (f := w) hsub
    rw [Finset.sum_insert hu] at this
    unfold total mass
    omega
  have := hpos u
  omega

omit [DecidableEq V] in
/-- Faulting only the validator of a light slot meets the one-third and two-thirds bounds. -/
theorem below_light (e : Slot V ≃ V) (w : Weight (Slot V)) {v : Slot V}
    (hv : 3 * w v < total w) :
    Below (pull e w) {e v} (1 / 3) ∧ Below (pull e w) {e v} (2 / 3) := by
  have htot : total (pull e w) = total w := total_pull e w
  have hmass : mass (pull e w) {e v} = w v := by
    simp [mass, pull]
  have hpos : 0 < total w := by omega
  have hq : (w v : ℚ) * 3 < total w := by exact_mod_cast (by omega : w v * 3 < total w)
  have hpos' : (0 : ℚ) < total w := by exact_mod_cast hpos
  refine ⟨⟨htot ▸ hpos, ?_⟩, ⟨htot ▸ hpos, ?_⟩⟩ <;> rw [hmass, htot] <;> linarith

theorem ordered_through (pre : CommittedLog) (x t : Nat)
    (h : LogOrdered (pre ++ [.request x t])) : EpochsThrough pre t := by
  have hp := List.pairwise_append.mp h
  intro e he
  exact hp.2.2 e he (.request x t) (by simp)

theorem ordered_request_prefix (before rest : CommittedLog) (y ty : Nat)
    (h : LogOrdered (before ++ .request y ty :: rest)) :
    LogOrdered (before ++ [.request y ty]) := by
  have hp : before ++ [.request y ty] <+: before ++ .request y ty :: rest :=
    ⟨rest, by simp⟩
  exact h.sublist hp.sublist
omit [DecidableEq V] in
theorem event_observed {I : Interface S}
    (B : ExecutionBinding S I) (r : S.Run) (v : V) (i : Nat)
    (e : TestEvent V) (h : B.eligibleTest r v i e) : e ∈ I.events r v i :=
  (B.eventsExact r v i e).2 h

omit [DecidableEq V] in
theorem observed_event {I : Interface S}
    (B : ExecutionBinding S I) (r : S.Run) (v : V) (i : Nat)
    (e : TestEvent V) (h : e ∈ I.events r v i) : B.eligibleTest r v i e :=
  (B.eventsExact r v i e).1 h

/-- Full-epoch slack covers a request included anywhere in its stamped epoch.
This converts clocks only; finality recurrence is a separate obligation. -/
theorem epoch_clock (t due E : Nat) (Δ stable : Time) (ht : t ≤ due)
    (hs : (t * E : Nat) * Δ ≤ stable) :
    ((due + 1) * E : Nat) * Δ ≤ stable + ((due - t) * E + E : Nat) * Δ := by
  have hn : (due + 1) * E = t * E + ((due - t) * E + E) := by
    have he := congrArg (fun n => n * E) (Nat.sub_add_cancel ht)
    simp only [Nat.add_mul] at he ⊢
    omega
  rw [hn, Nat.cast_add, add_mul]
  exact add_le_add hs (le_refl _)
theorem EngineReadouts.consumed_zero {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] {F : Shape.WChainShapeFamily O Info}
    (R : EngineReadouts F V) (r : (Shape.WSys F V).Run) (v : V) :
    R.consumed r v 0 = ∅ := rfl

theorem EngineReadouts.consumed_unrelated {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] {F : Shape.WChainShapeFamily O Info}
    (R : EngineReadouts F V) (r : (Shape.WSys F V).Run) (v : V) (i : Nat)
    (e : Model.Event V (Model.protoOf (Shape.compiled (Shape.unweighted F)) r.1).Object)
    (event : r.2.events[i]? = some e) (other : e.node ≠ v) :
    R.consumed r v (i + 1) = ∅ := by
  simp only [EngineReadouts.consumed, event]
  split
  · contradiction
  · rfl

/-- Realizability is a separate weighted obligation: stock fit/tolerance alone
cannot imply it for arbitrary policies (a single weighted whale may preclude a
faulty-and-honest clean witness). Do not advertise such a sufficiency theorem. -/
theorem dynamic_regimes_of_obligations {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info]
    (F : DynamicShapeAdapter O Info V) (K : CapabilityContract Blocks.ProgressReq)
    (h : DynamicShapeObligations F K) : Review.DynamicRegimesRealizable F K.base := h.active


end
/-- A horizon fault budget gives the pair budget at every look-ahead: both members of
each test are below one third at the horizon, every look-ahead is clamped to the
horizon, and faults only grow. -/
theorem pairBudget_of_horizonBudget {V : Type} [Fintype V] {S : WSystem V}
    {I : Interface S} {r : S.Run}
    (h : HorizonBudget S I r) (ahead : Time) : PairBudget S I ahead r := by
  intro v i hi hv a b hab
  left
  obtain ⟨⟨hpos, hlt⟩, -⟩ := h v i hi hv a b hab
  refine ⟨hpos, ?_⟩
  have hsub : (S.pt r).faultyAt ((S.pt r).lookAhead ahead ((S.trace r).cutTime i)) ⊆
      (S.pt r).faultyAt (S.pt r).horizon :=
    (S.pt r).faultyAt_mono (min_le_right _ _)
  have hm : (mass a.snapshot.weights
      ((S.pt r).faultyAt ((S.pt r).lookAhead ahead ((S.trace r).cutTime i))) : ℚ) ≤
      mass a.snapshot.weights ((S.pt r).faultyAt (S.pt r).horizon) := by
    exact_mod_cast Finset.sum_le_sum_of_subset hsub
  have ht : (0 : ℚ) < total a.snapshot.weights := by exact_mod_cast hpos
  linarith

end Consensus.Valset
end
