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

private theorem markerPrefixes_append (L : CommittedLog) (e : Entry) :
    markerPrefixes (L ++ [e]) = markerPrefixes L ++
      (match e with | .handoff _ _ => [L ++ [e]] | _ => []) := by
  unfold markerPrefixes
  simp only [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  have he : (List.range L.length).filterMap (fun n =>
      match ((L ++ [e])[n]? : Option Entry) with
      | some (Entry.handoff _ _) => some ((L ++ [e]).take (n + 1))
      | _ => none) =
    (List.range L.length).filterMap (fun n =>
      match (L[n]? : Option Entry) with
      | some (Entry.handoff _ _) => some (L.take (n + 1))
      | _ => none) := by
    apply List.filterMap_congr
    intro n hn
    have hn' := List.mem_range.mp hn
    rw [List.getElem?_append_left hn']
    rw [List.take_append_of_le_length (by omega)]
  apply congrArg₂ List.append he
  cases e <;> simp

theorem markerPrefixes_length (L : CommittedLog) :
    (markerPrefixes L).length = markers L := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L e ih =>
    rw [markerPrefixes_append]
    cases e <;> simp [markers, List.filter_append, ih]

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
theorem event_observed {M : Policy (Slot V)} {I : Interface S}
    (B : ExecutionBinding S M I) (r : S.Run) (v : V) (i : Nat)
    (e : TestEvent V) (h : B.eligibleTest r v i e) : e ∈ I.events r v i :=
  (B.eventsExact r v i e).2 h

omit [DecidableEq V] in
theorem observed_event {M : Policy (Slot V)} {I : Interface S}
    (B : ExecutionBinding S M I) (r : S.Run) (v : V) (i : Nat)
    (e : TestEvent V) (h : e ∈ I.events r v i) : B.eligibleTest r v i e :=
  (B.eventsExact r v i e).1 h

omit [DecidableEq V] in
/-- Saturated take cannot invent a counting candidate after the last block,
even when the full divergent path installs the proposed source. -/
theorem accountability_end_not_candidate (M : Policy V) (I : Interface S)
    (r : S.Run) (path other : Ledger) (source : CommittedLog) :
    ¬ ∃ k, k = path.length ∧ k < path.length ∧
      ¬ path.take (k + 1) <+: other ∧ source ∈ M.installed (I.commitLog r (path.take k)) := by
  rintro ⟨k, rfl, h, _⟩
  exact (Nat.lt_irrefl _ h)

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
omit [Fintype V] in
theorem entrant_not_at_capture (P : Policy V) (Q : P.Serves) (C : CommittedLog) :
    ¬ InstalledLater Q C C := by
  rintro ⟨mid, h, f, suffix, he, _⟩
  have := congrArg List.length he
  simp only [List.length_append, List.length_singleton] at this
  omega

omit [Fintype V] in
theorem entrant_after_install (P : Policy V) (Q : P.Serves) (pre L : CommittedLog)
    (x t h f : Nat) (hx : ¬ P.departure x) (hc : ExactCapture P Q pre x t L)
    (effect : Q.reflects x (P.snapshot L).2)
    (hi : Q.installation L L h f) : Processed P Q pre x t L (L ++ [.handoff h f]) := by
  rw [Processed, ite_eq_right hx]
  exact ⟨L, [], hc, by simp, ⟨[], h, f, [], by simp, by simpa using hi⟩, fun _ => effect⟩

omit [Fintype V] in
/-- Structural processing has semantic force; removing a handoff or replacing
reflection by an arbitrary reported table cannot establish this lemma. -/
theorem processed_effect (P : Policy V) (Q : P.Serves) (pre : CommittedLog)
    (x : Tx) (t : Nat) (mid : CommittedLog) (h f : Nat) (suffix : CommittedLog)
    (departure : P.departure x)
    (fresh : Fresh P pre x) (due : Q.due pre x t ≤ h) (gate : Q.finalizedGate x t ≤ f)
    (assigned : Q.assigned (pre ++ [.request x t] ++ mid) x h f)
    (first : ∀ before h' f' after, mid = before ++ .handoff h' f' :: after →
      ¬ Q.assigned (pre ++ [.request x t] ++ before) x h' f')
    (before : ¬ Q.superseded (pre ++ [.request x t]) x mid)
    (after : ¬ Q.superseded (pre ++ [.request x t] ++ mid ++ [.handoff h f]) x suffix) :
    Q.reflects x (P.snapshot
      ((pre ++ [.request x t] ++ mid ++ [.handoff h f]) ++ suffix)).2 :=
  Q.persists _ x suffix
    (Q.effect pre x t mid h f departure fresh due gate assigned first before) after

omit [Fintype V] in
/-- Reflection starts at the exact entrant capture and persists through later
governing sources, including sources produced after that capture retires. -/
theorem entrant_effect_persists (P : Policy V) (Q : P.Serves) (pre pending mid tail : CommittedLog)
    (x t hc fc h f : Nat) (entrant : ¬ P.departure x) (fresh : Fresh P pre x)
    (due : Q.due pre x t ≤ hc) (gate : Q.finalizedGate x t ≤ fc)
    (assigned : Q.assigned (pre ++ [.request x t] ++ pending) x hc fc)
    (first : ∀ before h' f' after, pending = before ++ .handoff h' f' :: after →
      ¬ Q.assigned (pre ++ [.request x t] ++ before) x h' f')
    (before : ¬ Q.superseded (pre ++ [.request x t]) x pending)
    (between : ¬ Q.superseded (pre ++ [.request x t] ++ pending ++ [.handoff hc fc]) x mid)
    (installed : Q.installation (pre ++ [.request x t] ++ pending ++ [.handoff hc fc])
      (pre ++ [.request x t] ++ pending ++ [.handoff hc fc] ++ mid) h f)
    (after : ¬ Q.superseded (pre ++ [.request x t] ++ pending ++ [.handoff hc fc]) x tail) :
    Q.reflects x (P.snapshot
      ((pre ++ [.request x t] ++ pending ++ [.handoff hc fc]) ++ tail)).2 :=
  Q.persists _ x tail
    (Q.entrantEffect pre x t pending hc fc mid h f entrant fresh due gate assigned first
      before between installed) after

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
    [DecidableEq Info] [Countable Info] (C : Advertisement V)
    (F : DynamicShapeAdapter O Info V C) (K : CapabilityContract Blocks.ProgressReq)
    (h : DynamicShapeObligations C F K) : Review.DynamicRegimesRealizable C F K.base := h.active

omit [Fintype V] in
theorem unauthorized_inert (P : Policy V) (s : P.State × List (Option V × Nat)) (x t : Nat)
    (h : ¬ P.authorized x) : P.step s (.request x t) = s := by
  simp [Policy.step, h]

omit [Fintype V] in
theorem replay_inert (P : Policy V) (s : P.State × List (Option V × Nat)) (x t : Nat)
    (h : P.replayKey x ∈ s.2) : P.step s (.request x t) = s := by
  simp [Policy.step, h]

def Policy.unit (V : Type) : Policy V where
  State := Unit
  init := ()
  request _ _ _ := ()
  handoff _ _ _ := ()
  captured _ := Consensus.unit
  authorized _ := False
  owner _ := none
  nonce := id
  installedPair _ := ⟨[], []⟩

omit [Fintype V] in
theorem unit_snapshot (L : CommittedLog) : (Policy.unit V).snapshot L = (markers L + 1, unit) := by
  rfl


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
