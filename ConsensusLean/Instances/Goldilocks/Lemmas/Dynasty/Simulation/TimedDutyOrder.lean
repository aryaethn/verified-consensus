module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEngineSigns
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDutiesCuts

public section

/-! # Exact native duty offsets

The engine duty index orders complete cut prefixes, rather than only the
events containing them. This is the order needed by delayed admissions.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Guard
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem dutiesCuts_getElem?_duty (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    {p : Nat} {d} (hp : ds[p]? = some d)
    {q : Nat} {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hq : (dutyCuts S epochOf rho hn v (rho.runDuties v nd (ds.take p)).1 d)[q]? = some c) :
    (dutiesCuts S epochOf rho hn v nd ds)[(dutiesCuts S epochOf rho hn v nd (ds.take p)).length +
        q]? =
      some c := by
  have he : ds = ds.take p ++ d :: ds.drop (p + 1) :=
    by
      have h := List.take_append_drop p ds
      rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hp).1,
        (List.getElem?_eq_some_iff.mp hp).2] at h
      exact h.symm
  conv_lhs => arg 1; rw [he, dutiesCuts_append, dutiesCuts_cons]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hq).1]
  exact hq

omit [DecidableEq V] in
/-- Recover the duty and its exact native prefix from a cut's position in
the duty fold. Empty duties do not consume a cut position. -/
theorem dutiesCuts_origin (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    {q : Nat} {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hq : (dutiesCuts S epochOf rho hn v nd ds)[q]? = some c) :
    ∃ p d r, ds[p]? = some d ∧
      (dutyCuts S epochOf rho hn v (rho.runDuties v nd (ds.take p)).1 d)[r]? = some c ∧
      q = (dutiesCuts S epochOf rho hn v nd (ds.take p)).length + r := by
  induction ds generalizing nd q with
  | nil => rw [dutiesCuts_nil] at hq; simp at hq
  | cons d ds ih =>
    rw [dutiesCuts_cons] at hq
    by_cases hlt : q < (dutyCuts S epochOf rho hn v nd d).length
    · rw [List.getElem?_append_left hlt] at hq
      refine ⟨0, d, q, rfl, ?_, ?_⟩
      · simpa only [List.take_zero, rho.runDuties_nil] using hq
      · rw [List.take_zero, dutiesCuts_nil, List.length_nil, Nat.zero_add]
    · have hle : (dutyCuts S epochOf rho hn v nd d).length ≤ q := by omega
      rw [List.getElem?_append_right hle] at hq
      obtain ⟨p, e, r, hp, hr, he⟩ := ih _ hq
      refine ⟨p + 1, e, r, ?_, ?_, ?_⟩
      · simpa only [Nat.add_one, List.getElem?_cons_succ] using hp
      · simpa only [Nat.add_one, List.take_succ_cons, rho.runDuties_cons] using hr
      · rw [Nat.add_one, List.take_succ_cons, dutiesCuts_cons, List.length_append]
        omega

omit [DecidableEq V] in
private theorem dutiesCuts_prefix_length_mono (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    {p q : Nat} (hpq : p ≤ q) :
    (dutiesCuts S epochOf rho hn v nd (ds.take p)).length ≤
      (dutiesCuts S epochOf rho hn v nd (ds.take q)).length := by
  have he : ds.take q = ds.take p ++ (ds.take q).drop p := by
    have h := List.take_append_drop p (ds.take q)
    simpa only [List.take_take, Nat.min_eq_left hpq] using h.symm
  rw [he, dutiesCuts_append, List.length_append]
  omega

omit [DecidableEq V] in
private theorem dutiesCuts_member_before_next (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    {p : Nat} {d} (hp : ds[p]? = some d)
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hc : c ∈ dutyCuts S epochOf rho hn v (rho.runDuties v nd (ds.take p)).1 d) :
    ∃ r < (dutiesCuts S epochOf rho hn v nd (ds.take (p + 1))).length,
      (dutiesCuts S epochOf rho hn v nd ds)[r]? = some c := by
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hc
  refine ⟨(dutiesCuts S epochOf rho hn v nd (ds.take p)).length + q, ?_,
    dutiesCuts_getElem?_duty S epochOf rho hn v nd ds hp hq⟩
  have hpt : (ds.take (p + 1))[p]? = some d := by
    rw [List.getElem?_take_of_lt (by omega)]
    exact hp
  have hqt := dutiesCuts_getElem?_duty S epochOf rho hn v nd (ds.take (p + 1)) hpt
    (q := q) (c := c)
  simp only [List.take_take, Nat.min_eq_left (show p ≤ p + 1 by omega)] at hqt
  exact (List.getElem?_eq_some_iff.mp (hqt hq)).1

/-- Native cuts before a duty, including receipt traversal on deliveries. -/
noncomputable def engineDutyPrefix (v : V) (i p : Nat) :
    List (Cut (goldilocksNode (S.params (pubOf E) hn))) :=
  match rho.events[i]? with
  | some (.tick _ t) =>
      dutiesCuts S epochOf rho hn v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩
        (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties
            t).take p)
  | some (.deliver _ o t) =>
      visitCuts (stateAt S epochOf rho hn v i).envelope.voteIO (Model.digests rho.hash o)
        (stateAt S epochOf rho hn v i) o ++
      dutiesCuts S epochOf rho hn v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process
          (rho.stateBefore i v).st o (Model.digests rho.hash o),
          (rho.stateBefore i v).seen ++ [o]⟩
        (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
            E).deliverDuties
            t).take p)
  | _ => []

theorem engineDutyPrefix_tick {v : V} {i p : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) :
    engineDutyPrefix S epochOf rho hn v i p = dutiesCuts S epochOf rho hn v
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
        (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
        (rho.stateBefore i v).seen⟩
      (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t).take
          p) :=
          by
  simp only [engineDutyPrefix, he]

theorem engineDutyPrefix_deliver {v : V} {i p : Nat} {t : Time} {o}
    (he : rho.events[i]? = some (.deliver v o t)) :
    engineDutyPrefix S epochOf rho hn v i p =
      visitCuts (stateAt S epochOf rho hn v i).envelope.voteIO (Model.digests rho.hash o)
        (stateAt S epochOf rho hn v i) o ++
      dutiesCuts S epochOf rho hn v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).process
          (rho.stateBefore i v).st o (Model.digests rho.hash o),
          (rho.stateBefore i v).seen ++ [o]⟩
        (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
            E).deliverDuties
            t).take p) := by
  simp only [engineDutyPrefix, he]

theorem engineDutyPrefix_length_mono {v : V} {i p q : Nat} {nd}
    (hc : EngineDutyCut S epochOf rho v i q nd) (hpq : p ≤ q) :
    (engineDutyPrefix S epochOf rho hn v i p).length ≤
      (engineDutyPrefix S epochOf rho hn v i q).length := by
  cases hc with
  | tick he hw hp =>
    rw [engineDutyPrefix_tick S epochOf rho hn he, engineDutyPrefix_tick S epochOf rho hn he]
    exact dutiesCuts_prefix_length_mono S epochOf rho hn _ _ _ hpq
  | deliver he hp =>
    rw [engineDutyPrefix_deliver S epochOf rho hn he, engineDutyPrefix_deliver S epochOf rho hn he,
      List.length_append, List.length_append]
    exact Nat.add_le_add_left (dutiesCuts_prefix_length_mono S epochOf rho hn _ _ _ hpq) _

theorem engineDutyCut_native_at {v : V} {i p : Nat} {nd} {d}
    (hc : EngineDutyCut S epochOf rho v i p nd)
    (hd : (∃ t, rho.events[i]? = some (.tick v t) ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t)[p]?
            =
            some d) ∨
      ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).deliverDuties
            t)[p]? = some d)
    {q : Nat} {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hq : (dutyCuts S epochOf rho hn v nd d)[q]? = some c) :
    ∃ t, (timedCutsAt S epochOf rho hn v i)[(engineDutyPrefix S epochOf rho hn v i p).length + q]? =
      some (t, c) := by
  cases hc with
  | tick he hw hp =>
    rename_i clockTime
    rcases hd with ⟨t, he', hd⟩ | ⟨t, o, he', hd⟩
    · cases he.symm.trans he'
      refine ⟨clockTime, ?_⟩
      rw [timedCutsAt_tick S epochOf rho hn _ _ _ he, engineTickCuts_eq, hw]
      simp only [↓reduceIte]
      rw [dutiesGossipCuts_eq, List.getElem?_map,
        engineDutyPrefix_tick S epochOf rho hn he]
      have h := dutiesCuts_getElem?_duty S epochOf rho hn _ _ _ hd hq
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]
      rfl
    · cases he.symm.trans he'
  | deliver he hp =>
    rcases hd with ⟨t, he', hd⟩ | ⟨t, o, he', hd⟩
    · cases he.symm.trans he'
    · cases he.symm.trans he'
      refine ⟨(stateAt S epochOf rho hn v i).envelope.now, ?_⟩
      rw [timedCutsAt_deliver S epochOf rho hn _ _ _ _ he, dutiesGossipCuts_eq,
        List.getElem?_map, engineDutyPrefix_deliver S epochOf rho hn he, List.length_append]
      have h := dutiesCuts_getElem?_duty S epochOf rho hn _ _ _ hd hq
      rw [List.getElem?_append_right (by omega)]
      simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]
      rfl

theorem engineDutyCut_before_next {v : V} {i p : Nat} {nd} {d}
    (hc : EngineDutyCut S epochOf rho v i p nd)
    (hd : (∃ t, rho.events[i]? = some (.tick v t) ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t)[p]?
            =
            some d) ∨
      ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).deliverDuties
            t)[p]? = some d)
    {q : Nat} {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hq : (dutyCuts S epochOf rho hn v nd d)[q]? = some c) :
    (engineDutyPrefix S epochOf rho hn v i p).length + q <
      (engineDutyPrefix S epochOf rho hn v i (p + 1)).length := by
  have local_bound
      (base : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
          E))
      (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
      (hd : ds[p]? = some d)
      (hq : (dutyCuts S epochOf rho hn v (rho.runDuties v base (ds.take p)).1 d)[q]? = some c) :
      (dutiesCuts S epochOf rho hn v base (ds.take p)).length + q <
        (dutiesCuts S epochOf rho hn v base (ds.take (p + 1))).length := by
    have ht : ds.take (p + 1) = ds.take p ++ [d] := by
      rw [List.take_succ_eq_append_getElem (List.getElem?_eq_some_iff.mp hd).1,
        (List.getElem?_eq_some_iff.mp hd).2]
    rw [ht, dutiesCuts_append, List.length_append, dutiesCuts_cons, dutiesCuts_nil,
      List.append_nil]
    have := (List.getElem?_eq_some_iff.mp hq).1
    omega
  cases hc with
  | tick he hw hp =>
    rcases hd with ⟨t, he', hd⟩ | ⟨t, o, he', hd⟩
    · cases he.symm.trans he'
      rw [engineDutyPrefix_tick S epochOf rho hn he, engineDutyPrefix_tick S epochOf rho hn he]
      exact local_bound _ _ hd hq
    · cases he.symm.trans he'
  | deliver he hp =>
    rcases hd with ⟨t, he', hd⟩ | ⟨t, o, he', hd⟩
    · cases he.symm.trans he'
    · cases he.symm.trans he'
      rw [engineDutyPrefix_deliver S epochOf rho hn he, engineDutyPrefix_deliver S epochOf rho hn
          he,
        List.length_append, List.length_append]
      have := local_bound _ _ hd hq
      simp only [dynastyProto] at this ⊢
      omega

end Consensus.Goldilocks.Dynasty.Simulation
end
