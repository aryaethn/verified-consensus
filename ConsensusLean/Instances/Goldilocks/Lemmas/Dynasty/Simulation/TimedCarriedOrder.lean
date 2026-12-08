module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCarriedSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedAttestationSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedAttestationOrder

public section

/-! # Exact signing order for block payload attestations -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Guard
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem dutiesGossipCuts_block_origin (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        ds
    {q : Nat} {B : Blk (S.params (pubOf E) hn)} {acc : Bool}
    (hq : (dutiesGossipCuts S epochOf rho hn v t nd ds)[q]? = some (.fg (.block B acc))) :
    ∃ p d r, ds[p]? = some d ∧
      (dutyCuts S epochOf rho hn v (rho.runDuties v nd (ds.take p)).1 d)[r]? =
        some (.fg (.block B acc)) ∧
      q = (dutiesCuts S epochOf rho hn v nd (ds.take p)).length + r := by
  rw [dutiesGossipCuts_eq] at hq
  by_cases hlt : q < (dutiesCuts S epochOf rho hn v nd ds).length
  · rw [List.getElem?_append_left hlt] at hq
    exact dutiesCuts_origin S epochOf rho hn v nd ds hq
  · rw [List.getElem?_append_right (by omega)] at hq
    exact (releaseCuts_gossip_no_fg S epochOf rho hn _ _ _ B acc
      (List.mem_of_getElem? hq)).elim

private theorem tick_carried_native_unforgeable (hv : rho.ExecutionValid)
    {v : V} {i q : Nat} {t τ : Time}
    (he : rho.events[i]? = some (.tick v t))
    {B : Blk (S.params (pubOf E) hn)} {acc : Bool}
    (hq : (timedCutsAt S epochOf rho hn v i)[q]? = some (τ, .fg (.block B acc)))
    {a : FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload)
    (hh : rho.key a.val ∉ rho.faultyAt
      ((projectedTrace S epochOf rho hn).time (nativeCutMap S epochOf rho hn i + q))) :
    ∃ k < nativeCutMap S epochOf rho hn i + q,
      (projectedTrace S epochOf rho hn).SignAt a.val k a := by
  have ht := (nativeTrace_at S epochOf rho hn he hq).2.1
  have hclock := timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hq)
  rw [projectedTrace_time, ht, hclock] at hh
  have hu : rho.key a.val ∉ rho.faultyAt (rho.cutTime (i + 1)) := by
    simpa only [Model.Run.cutTime, Nat.add_sub_cancel, he] using hh
  rw [timedCutsAt_tick S epochOf rho hn v i t he, List.getElem?_map] at hq
  obtain ⟨c, hc, heq⟩ := Option.map_eq_some_iff.mp hq
  cases (Prod.mk.inj heq).2
  rw [engineTickCuts_eq] at hc
  split at hc
  · rename_i hw
    obtain ⟨p, d, r, hp, hd, hpos⟩ := dutiesGossipCuts_block_origin S epochOf rho hn v t _ _ hc
    have hcut : EngineDutyCut S epochOf rho v i p _ :=
      .tick he hw (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hp).1)
    obtain ⟨k, hk, hs⟩ := engine_carried_att_nativeSignAt S epochOf rho hn hv hcut hu
      (List.mem_of_getElem? hd) ha (rho.key.symm_apply_apply _).symm
    rw [engineDutyPrefix_tick S epochOf rho hn he] at hk
    exact ⟨k, by omega, hs⟩
  · simp at hc

private theorem delivery_carried_native_unforgeable (hv : rho.ExecutionValid)
    {v : V} {i q : Nat} {t τ : Time} {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o t))
    {B : Blk (S.params (pubOf E) hn)} {acc : Bool}
    (hq : (timedCutsAt S epochOf rho hn v i)[q]? = some (τ, .fg (.block B acc)))
    {a : FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload)
    (hh : rho.key a.val ∉ rho.faultyAt
      ((projectedTrace S epochOf rho hn).time (nativeCutMap S epochOf rho hn i + q))) :
    ∃ k < nativeCutMap S epochOf rho hn i + q,
      (projectedTrace S epochOf rho hn).SignAt a.val k a := by
  have ht := (nativeTrace_at S epochOf rho hn he hq).2.1
  have hclock := timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hq)
  have hh' := hh
  rw [projectedTrace_time, ht, hclock] at hh'
  have hu : rho.key a.val ∉ rho.faultyAt (rho.cutTime (i + 1)) := by
    simpa only [Model.Run.cutTime, Nat.add_sub_cancel, he] using hh'
  rw [timedCutsAt_deliver S epochOf rho hn v i t o he, List.getElem?_map] at hq
  obtain ⟨c, hc, heq⟩ := Option.map_eq_some_iff.mp hq
  cases (Prod.mk.inj heq).2
  by_cases hlt : q < (visitCuts (stateAt S epochOf rho hn v i).envelope.voteIO
      (Model.digests rho.hash o) (stateAt S epochOf rho hn v i) o).length
  · rw [List.getElem?_append_left hlt] at hc
    exact projectedTrace_delivery_att_unforgeable S epochOf rho hn hv he hc
      (Or.inr ⟨B, acc, rfl, ha⟩) hh
  · rw [List.getElem?_append_right (by omega)] at hc
    obtain ⟨p, d, r, hp, hd, hpos⟩ := dutiesGossipCuts_block_origin S epochOf rho hn v t _ _ hc
    have hcut : EngineDutyCut S epochOf rho v i p _ :=
      .deliver he (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hp).1)
    obtain ⟨k, hk, hs⟩ := engine_carried_att_nativeSignAt S epochOf rho hn hv hcut hu
      (List.mem_of_getElem? hd) ha (rho.key.symm_apply_apply _).symm
    rw [engineDutyPrefix_deliver S epochOf rho hn he, List.length_append] at hk
    exact ⟨k, by omega, hs⟩

/-- Every honest attestation carried by a native block call has a strict
earlier signing witness, whether the handler accepts or refuses the block. -/
theorem projectedTrace_carried_att_unforgeable (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (projectedTrace S epochOf rho hn).BlockCallAt y k B)
    {a : FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload)
    (hh : rho.key a.val ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    ∃ j < k, (projectedTrace S epochOf rho hn).SignAt a.val j a := by
  obtain ⟨acc, hc⟩ := hc
  have hncall := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc
  obtain ⟨i, q, e, he, hq, hk, _⟩ := nativeTrace_origin S epochOf rho hn hncall.2
  subst k
  cases e with
  | tick v t => exact tick_carried_native_unforgeable S epochOf rho hn hv he hq ha hh
  | deliver v o t => exact delivery_carried_native_unforgeable S epochOf rho hn hv he hq ha hh
  | restart v t =>
    change (timedCutsAt S epochOf rho hn v i)[q]? = _ at hq
    rw [timedCutsAt_restart S epochOf rho hn v i t he, List.getElem?_map] at hq
    obtain ⟨c, hc, heq⟩ := Option.map_eq_some_iff.mp hq
    cases (Prod.mk.inj heq).2
    rw [restartCuts_eq] at hc
    cases q <;> simp [Node.restart, Node.acCall] at hc

/-- Standalone and carried admissions jointly supply the native local
run's attestation-unforgeability field. -/
theorem projectedTrace_att_unforgeable (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).AttCallAt y k a ∨
      ∃ B, (projectedTrace S epochOf rho hn).BlockCallAt y k B ∧ a ∈ B.fgPayload)
    (hh : rho.key a.val ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    ∃ j < k, (projectedTrace S epochOf rho hn).SignAt a.val j a := by
  rcases hc with hc | ⟨B, hc, ha⟩
  · exact projectedTrace_attCall_unforgeable S epochOf rho hn hv hc hh
  · exact projectedTrace_carried_att_unforgeable S epochOf rho hn hv hc ha hh

end Consensus.Goldilocks.Dynasty.Simulation
end
