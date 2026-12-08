module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDutySignatures
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedAttestationSources

public section

/-! # Exact positions of local attestation admissions -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Guard
open Consensus.Model (pubOf protoOf)

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

private theorem onBlock_not_attestation (st : NodeState (goldilocksNode sp) R)
    (self : Fin sp.n) (t : Time) (B : Blk sp) (a : FG.Att sp.n) :
    .fg (.attestation a) ∉ (Node.onBlock AsChainShape.encodeAC self st t B).2 := by
  rcases Node.onBlock_cuts_cases AsChainShape.encodeAC self t st B with
      h | h | ⟨fg, _, _, h⟩ <;> rw [h] <;> simp [Node.acCall]

private theorem recordOwnCuts_not_attestation (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) hs (a : FG.Att sp.n) :
    .fg (.attestation a) ∉ recordOwnCuts st o hs := by
  rw [recordOwnCuts_eq]
  split
  · rw [recordBlockCuts_eq]
    split
    · exact onBlock_not_attestation _ _ _ _ _
    · simp
  · simp

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem releaseCuts_not_attestation (v : Fin (Fintype.card V))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        cs
    (a : FG.Att (Fintype.card V)) :
    .fg (.attestation a) ∉ releaseCuts S epochOf rho hn v nd cs := by
  induction cs generalizing nd with
  | nil => rw [releaseCuts_nil]; simp
  | cons c cs ih =>
    rw [releaseCuts_cons]
    split
    · simpa only [List.mem_append, not_or] using
        And.intro (recordOwnCuts_not_attestation (sp := S.params (pubOf E) hn)
          (binding := S.vote) _ _ _ a) (ih _)
    · exact ih _

omit [DecidableEq V] in
/-- A standalone local admission is in a selected polling action, at the
same position as in that poll. Publication recording cannot introduce one. -/
private theorem dutyCuts_attestation_origin (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        d
    {q : Nat} {a : FG.Att (Fintype.card V)}
    (hq : (dutyCuts S epochOf rho hn v nd d)[q]? = some (.fg (.attestation a))) :
    ∃ n, d = .poll n ∧ rho.ownKey v ∈ rho.sel .poll ∧
      (pollCuts (S.release (pubOf E)) (nd.st.1 hn))[q]? = some (.fg (.attestation a)) := by
  rw [dutyCuts_eq] at hq
  split at hq
  · rename_i hsel
    by_cases hlt : q < (actCuts S epochOf hn nd.st d).length
    · rw [List.getElem?_append_left hlt] at hq
      cases d with
      | poll n => rw [actCuts_poll] at hq; exact ⟨n, rfl, hsel, hq⟩
      | act s k => rw [actCuts_act] at hq; simp at hq
      | propose s hs => rw [actCuts_propose, proposalCuts_eq] at hq; cases q <;> simp at hq
      | pollPropose t =>
        rw [actCuts_pollPropose, tickCuts_eq] at hq
        split at hq <;> cases q <;> simp [Node.acCall] at hq
    · rw [List.getElem?_append_right (by omega)] at hq
      exact (releaseCuts_not_attestation S epochOf rho hn _ _ _ a (List.mem_of_getElem? hq)).elim
  · simp at hq

omit [DecidableEq V] in
/-- The complete duty fold retains the admitting poll and its exact offset. -/
theorem dutiesGossipCuts_attestation_origin (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        ds
    {q : Nat} {a : FG.Att (Fintype.card V)}
    (hq : (dutiesGossipCuts S epochOf rho hn v t nd ds)[q]? = some (.fg (.attestation a))) :
    ∃ p n r, ds[p]? = some (.poll n) ∧ rho.ownKey v ∈ rho.sel .poll ∧
      (pollCuts (S.release (pubOf E)) ((rho.runDuties v nd (ds.take p)).1.st.1 hn))[r]? =
        some (.fg (.attestation a)) ∧
      q = (dutiesCuts S epochOf rho hn v nd (ds.take p)).length + r := by
  rw [dutiesGossipCuts_eq] at hq
  by_cases hlt : q < (dutiesCuts S epochOf rho hn v nd ds).length
  · rw [List.getElem?_append_left hlt] at hq
    obtain ⟨p, d, r, hp, hr, he⟩ := dutiesCuts_origin S epochOf rho hn v nd ds hq
    obtain ⟨n, rfl, hsel, hpol⟩ := dutyCuts_attestation_origin S epochOf rho hn v _ _ hr
    exact ⟨p, n, r, hp, hsel, hpol, he⟩
  · rw [List.getElem?_append_right (by omega)] at hq
    exact (releaseCuts_not_attestation S epochOf rho hn _ _ _ a (List.mem_of_getElem? hq)).elim

/-- A standalone admission in an actual tick has a strict earlier signature
at its own flattened position, including private held-row flush ticks. -/
private theorem tick_att_native_unforgeable {v : V} {i q : Nat} {t τ : Time}
    (he : rho.events[i]? = some (.tick v t)) {a : FG.Att (Fintype.card V)}
    (hq : (timedCutsAt S epochOf rho hn v i)[q]? = some (τ, .fg (.attestation a))) :
    ∃ k < nativeCutMap S epochOf rho hn i + q,
      (projectedTrace S epochOf rho hn).SignAt a.val k a := by
  rw [timedCutsAt_tick S epochOf rho hn v i t he, List.getElem?_map] at hq
  obtain ⟨c, hc, heq⟩ := Option.map_eq_some_iff.mp hq
  cases (Prod.mk.inj heq).2
  rw [engineTickCuts_eq] at hc
  split at hc
  · rename_i hw
    obtain ⟨p, n, r, hp, hsel, hpol, hpos⟩ :=
      dutiesGossipCuts_attestation_origin S epochOf rho hn v t _ _ hc
    have hcut : EngineDutyCut S epochOf rho v i p _ :=
      .tick he hw (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hp).1)
    obtain ⟨k, hk, hs⟩ := engine_poll_att_native_unforgeable S epochOf rho hn hcut
      (Or.inl ⟨t, he, hp⟩) hsel hpol
    rw [engineDutyPrefix_tick S epochOf rho hn he] at hk
    exact ⟨k, by omega, hs⟩
  · simp at hc

/-- Delivery admits received rows before its duties and locally flushed
rows inside its duties; both sources strictly precede their admission cut. -/
private theorem delivery_att_native_unforgeable (hv : rho.ExecutionValid)
    {v : V} {i q : Nat} {t τ : Time} {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o t)) {a : FG.Att (Fintype.card V)}
    (hq : (timedCutsAt S epochOf rho hn v i)[q]? = some (τ, .fg (.attestation a)))
    (hh : rho.key a.val ∉ rho.faultyAt
      ((projectedTrace S epochOf rho hn).time (nativeCutMap S epochOf rho hn i + q))) :
    ∃ k < nativeCutMap S epochOf rho hn i + q,
      (projectedTrace S epochOf rho hn).SignAt a.val k a := by
  rw [timedCutsAt_deliver S epochOf rho hn v i t o he, List.getElem?_map] at hq
  obtain ⟨c, hc, heq⟩ := Option.map_eq_some_iff.mp hq
  cases (Prod.mk.inj heq).2
  by_cases hlt : q < (visitCuts (stateAt S epochOf rho hn v i).envelope.voteIO
      (Model.digests rho.hash o) (stateAt S epochOf rho hn v i) o).length
  · rw [List.getElem?_append_left hlt] at hc
    exact projectedTrace_delivery_att_unforgeable S epochOf rho hn hv he hc (Or.inl rfl) hh
  · rw [List.getElem?_append_right (by omega)] at hc
    obtain ⟨p, n, r, hp, hsel, hpol, hpos⟩ :=
      dutiesGossipCuts_attestation_origin S epochOf rho hn v t _ _ hc
    have hcut : EngineDutyCut S epochOf rho v i p _ :=
      .deliver he (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hp).1)
    obtain ⟨k, hk, hs⟩ := engine_poll_att_native_unforgeable S epochOf rho hn hcut
      (Or.inr ⟨t, o, he, hp⟩) hsel hpol
    rw [engineDutyPrefix_deliver S epochOf rho hn he, List.length_append] at hk
    exact ⟨k, by omega, hs⟩

/-- Standalone attestation calls in the native projected history have
strict earlier signatures from the actual durable client. -/
theorem projectedTrace_attCall_unforgeable (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).AttCallAt y k a)
    (hh : rho.key a.val ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    ∃ j < k, (projectedTrace S epochOf rho hn).SignAt a.val j a := by
  have hncall := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc
  obtain ⟨i, q, e, he, hq, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hncall.2
  subst k
  cases e with
  | tick v t => exact tick_att_native_unforgeable S epochOf rho hn he hq
  | deliver v o t => exact delivery_att_native_unforgeable S epochOf rho hn hv he hq hh
  | restart v t =>
    change (timedCutsAt S epochOf rho hn v i)[q]? = _ at hq
    rw [timedCutsAt_restart S epochOf rho hn v i t he, List.getElem?_map] at hq
    obtain ⟨c, hc, heq⟩ := Option.map_eq_some_iff.mp hq
    cases (Prod.mk.inj heq).2
    rw [restartCuts_eq] at hc
    cases q <;> simp [Node.restart, Node.acCall] at hc

end Consensus.Goldilocks.Dynasty.Simulation
end
