module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDutyOrder
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedPollOrder
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.ClientStep

public section

/-! # Duty-bounded native signing witnesses -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Guard
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A successful native signature names the validator executing its cut. -/
private theorem projectedTrace_signAt_val {y : Fin (Fintype.card V)} {k : Nat}
    {a : FG.Att (Fintype.card V)}
    (hs : (projectedTrace S epochOf rho hn).SignAt y k a) : a.val = y := by
  obtain ⟨B, hc⟩ := hs
  have hc' := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc
  have hf := (nativeFGTrace_callAt S epochOf rho hn _ _ _).mpr hc'
  have hl := nativeFGTrace_exec S epochOf rho hn hf.2
  rw [hf.1] at hl
  change _ ∧ _ at hl
  cases he : ((nativeFGTrace S epochOf rho hn).state y k).1.attest
      ((nativeFGTrace S epochOf rho hn).state y k).2 y B with
  | none => simp only [he] at hl; cases hl.2.1
  | some ar =>
    obtain ⟨b, record⟩ := ar
    simp only [he, Option.some.injEq] at hl
    cases hl.2.1
    exact (FG.Record.createAtt_some he).1

/-- A durable-client signing is strictly before the next duty's cut prefix.
This retains the same-event order that an event-only bound would lose. -/
private theorem engineSignsAt_before_next_duty {v : V} {i p : Nat}
    {a : FG.Att (Fintype.card V)} (hs : EngineSignsAt S epochOf rho hn v i p a) :
    ∃ k < nativeCutMap S epochOf rho hn i + (engineDutyPrefix S epochOf rho hn v i (p + 1)).length,
      (projectedTrace S epochOf rho hn).SignAt (rho.ownKey v) k a := by
  rw [engineSignsAt_iff] at hs
  obtain ⟨nd, hc, n, hd, hsel, hdue, C, record, htarget, hsign⟩ := hs
  have hpoll := pollCuts_of_signature (S.release (pubOf E)) (nd.st.1 hn) hdue htarget hsign
  have hduty : .fg (.attest C (some a)) ∈ dutyCuts S epochOf rho hn v nd (.poll n) := by
    rw (config := { transparency := .default }) [dutyCuts_eq]
    change _ ∈ (if rho.ownKey v ∈ rho.sel .poll then _ else _)
    rw [ite_eq_left hsel]
    apply List.mem_append_left
    rw (config := { transparency := .default }) [actCuts_poll]
    exact hpoll
  have hds : (∃ t, rho.events[i]? = some (.tick v t) ∧
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t)[p]? =
          some
          (.poll n)) ∨
      ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).deliverDuties
            t)[p]? =
          some (.poll n) := by
    rcases hd with ⟨t, he, _, hd⟩ | ⟨t, o, he, hd⟩
    · exact Or.inl ⟨t, he, hd⟩
    · exact Or.inr ⟨t, o, he, hd⟩
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hduty
  obtain ⟨t, ht⟩ := engineDutyCut_native_at S epochOf rho hn hc hds hq
  have hb := engineDutyCut_before_next S epochOf rho hn hc hds hq
  have hev : ∃ e, rho.events[i]? = some e ∧ e.node = v := by
    cases hc with
    | tick he hw hp => exact ⟨_, he, rfl⟩
    | deliver he hp => exact ⟨_, he, rfl⟩
  obtain ⟨e, he, hv⟩ := hev
  have ht' : (timedCutsAt S epochOf rho hn e.node
      i)[(engineDutyPrefix S epochOf rho hn v i p).length + q]? =
      some (t, .fg (.attest C (some a))) := by
    rw [hv]
    exact ht
  have hat := nativeTrace_at S epochOf rho hn he ht'
  refine ⟨nativeCutMap S epochOf rho hn i + ((engineDutyPrefix S epochOf rho hn v i p).length + q),
    by omega, C, ?_⟩
  apply (projectedTrace_callAt S epochOf rho hn _ _ _).mpr
  exact ⟨hat.1.trans (congrArg rho.ownKey hv), hat.2.2.2.2.1⟩

/-- Held rows at a duty were signed strictly before that duty's native
prefix, whether the source was in an earlier event or an earlier duty. -/
private theorem engine_held_nativeSignAt {v : V} {i p : Nat} {nd}
    (hc : EngineDutyCut S epochOf rho v i p nd) {a : FG.Att (Fintype.card V)}
    (ha : a ∈ (nd.st.1 hn).envelope.held) :
    ∃ k < nativeCutMap S epochOf rho hn i + (engineDutyPrefix S epochOf rho hn v i p).length,
      (projectedTrace S epochOf rho hn).SignAt (rho.ownKey v) k a := by
  obtain ⟨j, q, hj, hs⟩ := engine_held_att_signed S epochOf rho hn hc ha
  rcases hj with hj | ⟨rfl, hq⟩
  · obtain ⟨k, hk, hs⟩ := engineSignsAt_nativeSignAt S epochOf rho hn hs
    have := nativeCutMap_mono S epochOf rho hn (show j + 1 ≤ i by omega)
    exact ⟨k, by omega, hs⟩
  · obtain ⟨k, hk, hs⟩ := engineSignsAt_before_next_duty S epochOf rho hn hs
    have := engineDutyPrefix_length_mono S epochOf rho hn hc (show q + 1 ≤ p by omega)
    exact ⟨k, by omega, hs⟩

/-- Every local poll admission has a strictly earlier native signature,
including a held row flushed before the current update signs anything. -/
private theorem engine_poll_att_nativeSignAt {v : V} {i p : Nat} {nd} {n}
    (hc : EngineDutyCut S epochOf rho v i p nd)
    (hd : (∃ t, rho.events[i]? = some (.tick v t) ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t)[p]?
            =
            some (.poll n)) ∨
      ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).deliverDuties
            t)[p]? =
          some (.poll n))
    (hsel : rho.ownKey v ∈ rho.sel .poll) {q : Nat} {a : FG.Att (Fintype.card V)}
    (hq : (pollCuts (S.release (pubOf E)) (nd.st.1 hn))[q]? =
      some (.fg (.attestation a))) :
    ∃ k < nativeCutMap S epochOf rho hn i + (engineDutyPrefix S epochOf rho hn v i p).length + q,
      (projectedTrace S epochOf rho hn).SignAt (rho.ownKey v) k a := by
  rcases pollCuts_attestation_source _ _ hq with ha | ⟨r, hr, B, hs⟩
  · obtain ⟨k, hk, hs⟩ := engine_held_nativeSignAt S epochOf rho hn hc ha
    exact ⟨k, by omega, hs⟩
  · have hds : (dutyCuts S epochOf rho hn v nd (.poll n))[r]? =
        some (.fg (.attest B (some a))) := by
      rw (config := { transparency := .default }) [dutyCuts_eq]
      change (if rho.ownKey v ∈ rho.sel .poll then _ else _)[r]? = _
      rw [ite_eq_left hsel]
      rw (config := { transparency := .default }) [actCuts_poll]
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hs).1]
      exact hs
    obtain ⟨t, ht⟩ := engineDutyCut_native_at S epochOf rho hn hc hd hds
    obtain ⟨e, he, hv⟩ : ∃ e, rho.events[i]? = some e ∧ e.node = v := by
      cases hc with
      | tick he hw hp => exact ⟨_, he, rfl⟩
      | deliver he hp => exact ⟨_, he, rfl⟩
    have ht' : (timedCutsAt S epochOf rho hn e.node
        i)[(engineDutyPrefix S epochOf rho hn v i p).length + r]? =
        some (t, .fg (.attest B (some a))) := by
      rw [hv]
      exact ht
    have hat := nativeTrace_at S epochOf rho hn he ht'
    refine ⟨nativeCutMap S epochOf rho hn i +
        ((engineDutyPrefix S epochOf rho hn v i p).length + r),
      by omega, B, ?_⟩
    apply (projectedTrace_callAt S epochOf rho hn _ _ _).mpr
    exact ⟨hat.1.trans (congrArg rho.ownKey hv), hat.2.2.2.2.1⟩

/-- Local admissions carry the signer's own key, not merely the reader's
identity. No honesty premise is needed for this local-client case. -/
theorem engine_poll_att_native_unforgeable {v : V} {i p : Nat} {nd} {n}
    (hc : EngineDutyCut S epochOf rho v i p nd)
    (hd : (∃ t, rho.events[i]? = some (.tick v t) ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t)[p]?
            =
            some (.poll n)) ∨
      ∃ t o, rho.events[i]? = some (.deliver v o t) ∧
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).deliverDuties
            t)[p]? =
          some (.poll n))
    (hsel : rho.ownKey v ∈ rho.sel .poll) {q : Nat} {a : FG.Att (Fintype.card V)}
    (hq : (pollCuts (S.release (pubOf E)) (nd.st.1 hn))[q]? =
      some (.fg (.attestation a))) :
    ∃ k < nativeCutMap S epochOf rho hn i + (engineDutyPrefix S epochOf rho hn v i p).length + q,
      (projectedTrace S epochOf rho hn).SignAt a.val k a := by
  obtain ⟨k, hk, hs⟩ := engine_poll_att_nativeSignAt S epochOf rho hn hc hd hsel hq
  rw [projectedTrace_signAt_val S epochOf rho hn hs]
  exact ⟨k, hk, hs⟩

/-- A signed row already in the duty's causal store has a native signature
strictly before the duty, even if its release was earlier in this event. -/
theorem engine_seen_att_nativeSignAt (hv : rho.ExecutionValid) {v u : V}
    {i p : Nat}
        {nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
            E)}
    (hc : EngineDutyCut S epochOf rho v i p nd)
    (hu : u ∉ rho.faultyAt (rho.cutTime (i + 1)))
    {a : FG.Att (Fintype.card V)} (ha : a.val = rho.ownKey u)
    (hm : attObj a ∈ Model.closure nd.seen) :
    ∃ k < nativeCutMap S epochOf rho hn i + (engineDutyPrefix S epochOf rho hn v i p).length,
      (projectedTrace S epochOf rho hn).SignAt a.val k a := by
  obtain ⟨j, q, hj, hs⟩ := engine_seen_att_signed_at_bounded S epochOf rho hn hv hc hu ha hm
  rw [ha]
  rcases hj with hj | ⟨rfl, hq⟩
  · obtain ⟨k, hk, hs⟩ := engineSignsAt_nativeSignAt S epochOf rho hn hs
    have := nativeCutMap_mono S epochOf rho hn (show j + 1 ≤ i by omega)
    exact ⟨k, by omega, hs⟩
  · obtain ⟨k, hk, hsig⟩ := engineSignsAt_before_next_duty S epochOf rho hn hs
    have huv : u = v := by
      obtain ⟨src, hsrc, rest⟩ := (engineSignsAt_iff S epochOf rho hn _ _ _ _).mp hs
      have event_node {w : V} {r : Nat} {st}
          (h : EngineDutyCut S epochOf rho w j r st) :
          ∃ e, rho.events[j]? = some e ∧ e.node = w := by
        cases h with
        | tick he hw hp => exact ⟨_, he, rfl⟩
        | deliver he hp => exact ⟨_, he, rfl⟩
      obtain ⟨e, he, hu⟩ := event_node hsrc
      obtain ⟨e', he', hv⟩ := event_node hc
      cases he.symm.trans he'
      exact hu.symm.trans hv
    subst u
    have := engineDutyPrefix_length_mono S epochOf rho hn hc (show q + 1 ≤ p by omega)
    exact ⟨k, by omega, hsig⟩

end Consensus.Goldilocks.Dynasty.Simulation
end
