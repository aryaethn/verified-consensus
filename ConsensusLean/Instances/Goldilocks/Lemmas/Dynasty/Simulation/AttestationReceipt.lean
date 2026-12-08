module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDelivery
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Receipt records an attestation call even when the row was already held. -/
theorem visitCuts_attestation (io : VoteAuth sp.n binding) hs
    (st : AsChainShape.State sp R binding) (o : Wire sp.n binding) (a : FG.Att sp.n)
    (hd : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o =
      some (.attestation a)) :
    .fg (.attestation a) ∈ visitCuts io hs st o := by
  have hm : .fg (.attestation a) ∈ processOneCuts io hs st o := by
    rw [processOneCuts_attestation io hs st o a hd]
    exact List.mem_singleton_self _
  cases o with
  | mk auth msg cs =>
    rw [visitCuts_mk]
    dsimp only
    classical
    split
    · exact hm
    · exact List.mem_append_left _ hm

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- An attestation cut in the actual recursive receipt yields a projected
processing call in that event, with its exact retained clock. -/
theorem received_attestation_cut_processAt {v : V} {i : Nat}
    {o : Wire (Fintype.card V) S.vote} {t : Time}
    (he : rho.events[i]? = some (.deliver v o t)) {a : FG.Att (Fintype.card V)}
    (hm : .fg (.attestation a) ∈ visitCuts (stateAt S epochOf rho hn v i).envelope.voteIO
      (Model.digests rho.hash o) (stateAt S epochOf rho hn v i) o) :
    ∃ k, nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey v) k a ∧
      (projectedTrace S epochOf rho hn).time k = (stateAt S epochOf rho hn v i).envelope.now := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  have hc : (timedCutsAt S epochOf rho hn v i)[j]? =
      some ((stateAt S epochOf rho hn v i).envelope.now, .fg (.attestation a)) := by
    rw [timedCutsAt_deliver S epochOf rho hn v i t o he]
    simp only [List.getElem?_map]
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1, hj]
    rfl
  have ht := nativeTrace_at S epochOf rho hn he hc
  refine ⟨nativeCutMap S epochOf rho hn i + j, Nat.le_add_right _ _, ?_, ?_, ?_⟩
  · rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he]
    simp only [Model.Event.node]
    have := (List.getElem?_eq_some_iff.mp hc).1
    omega
  · exact Or.inl ((projectedTrace_callAt S epochOf rho hn _ _ _).mpr
      ⟨ht.1, ht.2.2.2.2.1⟩)
  · rw [projectedTrace_time]
    exact ht.2.1

/-- Delivery of the canonical well-formed signed row supplies actual native
processing. No store reachability, ancestry or freshness premise is needed. -/
theorem received_attestation_processAt {v : V} {i : Nat} {t : Time}
    {a : FG.Att (Fintype.card V)}
    (he : rho.events[i]? = some (.deliver v (attObj (binding := S.vote) a) t))
    (hwf : a.WellFormed) :
    ∃ k, nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey v) k a ∧
      (projectedTrace S epochOf rho hn).time k = (stateAt S epochOf rho hn v i).envelope.now := by
  apply received_attestation_cut_processAt S epochOf rho hn he
  apply visitCuts_attestation (sp := S.params (pubOf E) hn)
    (R := canonicalRegistry (Fintype.card V) epochOf) (binding := S.vote) _ _ _ _ a
  exact Goldilocks.Simulation.canonEvent_attObj
    (sp := S.params (pubOf E) hn) (binding := S.vote) _ _ a hwf

/-- A row delivered before a deadline is processed before that deadline and
before every later event boundary. The receiver may already hold the row. -/
theorem received_attestation_before (hv : rho.ExecutionValid)
    {v : V} {i r : Nat} {t d : Time} {a : FG.Att (Fintype.card V)}
    (he : rho.events[i]? = some (.deliver v (attObj (binding := S.vote) a) t))
    (hwf : a.WellFormed) (hir : i < r) (htd : t < d) :
    ∃ k < nativeCutMap S epochOf rho hn r,
      (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey v) k a ∧
      (projectedTrace S epochOf rho hn).time k < d := by
  obtain ⟨k, _, hk, hp, ht⟩ := received_attestation_processAt S epochOf rho hn he hwf
  refine ⟨k, hk.trans_le (nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt hir)), hp, ?_⟩
  rw [ht]
  exact (now_le_event S epochOf rho hn hv v he).trans_lt htd

end Consensus.Goldilocks.Dynasty.Simulation
