module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.ClientHistory
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SourceRelease

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Guard
open Consensus.Model (pubOf protoOf)

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

theorem pollCuts_of_signature (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) {a : FG.Att sp.n}
    (hd : (pollAdmitted release st).envelope.fgDue = true)
    {C : Blk sp} {record : FG.Record}
    (ht : ((goldilocksNode sp).toFG (pollAdmitted release st).node.ac
      (pollAdmitted release st).node.fg.toStore.toFrame
      (pollAdmitted release st).envelope.now).2 = some C)
    (ha : (pollAdmitted release st).fg.toStore.attest
      (pollAdmitted release st).envelope.node.record
      (pollAdmitted release st).envelope.self C = some (a, record)) :
    .fg (.attest C (some a)) ∈ pollCuts release st := by
  have heq : pollAdmitted release st = afterFlush release st := by
    rw [pollAdmitted_eq, afterFlush_eq]
  rw [heq] at hd ht ha
  rw [pollCuts_eq]
  apply List.mem_append_right
  simp only [hd, ↓reduceIte]
  apply List.mem_append_left
  rw [updateCuts_eq]
  dsimp only
  rw (config := { transparency := .default }) [ht]
  apply List.mem_append_right
  unfold Node.attest
  change (afterFlush release st).node.fg.attest (afterFlush release st).node.record
    (afterFlush release st).envelope.self C = some (a, record) at ha
  simp only [ha]
  exact List.mem_singleton_self _

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem dutiesCuts_member_of_getElem
    (v : V)
        (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
            E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    {p : Nat} {d} {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hp : ds[p]? = some d)
    (hc : c ∈ dutyCuts S epochOf rho hn v (rho.runDuties v nd (ds.take p)).1 d) :
    c ∈ dutiesCuts S epochOf rho hn v nd ds := by
  induction ds generalizing nd p with
  | nil => simp at hp
  | cons d' ds ih =>
    rw [dutiesCuts_cons]
    cases p with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
      subst d'
      exact List.mem_append_left _ hc
    | succ p =>
      apply List.mem_append_right
      apply ih _ (by simpa using hp)
      simpa only [List.take_succ_cons, rho.runDuties_cons] using hc

/-- Durable-client signing provenance locates a real flattened signing cut
inside that engine event, without replaying stock FG handlers. -/
theorem engineSignsAt_nativeSignAt {v : V} {i p : Nat}
    {a : FG.Att (Fintype.card V)}
    (hs : EngineSignsAt S epochOf rho hn v i p a) :
    ∃ k < nativeCutMap S epochOf rho hn (i + 1),
      (projectedTrace S epochOf rho hn).SignAt (rho.ownKey v) k a := by
  rw [engineSignsAt_iff] at hs
  obtain ⟨nd, hc, n, hd, hsel, hdue, C, record, htarget, hsign⟩ := hs
  have hpoll := pollCuts_of_signature (S.release (pubOf E)) (nd.st.1 hn) hdue htarget hsign
  have hevent : ∃ e, rho.events[i]? = some e ∧ e.node = v := by
    cases hc with
    | tick he hw hp => exact ⟨_, he, rfl⟩
    | deliver he hp => exact ⟨_, he, rfl⟩
  have hduty : .fg (.attest C (some a)) ∈ dutyCuts S epochOf rho hn v nd (.poll n) := by
    rw (config := { transparency := .default }) [dutyCuts_eq]
    change _ ∈ (if rho.ownKey v ∈ rho.sel .poll then _ else _)
    rw [ite_eq_left hsel]
    apply List.mem_append_left
    rw (config := { transparency := .default }) [actCuts_poll]
    exact hpoll
  have hmem : ∃ t, (t, .fg (.attest C (some a))) ∈ timedCutsAt S epochOf rho hn v i := by
    cases hc with
    | tick he hw hp =>
      rename_i t
      rcases hd with ⟨t', he', _, hd⟩ | ⟨t', o, he', _⟩
      · cases he.symm.trans he'
        refine ⟨t, ?_⟩
        rw [timedCutsAt_tick S epochOf rho hn v i t he]
        apply List.mem_map.mpr
        refine ⟨_, ?_, rfl⟩
        rw [engineTickCuts_eq, hw]
        simp only [↓reduceIte]
        rw [dutiesGossipCuts_eq]
        exact List.mem_append_left _ (dutiesCuts_member_of_getElem S epochOf rho hn v _ _ hd hduty)
      · cases he.symm.trans he'
    | deliver he hp =>
      rename_i t o
      rcases hd with ⟨t', he', _, _⟩ | ⟨t', o', he', hd⟩
      · cases he.symm.trans he'
      · cases he.symm.trans he'
        refine ⟨(stateAt S epochOf rho hn v i).envelope.now, ?_⟩
        rw [timedCutsAt_deliver S epochOf rho hn v i t o he]
        apply List.mem_map.mpr
        refine ⟨_, List.mem_append_right _ ?_, rfl⟩
        rw [dutiesGossipCuts_eq]
        exact List.mem_append_left _ (dutiesCuts_member_of_getElem S epochOf rho hn v _ _ hd hduty)
  obtain ⟨t, hmem⟩ := hmem
  obtain ⟨e, he, hv⟩ := hevent
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hmem
  have hq' : (timedCutsAt S epochOf rho hn e.node i)[q]? =
      some (t, .fg (.attest C (some a))) := by rw [hv]; exact hq
  have hat := nativeTrace_at S epochOf rho hn he hq'
  refine ⟨nativeCutMap S epochOf rho hn i + q, ?_, C, ?_⟩
  · rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he]
    have := (List.getElem?_eq_some_iff.mp hq').1
    omega
  · apply (projectedTrace_callAt S epochOf rho hn _ _ _).mpr
    exact ⟨hat.1.trans (congrArg rho.ownKey hv), hat.2.2.2.2.1⟩

end Consensus.Goldilocks.Dynasty.Simulation
end
