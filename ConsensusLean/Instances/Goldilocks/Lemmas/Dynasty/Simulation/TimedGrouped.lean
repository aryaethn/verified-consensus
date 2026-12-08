module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedPrivateCoverage
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDeliveryGroups
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTickInput

public section
namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)
  (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
  (hnodes : ∀ k, tr.node k = (nativeTrace S epochOf rho hn).node k)
  (htimes : ∀ k, tr.time k = (nativeTrace S epochOf rho hn).time k)
  (hevents : ∀ k, tr.event k = (nativeTrace S epochOf rho hn).event k)
  (hpositions : ∀ k, tr.pos k = (nativeTrace S epochOf rho hn).pos k)
  (hlabels : ∀ k, tr.label k = (nativeTrace S epochOf rho hn).label k)

include hnodes htimes hevents hpositions hlabels

theorem nativeTrace_event_group (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {i a : Nat}
        {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) (ha : a < (timedCutsAt S epochOf rho hn e.node i).length)
    (hs : nativeSegmentStart S epochOf rho hn i a = a) :
    ∃ tag, tr.GroupAtWith
      (nativeEventLabels S epochOf rho hn tr proposer dg)
      (rho.ownKey e.node) (nativeCutMap S epochOf rho hn i + a) e.time tag := by
  cases e with
  | tick v t =>
    by_cases hp : (S.params (pubOf E) hn).toParams.IsPublic t
    · have ha0 : a = 0 := by simpa only [nativeSegmentStart_eq, he, hp, ite_true] using hs.symm
      subst a
      simpa only [Nat.add_zero] using ⟨_, nativeTrace_actual_tick_groupAt S epochOf rho hn hv tr
        hnodes htimes hevents hpositions hlabels
        proposer dg he hp⟩
    · obtain ⟨tag, ht⟩ := nativeSegmentLabels_private_tick_tag S epochOf rho hn hv he hp ha hs
      exact ⟨tag, nativeTrace_private_tick_groupAt S epochOf rho hn hv tr
        hnodes htimes hevents hpositions hlabels
        proposer dg he hp ha hs ht⟩
  | deliver v o t =>
    exact nativeTrace_delivery_groupAt S epochOf rho hn hv tr
      hnodes htimes hevents hpositions hlabels
      proposer dg he ha hs
  | restart v t =>
    refine ⟨.restart, nativeTrace_nonTick_groupAt S epochOf rho hn hv tr
      hnodes htimes hevents hpositions hlabels
      proposer dg (i := i) ?_ (fun _ _ h => by cases h)⟩
    rw [nativeEventQuery_iff]
    simp only [he, Model.Run.ownKey, rho.key.apply_symm_apply]
    exact ⟨⟨a, rfl, ha, hs⟩, rfl, rfl, trivial⟩

theorem nativeTrace_grouped (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {k : Nat}
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hc : tr.CallAt y k c) :
    ∃ j tag, tr.InGroupWith
      (nativeEventLabels S epochOf rho hn tr proposer dg)
      y j k (tr.time k) tag := by
  obtain ⟨i, q, e, he, hq, hk, hy⟩ := nativeTrace_origin S epochOf rho hn
    (k := k) (c := c) (by rw [← hlabels]; exact hc.2)
  let a := nativeSegmentStart S epochOf rho hn i q
  have ha : a < (timedCutsAt S epochOf rho hn e.node i).length :=
    lt_of_le_of_lt (nativeSegmentStart_le S epochOf rho hn i q) (List.getElem?_eq_some_iff.mp hq).1
  have hs : nativeSegmentStart S epochOf rho hn i a = a := nativeSegmentStart_idem S epochOf rho hn
      i q
  have ht : (nativeTrace S epochOf rho hn).time k = e.time :=
    timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hq)
  have hn' : y = rho.ownKey e.node := hc.1.symm.trans ((hnodes k).trans hy)
  obtain ⟨tag, hg⟩ := nativeTrace_event_group S epochOf rho hn tr
    hnodes htimes hevents hpositions hlabels hv proposer dg he ha hs
  have hfirst := nativeTrace_at S epochOf rho hn he (List.getElem?_eq_getElem ha)
  have hcur := nativeTrace_at S epochOf rho hn he hq
  have heq : tr.event k = tr.event (nativeCutMap S epochOf rho hn i + a) := by
    rw [hevents, hevents, hk, hcur.2.2.1, hfirst.2.2.1, hs]
  refine ⟨nativeCutMap S epochOf rho hn i + a, tag, ?_⟩
  rw [hn', htimes, ht]
  exact ⟨hg, hg.2.2 k heq⟩

end Consensus.Goldilocks.Dynasty.Simulation
end
