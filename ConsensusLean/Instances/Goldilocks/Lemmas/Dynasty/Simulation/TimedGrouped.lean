module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedPrivateCoverage
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDeliveryGroups
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTickInput

public section
namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)
  (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
  (hnodes : ∀ k, tr.node k = (nativeTrace S P rho hn).node k)
  (htimes : ∀ k, tr.time k = (nativeTrace S P rho hn).time k)
  (hevents : ∀ k, tr.event k = (nativeTrace S P rho hn).event k)
  (hpositions : ∀ k, tr.pos k = (nativeTrace S P rho hn).pos k)
  (hlabels : ∀ k, tr.label k = (nativeTrace S P rho hn).label k)

include hnodes htimes hevents hpositions hlabels

theorem nativeTrace_event_group (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {i : Nat} {e : Model.Event V (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object}
    (he : rho.events[i]? = some e) (hne : timedCutsAt S P rho hn e.node i ≠ []) :
    ∃ tag, tr.GroupAtWith
      (nativeEventLabels S P rho hn tr proposer dg)
      (rho.ownKey e.node) (nativeCutMap S P rho hn i) e.time tag := by
  cases e with
  | tick v t =>
    by_cases hp : (S.params (pubOf E) hn).toParams.IsPublic t
    · exact ⟨_, nativeTrace_actual_tick_groupAt S P rho hn hv tr
        hnodes htimes hevents hpositions hlabels
        proposer dg he hp⟩
    · obtain ⟨tag, ht⟩ := timedPrivateTick_has_admission S P rho hn hv he hp hne
      exact ⟨tag, nativeTrace_private_tick_groupAt S P rho hn hv tr
        hnodes htimes hevents hpositions hlabels
        proposer dg he hp ht⟩
  | deliver v o t =>
    exact nativeTrace_delivery_groupAt S P rho hn hv tr
      hnodes htimes hevents hpositions hlabels
      proposer dg he hne
  | restart v t =>
    refine ⟨.restart, nativeTrace_nonTick_groupAt S P rho hn hv tr
      hnodes htimes hevents hpositions hlabels
      proposer dg (i := i) ?_ (fun _ _ h => by cases h)⟩
    rw [nativeEventQuery_iff]
    simp only [he, Model.Run.ownKey, rho.key.apply_symm_apply]
    exact ⟨trivial, rfl, rfl, trivial⟩

theorem nativeTrace_grouped (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {k : Nat}
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hc : tr.CallAt y k c) :
    ∃ j tag, tr.InGroupWith
      (nativeEventLabels S P rho hn tr proposer dg)
      y j k (tr.time k) tag := by
  obtain ⟨i, q, e, he, hq, hk, hy⟩ := nativeTrace_origin S P rho hn
    (k := k) (c := c) (by rw [← hlabels]; exact hc.2)
  have hne : timedCutsAt S P rho hn e.node i ≠ [] := by
    intro hz
    rw [hz] at hq
    cases hq
  have ht : (nativeTrace S P rho hn).time k = e.time :=
    timedCutsAt_clock S P rho hn hv he rfl (List.mem_of_getElem? hq)
  have hn' : y = rho.ownKey e.node := hc.1.symm.trans ((hnodes k).trans hy)
  obtain ⟨tag, hg⟩ := nativeTrace_event_group S P rho hn tr
    hnodes htimes hevents hpositions hlabels hv proposer dg he hne
  have hzero := List.length_pos_iff.mpr hne
  have hfirst := nativeTrace_at S P rho hn he (List.getElem?_eq_getElem hzero)
  have hcur := nativeTrace_at S P rho hn he hq
  have heq : tr.event k = tr.event (nativeCutMap S P rho hn i) := by
    rw [hevents, hevents, hk, hcur.2.2.1]
    simpa only [Nat.add_zero] using hfirst.2.2.1.symm
  refine ⟨nativeCutMap S P rho hn i, tag, ?_⟩
  rw [hn', htimes, ht]
  exact ⟨hg, hg.2.2 k heq⟩

end Consensus.Goldilocks.Dynasty.Simulation
end
