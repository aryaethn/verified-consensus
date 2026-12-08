module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Earlier FG calls of a ticking node, outside its current engine group,
have strictly earlier clocks. Same-time restarts have only AC cuts; deliveries
follow ticks, and the same node cannot tick twice at one time. -/
theorem nativeTrace_fg_before_tick (hv : rho.ExecutionValid)
    {v : V} {i k : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t))
    {l : FGLabel (S.params (pubOf E) hn).toParams (AC.Payload (Fintype.card V))}
    (hc : (nativeTrace S epochOf rho hn).CallAt (rho.ownKey v) k (.fg l))
    (hk : k < nativeCutMap S epochOf rho hn i) :
    (nativeTrace S epochOf rho hn).time k < t := by
  obtain ⟨j, q, e, hj, hidx, htime, hnode, hg⟩ :=
    nativeTrace_time_event S epochOf rho hn hv hc.2
  have hji : j < i := by
    by_contra! h
    have hm := nativeCutMap_mono S epochOf rho hn h
    omega
  have hn' : e.node = v := by
    have h := hc.1.symm.trans hnode
    exact rho.key.symm.injective h.symm
  have hs := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv hj he hji
  rw [htime]
  rcases hs with hs | ⟨ht, hp⟩
  · exact hs
  · cases e with
    | deliver w o u => simp only [Model.Event.phase] at hp; omega
    | tick w u =>
      change w = v at hn'
      change u = t at ht
      subst w u
      obtain ⟨_, hj'⟩ := List.getElem?_eq_some_iff.mp hj
      obtain ⟨_, hi'⟩ := List.getElem?_eq_some_iff.mp he
      have h := hv.nodup.getElem_inj_iff.mp (hj'.trans hi'.symm)
      omega
    | restart w u =>
      simp only [Model.Event.node, Model.Event.time] at hg
      rw [timedCutsAt_restart S epochOf rho hn w j u hj, restartCuts_eq] at hg
      have hm := List.mem_of_getElem? hg
      simp [Node.restart, Node.acCall] at hm

end Consensus.Goldilocks.Dynasty.Simulation

end
