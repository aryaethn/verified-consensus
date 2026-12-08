module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSelectedEvents
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedEventLaws
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Projecting the native dynasty history preserves primitive event provenance.
The supplier needs no honesty assumptions beyond those the shared interface accepts. -/
theorem projectedTrace_selectedEventLaws (hv : rho.ExecutionValid)
    (H : Time → Set (Fin (Fintype.card V)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))) :
    Compose.SelectedEventLaws (projectedTrace S epochOf rho hn) H
      (nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg) where
  signing y d a _ hs := by
    obtain ⟨C, hc⟩ := hs
    obtain ⟨j, x, due, hg, hm, hr⟩ := nativeTrace_group_signing S epochOf rho hn
      (projectedTrace S epochOf rho hn) (projectedTrace_node S epochOf rho hn)
      (projectedTrace_time S epochOf rho hn) (projectedTrace_event S epochOf rho hn)
      (projectedTrace_pos S epochOf rho hn) (projectedTrace_label S epochOf rho hn)
      proposer dg hv hc
    refine ⟨j, x, due, hg, ?_, ?_⟩
    · intro q hjq hqd l hq
      exact hm q hjq hqd l ((projectedTrace_projAC_callAt S epochOf rho hn _ _ _).mp hq)
    · intro q hq l hcall ht
      exact hr q hq l ((projectedTrace_projAC_callAt S epochOf rho hn _ _ _).mp hcall) ht
  accepted y j t tag off W _ hg hc :=
    nativeTrace_group_accepted S epochOf rho hn (projectedTrace S epochOf rho hn)
      (projectedTrace_node S epochOf rho hn) (projectedTrace_time S epochOf rho hn)
      (projectedTrace_event S epochOf rho hn) (projectedTrace_pos S epochOf rho hn)
      (projectedTrace_label S epochOf rho hn) proposer dg hv hg hc
  restart y j t tag off l _ hg hc hr :=
    nativeTrace_group_restart S epochOf rho hn (projectedTrace S epochOf rho hn)
      (projectedTrace_node S epochOf rho hn) (projectedTrace_event S epochOf rho hn)
      (projectedTrace_pos S epochOf rho hn) (projectedTrace_label S epochOf rho hn)
      proposer dg hv hg hc hr

end Consensus.Goldilocks.Dynasty.Simulation
