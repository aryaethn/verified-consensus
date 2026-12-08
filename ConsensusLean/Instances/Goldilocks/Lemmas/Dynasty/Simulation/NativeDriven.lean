module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProposalOrigin
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockValidity
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDriven

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- The native AC projection is driven by actual engine duties for any
constant set whose validators remain honest throughout the run horizon. -/
theorem projectedTrace_driven (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    (H : Set (Fin (Fintype.card V)))
    (hh : ∀ y ∈ H, ∀ t ≤ rho.horizon, rho.key y ∉ rho.faultyAt t) :
    AC.Driven (NodeAsChainShape.CanonicalTrace.runProposer rho hn)
      (projectedTrace S epochOf rho hn).projAC H := by
  have bound {y k l} (hc : (projectedTrace S epochOf rho hn).projAC.CallAt y k l) :
      (projectedTrace S epochOf rho hn).projAC.time k ≤ rho.horizon := by
    rw [projectedTrace_projAC] at hc ⊢
    have ha := nativeTrace_awake_of_call S epochOf rho hn hv
      ((nativeACTrace_callAt S epochOf rho hn _ _ _).mp hc)
    rw [nativeACTrace_time_eq]
    exact (nativeTrace_awake_iff S epochOf rho hn _ _).mp ha |>.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy k B hc hg
    obtain ⟨l, hl, hblock⟩ := hc
    have hb := bound hl
    have hon := hh y hy _ hb
    rw [projectedTrace_projAC] at hon
    rw [projectedTrace_projAC] at hl ⊢
    exact nativeACTrace_blocks S epochOf rho hn hv hon ⟨l, hl, hblock⟩
  · intro y hy k B hc hg hp
    obtain ⟨l, hl, hblock⟩ := hc
    exact projected_driven_honest_slot S epochOf rho hn hv hcol
      (hh y hy _ (bound hl)) ⟨l, hl, hblock⟩ hg (hh _ hp _ (bound hl))
  · intro y hy t _ hp hw
    rw [projectedTrace_projAC] at hw ⊢
    have hb := (nativeTrace_awake_iff S epochOf rho hn y t).mp
      ((nativeACTrace_awake_iff S epochOf rho hn y t).mp hw)
    exact nativeACTrace_tick_of_awake S epochOf rho hn hv (hh y hy t hb.2.2) hp hw
  · intro s hs y hy he hw hj
    have hw' := hw
    rw [projectedTrace_projAC, nativeACTrace_awake_iff, nativeTrace_awake_iff] at hw'
    exact projected_driven_proposal S epochOf rho hn hv hcol s hs y (hh y hy _ hw'.2.2) he hw hj
  · intro y _ i j l l' hi hj htick ht hm
    rw [projectedTrace_projAC] at hi hj ht
    exact nativeACTrace_tick_first S epochOf rho hn hv hi hj htick ht hm
  · intro y _ i j l l' hi hj hp ht hc
    exact projected_driven_proposal_first S epochOf rho hn hv hi hj hp ht hc

end Consensus.Goldilocks.Dynasty.Simulation

end
