module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeAcceptanceService
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Growing.Run

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Projected FG acceptance and its paired AC input have the same clock.
The pair is adjacent even within receipt traversals and duty prefixes. -/
theorem projectedTrace_acceptance_nativeAC_next
    {x : Fin (Fintype.card V)} {a : Nat} {B : Blk (S.params (pubOf E) hn)}
    (ha : (projectedTrace S epochOf rho hn).AcceptAt x a B) :
    (nativeACTrace S epochOf rho hn).AcceptAt x (a + 1) B ∧
      (nativeACTrace S epochOf rho hn).time (a + 1) = (projectedTrace S epochOf rho hn).time a := by
  have hc := (projectedTrace_callAt S epochOf rho hn x a _).mp ha
  obtain ⟨i, off, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
  obtain ⟨hac, ht, _⟩ := accepted_nativeACTrace_at S epochOf rho hn he hg
  have hy : rho.ownKey e.node = x := hnode.symm.trans hc.1
  rw [hy] at hac
  rw [projectedTrace_time]
  simpa only [hk, Nat.add_assoc] using And.intro hac ht

/-- Catch-up is stated at FG cuts, not at the following AC input. Thus the
result is usable by readers whose observation has no local AC call. -/
theorem projectedTrace_catch_at_snapshot (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    (hawake : ∀ v u, max g 0 ≤ u → u ≤ rho.horizon →
      u ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt u → E.awake v u = true)
    {x y : Fin (Fintype.card V)} {a j : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hac : (projectedTrace S epochOf rho hn).AcceptAt x a B)
    (hx : rho.key x ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time a))
    (ha : (projectedTrace S epochOf rho hn).time a < max g 0)
    (hy : rho.key y ∉ rho.faultyAt (max g 0 + 2 * E.ΔAC))
    (hj : (projectedTrace S epochOf rho hn).FirstCutFrom j (max g 0 + 2 * E.ΔAC))
    (hFB : Goldilocks.Anc ((projectedTrace S epochOf rho hn).HonestBlocksAt
      (fun t => {z | rho.key z ∉ rho.faultyAt t}))
      ((projectedTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (projectedTrace S epochOf rho hn).AcceptAt y k B := by
  obtain ⟨hac', ht⟩ := projectedTrace_acceptance_nativeAC_next S epochOf rho hn hac
  have hread : max g 0 + 2 * E.ΔAC ≤ (nativeACTrace S epochOf rho hn).time j := by
    simpa only [nativeACTrace_time_eq, projectedTrace_time] using hj.1
  have hprefix : ∀ q < j, (nativeACTrace S epochOf rho hn).time q < max g 0 + 2 * E.ΔAC := by
    simpa only [nativeACTrace_time_eq, projectedTrace_time] using hj.2
  rw [projectedTrace_state, project_eq] at hFB
  obtain ⟨k, hk, l, hc, hb⟩ := nativeACTrace_catch_at_snapshot S epochOf rho hn hv hcol hnet
    hawake hac' (ht ▸ hx) (ht ▸ ha) hy hread hprefix hFB
  obtain ⟨q, hq, hacc⟩ := nativeTrace_block_prev S epochOf rho hn
    ((nativeACTrace_callAt S epochOf rho hn _ _ _).mp hc) hb
  exact ⟨q, by omega, (projectedTrace_callAt S epochOf rho hn _ _ _).mpr hacc⟩

/-- Native publication and traversal supply the statement-level growing
catch-up predicate without stock canonical simulation. -/
theorem projectedTrace_catchRun (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g : Time} (hnet : rho.log.PSync rho.point g)
    (hawake : ∀ v u, max g 0 ≤ u → u ≤ rho.horizon →
      u ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt u → E.awake v u = true) :
    Healing.Growing.CatchRun (projectedTrace S epochOf rho hn)
      (fun t => {z | rho.key z ∉ rho.faultyAt t}) g
      (2 * (S.params (pubOf E) hn).Δ) := by
  intro x a B hx hac ha y j hy hj hFB
  apply projectedTrace_catch_at_snapshot S epochOf rho hn hv hcol hnet hawake hac hx
  · exact ha
  · exact hy
  · exact hj
  · exact hFB

end Consensus.Goldilocks.Dynasty.Simulation

end
