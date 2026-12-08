module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Execution
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Endpoint.Accountable

public section
namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

/-- Read-path captures use the exact local stored history on clean executions. -/
theorem read_bounds_clean (S : Setup) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V)
    (r : (WSys (AsChainShape.goldilocks S cfg.epochOf) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (v : V) (i : Nat) (hi : i ≤ r.2.events.length)
    (hh : r.2.point.HonestAt v (r.2.cutTime i))
    (g : Out) (s : Valset.Source V)
    (hs : (AsChainShape.interface S cfg.epochOf).onReadPath r g v i s) :
    Valset.Bound (AsChainShape.interface S cfg.epochOf) r s := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  simp only [AsChainShape.interface, AsChainShape.onReadPath, dite_eq_left hn] at hs
  obtain ⟨p, rfl, hp⟩ := hs
  apply Binding.authentic_bound S cfg.epochOf r hv hcol
  apply Binding.stored_authentic S cfg.epochOf r hn hv v (Binding.honest_zero hv hh) v i hi _ p
  rcases hp with seed | ⟨j, c, votes, candidate, counted, uses⟩
  · exact Or.inl (Or.inl seed)
  · have captures := countedAt_snapshots _ counted
    rcases uses with rfl | rfl
    · exact captures.2.2.1
    · exact captures.2.2.2.1

end Consensus.Goldilocks.Dynasty
end
