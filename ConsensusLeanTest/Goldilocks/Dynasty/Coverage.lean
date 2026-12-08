module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Store
public import ConsensusLean.Proofs.RegimesRealizable.Main

/-! # Coverage run of the canonical dynasty registry

On a valid run from `Shape.coverage`, the governing tables at the first cut are the genesis
tables of the canonical registry, and each has positive total weight: canonical membership
seeds every key slot with one unit, so no run starts from an empty table. -/

public section

namespace Consensus.Goldilocks.Test.Dynasty.Coverage

open Consensus Consensus.Goldilocks Consensus.Goldilocks.Dynasty
open Consensus.Goldilocks.Dynasty.AsChainShape
open Consensus.Shape

private def point : EnvPoint (Fin 1) where
  env := ⟨1, by decide, 1, by decide, fun _ _ => false⟩
  faultyAt _ := ∅
  faultyAt_mono := fun _ _ _ => Finset.Subset.refl _
  horizon := 0
  submit _ _ := []

private theorem governing_genesis_positive (S : Goldilocks.AsChainShape.Setup)
    (r : (WSys (goldilocks S id) (Fin 1)).Run) :
    ((interface S id).governing r 0 0).Nonempty ∧
      ∀ s ∈ (interface S id).governing r 0 0, 0 < total s.snapshot.weights := by
  classical
  change (governingAt S id r.1 r.2.key (r.2.stateBefore 0 0).st).Nonempty ∧
    ∀ s ∈ governingAt S id r.1 r.2.key (r.2.stateBefore 0 0).st, 0 < total s.snapshot.weights
  simp only [governingAt, dite_eq_left (show 1 ≤ Fintype.card (Fin 1) by simp)]
  dsimp [Model.Run.stateBefore]
  dsimp [Model.Run.initWorld, Model.protoOf, Shape.compiled, Shape.compile, Shape.compiledW,
    Shape.compileW, Shape.unweighted, goldilocks, Goldilocks.NodeAsChainShape.shape,
    Goldilocks.NodeAsChainShape.familyOps, nodeOps, Dynasty.Store.init, initial]
  refine ⟨⟨_, _, Or.inl rfl, rfl⟩, ?_⟩
  rintro s ⟨p, hp | hp, rfl⟩ <;> subst hp <;>
    simp [reindexSource, source, Snapshot.reindex, canonicalRegistry, Valset.membersOn,
      Valset.genesis, total, mass]

/-- The canonical registry's governing tables at the first cut of a valid coverage run
exist and have positive total weight. -/
theorem run_coverage_genesis_positive :
    ∃ (S : Goldilocks.AsChainShape.Setup) (r : (WSys (goldilocks S id) (Fin 1)).Run),
      (WSys _ (Fin 1)).Valid r ∧ r.2.point.HonestAt 0 (r.2.cutTime 0) ∧
      ((interface S id).governing r 0 0).Nonempty ∧
      ∀ s ∈ (interface S id).governing r 0 0, 0 < total s.snapshot.weights := by
  let S : Goldilocks.AsChainShape.Setup :=
    { genesisRoot := 0, δt := 1, k := 2, two_le_k := by decide,
      c := 2, two_le_c := by decide, vote := Goldilocks.AsChainShape.stock }
  let F := goldilocks S id
  obtain ⟨rho, hp, _, _, hv, _, _⟩ := Shape.coverage (Shape.unweighted F) point (by decide)
    (by simpa using Equiv.refl (Fin 1)) (extremalSel (Shape.unweighted F) point.env)
    (extremalSel_admits (Shape.unweighted F) point.env) 0
  let r : (WSys F (Fin 1)).Run := ⟨point.env, rho⟩
  have honest : rho.point.HonestAt 0 (rho.cutTime 0) := by
    rw [hp]
    exact Finset.notMem_empty _
  exact ⟨S, r, hv, honest, governing_genesis_positive S r⟩

end Consensus.Goldilocks.Test.Dynasty.Coverage

end
