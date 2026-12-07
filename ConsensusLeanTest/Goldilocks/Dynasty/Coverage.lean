module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Store
public import ConsensusLean.Proofs.RegimesRealizable.Main

public section

namespace Consensus.Goldilocks.Test.Dynasty.Coverage

open Consensus Consensus.Goldilocks Consensus.Goldilocks.Dynasty
open Consensus.Goldilocks.Dynasty.AsChainShape
open Consensus.Shape

@[expose] noncomputable def zeroPolicy (n : Nat) : Valset.Policy (Fin n) where
  State := Unit
  init := ()
  request _ _ _ := ()
  handoff _ _ _ := ()
  captured _ _ := 0
  authorized _ := False
  owner _ := none
  nonce _ := 0
  installedPair _ := ⟨[], []⟩

@[expose] noncomputable def zeroConfig : AdapterConfig (Fin 1) where
  policies M n :=
    { policy := if h : n = Fintype.card (Fin 1) then h ▸ M else zeroPolicy n
      decode := Blocks.decodeTxs
      epochOf := id
      decode_approved := fun _ => rfl }
  policy_eq _ := by simp
  signed _ _ _ _ := False

private def point : EnvPoint (Fin 1) where
  env := ⟨1, by decide, 1, by decide, fun _ _ => false⟩
  faultyAt _ := ∅
  faultyAt_mono := fun _ _ _ => Finset.Subset.refl _
  horizon := 0
  submit _ _ := []

private theorem zero_governing_not_bound (S : Goldilocks.AsChainShape.Setup)
    (r : (WSys (goldilocks S (fun n => (zeroConfig.policies (zeroPolicy 1) n).toFGPolicy))
      (Fin 1)).Run) :
    ∃ s ∈ (interface S (zeroConfig.policies (zeroPolicy 1))).governing r 0 0,
      ¬ Valset.Bound (V := Fin 1) (zeroPolicy 1)
        (interface S (zeroConfig.policies (zeroPolicy 1))) r s := by
  classical
  let P := fun n => (zeroConfig.policies (zeroPolicy 1) n).toFGPolicy
  let sp := S.params (Model.pubOf r.1) (by simp)
  let st := ((r.2.stateBefore 0 0).st.1 (by simp))
  let head := (Goldilocks.goldilocksNode sp).head
    st.envelope.node.ac st.fg.toStore.toFrame st.envelope.now
  let chain := (st.fg.chains head.root).map (Store.blockView encodeAC)
  let s := reindexSource r.2.key (source sp.toParams.fg (P _) chain (st.fg.cfg head.root).previous)
  refine ⟨s, ?_, ?_⟩
  · change governing S P r 0 0 s
    simp only [governing, dite_eq_left (show 1 ≤ Fintype.card (Fin 1) by simp)]
    exact ⟨_, Or.inl rfl, rfl⟩
  · intro hb
    have hpos := hb.2.2.2
    change 0 < total s.snapshot.weights at hpos
    dsimp [s, st, reindexSource, source, Snapshot.reindex, Model.Run.stateBefore] at hpos
    dsimp [Model.Run.initWorld, Model.protoOf, Shape.compiled, Shape.compile,
      Shape.compiledW, Shape.compileW, Shape.unweighted, goldilocks,
          Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps, nodeOps, Dynasty.Store.init, initial,
      P, zeroConfig, policyRegistry] at hpos
    simp [zeroPolicy, total, mass] at hpos

/-- Unsupported policies need not have positive seed weight, even on a valid run.
Consequently their governing sources cannot satisfy the advertised binding contract. -/
theorem run_coverage_requires_supported :
    ∃ (S : Goldilocks.AsChainShape.Setup)
      (r : (WSys (goldilocks S
        (fun n => (zeroConfig.policies (zeroPolicy 1) n).toFGPolicy)) (Fin 1)).Run),
      (WSys _ (Fin 1)).Valid r ∧ r.2.point.HonestAt 0 (r.2.cutTime 0) ∧
      ∃ s ∈ (interface S (zeroConfig.policies (zeroPolicy 1))).governing r 0 0,
        ¬ Valset.Bound (V := Fin 1) (zeroPolicy 1)
          (interface S (zeroConfig.policies (zeroPolicy 1))) r s := by
  let S : Goldilocks.AsChainShape.Setup :=
    { genesisRoot := 0, δt := 1, k := 2, two_le_k := by decide,
      c := 2, two_le_c := by decide, vote := Goldilocks.AsChainShape.stock }
  let F := goldilocks S (fun n => (zeroConfig.policies (zeroPolicy 1) n).toFGPolicy)
  obtain ⟨rho, hp, _, _, hv, _, _⟩ := Shape.coverage (Shape.unweighted F) point (by decide)
    (by simpa using Equiv.refl (Fin 1)) (extremalSel (Shape.unweighted F) point.env)
    (extremalSel_admits (Shape.unweighted F) point.env) 0
  let r : (WSys F (Fin 1)).Run := ⟨point.env, rho⟩
  have honest : rho.point.HonestAt 0 (rho.cutTime 0) := by
    rw [hp]
    exact Finset.notMem_empty _
  exact ⟨S, r, hv, honest, zero_governing_not_bound S r⟩

end Consensus.Goldilocks.Test.Dynasty.Coverage

end
