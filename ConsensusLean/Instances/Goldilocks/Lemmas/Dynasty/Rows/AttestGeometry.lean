module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SourceHeld
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry

public section

/-! # Native geometry at an actual attestation attempt -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
open Consensus.Goldilocks.Dynasty.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- The source entry read by the native validator has exactly the source's height. -/
theorem projectedTrace_attest_target_height (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {y : Fin (Fintype.card V)} {k : Nat}
    {C : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    {signed : Option (FG.Att (Fintype.card V))}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S P rho hn).time k))
    (hc : (projectedTrace S P rho hn).CallAt y k (.fg (.attest C signed))) :
    (((projectedTrace S P rho hn).state y k).fg.σ
      (((projectedTrace S P rho hn).state y k).fg.σ C.root).Th).h =
      (((projectedTrace S P rho hn).state y k).fg.σ C.root).h := by
  have ht : 0 ≤ (projectedTrace S P rho hn).time k := by
    rw [projectedTrace_time]
    exact nativeTrace_time_nonneg S P rho hn hv k
  have hle : ∀ q < k, (projectedTrace S P rho hn).time q ≤
      (projectedTrace S P rho hn).time k := by
    intro q hq
    simp only [projectedTrace_time]
    exact nativeTrace_time_mono S P rho hn hv hq.le
  obtain ⟨⟨D, _, hr, _, hh, _⟩, _⟩ :=
    (heldStoreGeometry S P rho hn ((projectedTrace S P rho hn).time k) hv hcol).entry
      y k _ ht le_rfl hle hy C (projectedTrace_attest_held S P rho hn hc)
  rw [← hr]
  exact hh

/-- Earlier holdings remain present at the attest cut, alongside its actual source. -/
theorem projectedTrace_attest_held_pair {y : Fin (Fintype.card V)} {i k : Nat}
    {B C : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    {signed : Option (FG.Att (Fintype.card V))}
    (hik : i ≤ k) (hB : B ∈ ((projectedTrace S P rho hn).state y i).fg.tree)
    (hc : (projectedTrace S P rho hn).CallAt y k (.fg (.attest C signed))) :
    B ∈ ((projectedTrace S P rho hn).state y k).fg.tree ∧
      C ∈ ((projectedTrace S P rho hn).state y k).fg.tree := by
  exact ⟨projectedTrace_tree_mono S P rho hn y hik hB,
    projectedTrace_attest_held S P rho hn hc⟩

end Consensus.Goldilocks.Dynasty
end
