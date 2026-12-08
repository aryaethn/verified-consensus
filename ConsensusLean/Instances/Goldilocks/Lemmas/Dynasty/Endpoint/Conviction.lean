module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Evidence
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Targets
public import ConsensusLean.Lemmas.Problem.Valset.Basic
import ConsensusLean.Lemmas.Tactic.Linarith

public section
namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Model (pubOf)

/-- Native indexed evidence in held chains convicts the actual signer person.
The conclusion is membership, so arbitrary source weights can be transported. -/
theorem evidence_convicts {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (u v : V) (i j : Nat)
    {c d : List (FGBlock (Fintype.card V))} {h : Nat} {k : Fin (Fintype.card V)}
    (hc : ∀ b ∈ c, ∃ B ∈ (stateAt S epochOf rho hn u i).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = b)
    (hd : ∀ b ∈ d, ∃ B ∈ (stateAt S epochOf rho hn v j).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = b)
    (he : EvidenceAt c d h k) :
    rho.key k ∈ convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j) := by
  classical
  obtain ⟨a, ha, b, hb, hak, hbk, hab, _⟩ := he
  obtain ⟨X, hX, hax⟩ := List.mem_flatMap.mp ha
  obtain ⟨Y, hY, hby⟩ := List.mem_flatMap.mp hb
  obtain ⟨BX, hBX, rfl⟩ := hc X hX
  obtain ⟨BY, hBY, rfl⟩ := hd Y hY
  have hav := held_att_in_view_at S epochOf rho hn u i hBX hax
  have hbv := held_att_in_view_at S epochOf rho hn v j hBY hby
  simp only [convicted, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨attObj a, Or.inl hav, attObj b, Or.inr hbv, ?_, ?_, ?_⟩
  · simp [Model.Run.signerOf, attObj, Model.Obj.signer?, Model.Obj.auth, hak]
  · simp [Model.Run.signerOf, attObj, Model.Obj.signer?, Model.Obj.auth, hbk]
  · exact (Goldilocks.Simulation.conflictsIff_iff.mp
      Goldilocks.Simulation.conflicts_iff S.vote _ _ _).mpr ⟨a, b, rfl, rfl, hab⟩

/-- The native integer intersection margin entails the rational one-third
accountability bound after transport through the run's actual key map. -/
theorem evidence_weight_bound {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (u v : V) (i j : Nat)
    {c d : List (FGBlock (Fintype.card V))} {h : Nat}
    (hc : ∀ b ∈ c, ∃ B ∈ (stateAt S epochOf rho hn u i).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = b)
    (hd : ∀ b ∈ d, ∃ B ∈ (stateAt S epochOf rho hn v j).fg.toStore.tree,
      Store.blockView AsChainShape.encodeAC B = b)
    (w : Weight (Fin (Fintype.card V))) (bad : Finset (Fin (Fintype.card V)))
    (he : ∀ k ∈ bad, EvidenceAt c d h k)
    (hb : 2 * ((2 * total w + 2) / 3) - total w ≤ mass w bad) :
    (1 / 3 : ℚ) * (total (Valset.pull rho.key w) : ℚ) ≤
      (mass (Valset.pull rho.key w)
        (convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)) : ℚ) := by
  classical
  have sub : bad ⊆
      (convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)).map
        rho.key.symm.toEmbedding := by
    intro k hk
    exact Finset.mem_map.mpr ⟨rho.key k,
      evidence_convicts S epochOf rho hn u v i j hc hd (he k hk), by simp⟩
  have hm : mass w bad ≤ mass w
      ((convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)).map
        rho.key.symm.toEmbedding) := Finset.sum_le_sum_of_subset sub
  rw [Valset.total_pull, Valset.mass_pull]
  have integer : total w ≤ 3 * mass w
      ((convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)).map
        rho.key.symm.toEmbedding) := by omega
  have rational : (total w : ℚ) ≤ 3 *
      (mass w ((convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)).map
        rho.key.symm.toEmbedding) : ℚ) := by exact_mod_cast integer
  linarith

end Consensus.Goldilocks.Dynasty.Simulation
end
