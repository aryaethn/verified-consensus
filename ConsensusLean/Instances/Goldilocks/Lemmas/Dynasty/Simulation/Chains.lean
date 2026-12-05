module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Targets
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Engine
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {st : Goldilocks.Store sp.toParams (AC.Payload sp.n)}
  {acp₀ : AC.Payload sp.n}
  (hc : Coherent st.tree) (hg : sp.toParams.genesisBlock acp₀ ∈ st.tree)
  (ha : ∀ B ∈ st.tree, st.Anc (sp.toParams.genesisBlock acp₀) B)

include hc ha in
/-- Genesis ancestry identifies the actual lookup parent, without a key invariant. -/
private theorem chainTo_fuel {B : Blk sp} (hB : B ∈ st.tree)
    {f k : Nat} (hf : B.slot < f) (hk : B.slot < k) :
    chainTo st.blocks f B = chainTo st.blocks k B := by
  induction f generalizing B k with
  | zero => omega
  | succ f ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [chainTo_succ_eq]
      split_ifs with hgen
      · rfl
      · obtain he | ⟨P, _, e⟩ :=
          (Relation.ReflTransGen.cases_tail_iff _ _ _).1 (ha B hB)
        · exact (hgen (congrArg Block.root he)).elim
        · have hp : B.parent.bind st.blocks = some P := by
            rw [e.2.2, Option.bind_some]; exact e.1
          rw [hp]
          have hlt := hc.2 P e.1 B hB e.2.2
          exact congrArg (· ++ [headerOf sp B]) (ih e.1 (by omega) (by omega))

include hc hg ha in
/-- Ancestry gives prefix inclusion for a genesis-rooted coherent held tree. -/
theorem chainTo_prefix {B C : Blk sp} (h : st.Anc B C) :
    (chainTo st.blocks (B.slot + 1) B).IsPrefix
      (chainTo st.blocks (C.slot + 1) C) := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @tail P C h e ih =>
    have hCg : C.root ≠ sp.genesisRoot := by
      intro he
      have hEq := hc.1 e.2.1 hg he
      have hlt := hc.2 P e.1 C e.2.1 e.2.2
      rw [hEq] at hlt
      change P.slot < 0 at hlt
      omega
    have hlt := hc.2 P e.1 C e.2.1 e.2.2
    have hp : C.parent.bind st.blocks = some P := by
      rw [e.2.2, Option.bind_some]; exact e.1
    conv_rhs => rw [chainTo_succ_eq, ite_eq_right hCg, hp]
    dsimp only
    rw [chainTo_fuel hc ha e.1 hlt (Nat.lt_succ_self _)]
    exact ih.trans (List.prefix_append _ _)

omit hc hg ha in
/-- Dynasty reads are nested already from local reachability and the AC frame law. -/
theorem engine_nested {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (Shape.compiled (AsChainShape.goldilocks S P)) E) :
    (Shape.chainTrace rho).Nested .finalized .confirmed := by
  intro v i _ _
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hr := engine_reachable S P rho hn v i
  have hs := store_local _ _ _ _ _ _ hr
  obtain ⟨_, hc, hg, ha, _, _, _, _, _, _, _, _, hframe, _⟩ := hs
  have hC := (AC.acConfirmed_lower hframe
    (stateAt S P rho hn v i).envelope.node.ac
    (stateAt S P rho hn v i).envelope.now).1
  rw [read_eq_out S P rho hn, read_eq_out S P rho hn]
  simp only [outOf]
  exact chainTo_prefix hc hg ha hC.2

end Consensus.Goldilocks.Dynasty.Simulation

end
