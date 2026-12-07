module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.FinalityPair

public section

/-! # Justifications and finality pairs of a reachable FG store -/

namespace Consensus.Goldilocks.Healing.Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- A pending pair of the new state is old or is the new state's justification. -/
private theorem step_pending_just {gp : FG.FGParams} {σ σ' : FG.ChainState gp.n}
    {B : FG.FGBlock gp.n} (h : gp.stateTransition σ B = some σ') :
    ∀ p ∈ σ'.pending, p ∈ σ.pending ∨ p = (σ'.hj, σ'.J) := by
  obtain ⟨-, rfl⟩ := gp.stateTransition_eq_some.1 h
  obtain ⟨f, pr, t, he⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he]
  obtain ⟨F, hF, σ₁, rfl, -, hcase⟩ := gp.heightEvents_cases
    { σ with s := B.slot, L := B.root, fin := f, prog := pr, target := t }
  rcases hcase with ⟨-, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he'] <;> intro q hq
  · simp only [FG.ChainState.advance] at hq ⊢
    rcases List.mem_append.1 (List.mem_of_mem_drop hq) with hq | hq
    · exact Or.inl (List.mem_filter.1 hq).1
    · exact Or.inr (List.mem_singleton.1 hq)
  · exact Or.inl (List.mem_filter.1 hq).1
  · exact Or.inl (List.mem_filter.1 hq).1

/-- Every pending pair of a held state is the justification of a held state on
its own chain. -/
theorem pending_justified (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    ∀ p ∈ (st.σ W.root).pending, ∃ B ∈ st.tree, st.Anc B W ∧ (st.σ B.root).hj = p.1 ∧
      (st.σ B.root).J = p.2 := by
  have hA := (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.2.2 W hW
  clear hW
  induction hA with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, hr.σ_genesis]
    intro p hp
    simp [FG.ChainState.init] at hp
  | @tail Y W' _ hYW ih =>
    obtain ⟨-, -, -, ht⟩ := hr.step_σ hYW.2.1 hYW.2.2
    intro p hp
    rcases step_pending_just ht p hp with hp | rfl
    · obtain ⟨B, hB, hBY, hh, hJ⟩ := ih p hp
      exact ⟨B, hB, hBY.tail hYW, hh, hJ⟩
    · exact ⟨W', hYW.2.1, .refl, rfl, rfl⟩

/-- A finality pair of a held state is its own justification or one of its pending pairs;
in either case it is the justification of a held state. -/
theorem finalityPair_justified (hr : st.Reachable acp₀) {W : NodeBlock P ACP}
    (hW : W ∈ st.tree) {Λ : FG.Record} {p : Nat × Nat}
    (hp : Λ.finalityPair (st.σ W.root) = some p) :
    ∃ B ∈ st.tree, (st.σ B.root).hj = p.1 ∧ (st.σ B.root).J = p.2 := by
  unfold FG.Record.finalityPair at hp
  split_ifs at hp
  · cases hp
    exact ⟨W, hW, rfl, rfl⟩
  · rcases FG.Record.foldl_newest_mem_or_initial hp with h' | h'
    · cases h'
    · obtain ⟨B, hB, _, hh, hJ⟩ := pending_justified hr hW p (List.mem_filter.1 h').1
      exact ⟨B, hB, hh, hJ⟩

end Consensus.Goldilocks.Healing.Store

end
