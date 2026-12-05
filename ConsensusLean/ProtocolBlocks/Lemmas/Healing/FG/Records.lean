module
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Healing/Retention/Records.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

/-- Two self-entries at the same height below one held carrier are the same block. -/
theorem self_entries_eq {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {X J Y : NodeBlock P ACP}
    (hX : X ∈ st.tree) (hJ : J ∈ st.tree) (hXY : st.Anc X Y) (hJY : st.Anc J Y)
    (hh : (st.σ X.root).h = (st.σ J.root).h)
    (hXT : (st.σ X.root).Th = X.root) (hJT : (st.σ J.root).Th = J.root) : X = J := by
  have hcoh := (Goldilocks.Store.accepted_tree P ACP acp₀ st hr).2.1
  apply hcoh.1 hX hJ
  rcases Anc.total hcoh hXY hJY with h | h
  · exact hXT.symm.trans ((Goldilocks.Healing.Th_eq_of_anc hr h hh.symm).symm.trans hJT)
  · exact hXT.symm.trans ((Goldilocks.Healing.Th_eq_of_anc hr h hh).trans hJT)

/-- One accepted block: its justification is the parent's, or the parent's entry at the parent's
height; its pending pairs are the parent's or the parent's `(h, T_h)`. -/
private theorem step_pending {gp : FG.FGParams} {σ σ' : FG.ChainState gp.n}
    {B : FG.FGBlock gp.n} (h : gp.stateTransition σ B = some σ') :
    ((σ'.J = σ.J ∧ σ'.hj = σ.hj) ∨ (σ'.J = σ.Th ∧ σ'.hj = σ.h)) ∧
      ∀ p ∈ σ'.pending, p ∈ σ.pending ∨ p = (σ.h, σ.Th) := by
  refine ⟨(Goldilocks.Store.step_fields h).2, ?_⟩
  obtain ⟨-, rfl⟩ := gp.stateTransition_eq_some.1 h
  obtain ⟨f, pr, t, he⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he]
  dsimp only
  obtain ⟨F, hF, σ₁, rfl, -, hcase⟩ := gp.heightEvents_cases
    { σ with s := B.slot, L := B.root, fin := f, prog := pr, target := t }
  rcases hcase with ⟨-, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he'] <;> intro q hq
  · simp only [FG.ChainState.advance] at hq
    rcases List.mem_append.1 (List.mem_of_mem_drop hq) with hq | hq
    · exact Or.inl (List.mem_filter.1 hq).1
    · exact Or.inr (List.mem_singleton.1 hq)
  · simp only [FG.ChainState.advance] at hq
    exact Or.inl (List.mem_filter.1 hq).1
  · exact Or.inl (List.mem_filter.1 hq).1

/-- **The justification and the pending pairs of a held block name entries of its chain**
(G0.2 (h)): the justification at `h_j ≥ 1`, and each pending pair `(j, T)`, is the root of an
ancestor whose state has height `j` and itself as entry. -/
theorem chain_pairs_entry {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    (1 ≤ (st.σ W.root).hj → ∃ Z ∈ st.tree, st.Anc Z W ∧ Z.root = (st.σ W.root).J ∧
      (st.σ Z.root).h = (st.σ W.root).hj ∧ (st.σ Z.root).Th = Z.root) ∧
    ∀ p ∈ (st.σ W.root).pending, ∃ Z ∈ st.tree, st.Anc Z W ∧ Z.root = p.2 ∧
      (st.σ Z.root).h = p.1 ∧ (st.σ Z.root).Th = Z.root := by
  have hA := (Store.accepted_tree _ _ _ _ hr).2.2.2 W hW
  clear hW
  induction hA with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, σ_genesis hr]
    exact ⟨fun h => absurd h (by simp [FG.ChainState.init]),
      fun p hp => by simp [FG.ChainState.init] at hp⟩
  | tail _ hYW ih =>
    obtain ⟨-, -, -, ht⟩ := step_σ hr hYW.2.1 hYW.2.2
    obtain ⟨⟨E, hE, hEr, hEY, hEh, hET⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hr _ hYW.1
    have hET' := hET.trans hEr.symm
    obtain ⟨hJ, hpend⟩ := step_pending ht
    refine ⟨fun h1 => ?_, fun p hp => ?_⟩
    · rcases hJ with ⟨hJ, hj⟩ | ⟨hJ, hj⟩
      · obtain ⟨Z, hZ, hZY, hZr, hZh, hZT⟩ := ih.1 (by rw [← hj]; exact h1)
        exact ⟨Z, hZ, hZY.tail hYW, hZr.trans hJ.symm, hZh.trans hj.symm, hZT⟩
      · exact ⟨E, hE, hEY.tail hYW, hEr.trans hJ.symm, hEh.trans hj.symm, hET'⟩
    · rcases hpend p hp with hp | rfl
      · obtain ⟨Z, hZ, hZY, hZr, hZh, hZT⟩ := ih.2 p hp
        exact ⟨Z, hZ, hZY.tail hYW, hZr, hZh, hZT⟩
      · exact ⟨E, hE, hEY.tail hYW, hEr, hEh, hET'⟩


end Consensus.ProtocolBlocks

end
