module
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.State
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree

public section

/-! # FG viability of a delivered proposal

At a single cut, a maximum-height entry on the proposal's line can witness its viability,
even when the proposal itself is no longer viable. The entry must be in the actual walk domain.

For bounded-window transfer, the observer may be behind the proposer but not ahead. If it has
reached a top justification at the same maximum, that justification must already have been top at
the proposal cut with the same root. These are window hypotheses, not consequences of delivery
or of the FG local execution contract.
-/

namespace Consensus.Goldilocks.Store.Growing

variable {P : Params} {ACP : Type} {acp₀ : ACP}

/-- **Viability at a cut that may follow an FG crossing.** Start with a held descendant `C` of
the proposal `b` in the actual domain `S` (possibly `C = b`). If `C` is not viable, use a
maximum-height entry instead. Only entries at that maximum, and only when it is strictly above
`C`'s height, must extend `b` and belong to `S`; lower competing branches need not be excluded. -/
theorem proposal_line_mem_viableTree_of_entries {st : Store P ACP} (hr : st.Reachable acp₀)
    {S : Set (NodeBlock P ACP)} {b C : NodeBlock P ACP}
    (hFb : st.Anc st.F b) (hC : C ∈ st.tree) (hCS : C ∈ S) (hbC : st.Anc b C)
    (hentry : (st.σ C.root).h < st.hmax →
      ∀ E ∈ st.tree, (st.σ E.root).Th = E.root → (st.σ E.root).h = st.hmax → E ∈ S ∧ st.Anc b E) :
    ∀ B ∈ S, st.toFrame.Anc st.toFrame.F B → st.toFrame.Anc B b →
      B ∈ st.toFrame.viableTree S := by
  have witness {W : NodeBlock P ACP} (hW : W ∈ st.tree) (hWS : W ∈ S)
      (hbW : st.Anc b W) (hv : st.IsViable W) :
      ∀ B ∈ S, st.toFrame.Anc st.toFrame.F B → st.toFrame.Anc B b →
        B ∈ st.toFrame.viableTree S := by
    intro B hBS hFB hBb
    have hWv : W ∈ st.toFrame.viableHeads := by
      rw [toFrame_viableHeads]
      exact ⟨hW, hFb.trans hbW, hv⟩
    have hbW' : st.toFrame.Anc b W := by
      change Goldilocks.Anc st.toFrame.tree b W
      rw [toFrame_tree]
      exact Goldilocks.Anc.restrict hFb hbW
    exact ⟨hBS, hFB, W, hWS, hWv, hBb.trans hbW'⟩
  by_cases hv : st.IsViable C
  · exact witness hC hCS hbC hv
  have hlt : (st.σ C.root).h < st.hmax :=
    Nat.lt_of_not_ge (fun h => hv ((isViable_iff st C).2 (Or.inl h)))
  obtain ⟨-, -, -, -, -, ⟨W, hW, hWh⟩, -⟩ := cache_invariants P ACP acp₀ st hr
  obtain ⟨⟨E, hE, hEr, -, hEh, hET⟩, -⟩ := entry_state_of_source P ACP acp₀ st hr W hW
  have hEM : (st.σ E.root).h = st.hmax := hEh.trans hWh
  obtain ⟨hES, hbE⟩ := hentry hlt E hE (hET.trans hEr.symm) hEM
  exact witness hE hES hbE ((isViable_iff st E).2 (Or.inl hEM.ge))

variable {H : Time → Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}

/-- A delivered child of an honest proposer's viable parent is viable at an honest observation
whose FG maximum is no greater than the proposer's. In the tight case where the observation's
justification is immediately below the common maximum, the top justification must agree. -/
theorem proposal_isViable_at (hr : Goldilocks.Growing.FGLocalRun acp₀ H U tr)
    {p y : Fin P.n} {i j : Nat} (hp : p ∈ H (tr.time i)) (hy : y ∈ H (tr.time j))
    {D b : NodeBlock P ACP} (hD : D ∈ (tr.store p i).tree)
    (hv : (tr.store p i).IsViable D) (hpar : b.parent = some D.root)
    (hb : b ∈ (tr.store y j).tree)
    (hmax : (tr.store y j).hmax ≤ (tr.store p i).hmax)
    (htop : (tr.store y j).hmax = (tr.store p i).hmax →
      (tr.store y j).hj + 1 = (tr.store y j).hmax →
      (tr.store p i).hj + 1 = (tr.store p i).hmax ∧ (tr.store p i).J = (tr.store y j).J) :
    (tr.store y j).IsViable b := by
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => hr.time_mono hk.le
  have hj : ∀ k < j, tr.time k ≤ tr.time j := fun _ hk => hr.time_mono hk.le
  have hry := hr.store_reachable hy
  obtain ⟨D', hD', hrD', -⟩ := hry.step_σ hb hpar
  have he : D' = D := hr.coherent.1
    (hr.tree_subset y j _ (hr.time_nonneg j) hj hy hD')
    (hr.tree_subset p i _ (hr.time_nonneg i) hi hp hD) hrD'
  subst D'
  have hσ := σ_eq_of_held hr (hr.time_nonneg i) (hr.time_nonneg j) hp hy hi hj hD hD'
  have hDb : (tr.store y j).Anc D b := .single ⟨hD', hb, hpar⟩
  have hheight := Healing.h_le_of_store_anc hry hDb
  rw [← hσ] at hheight
  rw [Store.isViable_iff] at hv ⊢
  rcases hv with hh | ⟨hh, hgap⟩
  · exact Or.inl (hmax.trans (hh.trans hheight))
  · by_cases h : (tr.store y j).hmax ≤ ((tr.store y j).σ b.root).h
    · exact Or.inl h
    refine Or.inr ⟨by omega, ?_⟩
    obtain ⟨-, -, -, ⟨W, hW, -, hWj⟩, hWmax, -, -⟩ := cache_invariants P ACP acp₀ _ hry
    obtain ⟨c, -, -, -, hc⟩ := chain_state_of_chain P ACP acp₀ _ hry W hW
    have hlt : (tr.store y j).hj < (tr.store y j).hmax :=
      hWj ▸ ((FG.chain_invariants P.fg _ _ hc).2.2.1).trans_le (hWmax W hW)
    by_cases htopY : (tr.store y j).hj + 1 = (tr.store y j).hmax
    · obtain ⟨htopP, hJ⟩ := htop (by omega) htopY
      have hJD : (tr.store p i).Anc (tr.store p i).J D := hgap.resolve_left (by omega)
      have hJD' := anc_transfer hr (hr.time_nonneg i) (hr.time_nonneg j) hp hy hi hj hJD hD'
      exact Or.inr (hJ ▸ hJD'.trans hDb)
    · exact Or.inl (by omega)

/-- At any honest tick, read, or cast cut satisfying the window bounds, a delivered proposal in
the restricted domain `S` witnesses viability for every block of `S` between `F` and itself. -/
theorem proposal_line_mem_viableTree_of_le (hr : Goldilocks.Growing.FGLocalRun acp₀ H U tr)
    {p y : Fin P.n} {i j : Nat} (hp : p ∈ H (tr.time i)) (hy : y ∈ H (tr.time j))
    {D b : NodeBlock P ACP} (hD : D ∈ (tr.store p i).tree)
    (hv : (tr.store p i).IsViable D) (hpar : b.parent = some D.root)
    (hb : b ∈ (tr.store y j).tree) (hFb : (tr.store y j).Anc (tr.store y j).F b)
    (hmax : (tr.store y j).hmax ≤ (tr.store p i).hmax)
    (htop : (tr.store y j).hmax = (tr.store p i).hmax →
      (tr.store y j).hj + 1 = (tr.store y j).hmax →
      (tr.store p i).hj + 1 = (tr.store p i).hmax ∧ (tr.store p i).J = (tr.store y j).J)
    {S : Set (NodeBlock P ACP)} (hbS : b ∈ S) :
    let Φ := (tr.store y j).toFrame
    ∀ B ∈ S, Φ.Anc Φ.F B → Φ.Anc B b → B ∈ Φ.viableTree S := by
  intro Φ B hBS hFB hBb
  have hhead : b ∈ Φ.viableHeads := by
    change b ∈ (tr.store y j).toFrame.viableHeads
    rw [toFrame_viableHeads]
    exact ⟨hb, hFb, proposal_isViable_at hr hp hy hD hv hpar hb hmax htop⟩
  exact ⟨hBS, hFB, b, hbS, hhead, hBb⟩

/-- Proposal-line viability at a cut sharing the proposer's FG maximum and top justification. -/
theorem proposal_line_mem_viableTree_at (hr : Goldilocks.Growing.FGLocalRun acp₀ H U tr)
    {p y : Fin P.n} {i j : Nat} (hp : p ∈ H (tr.time i)) (hy : y ∈ H (tr.time j))
    {D b : NodeBlock P ACP} (hD : D ∈ (tr.store p i).tree)
    (hv : (tr.store p i).IsViable D) (hpar : b.parent = some D.root)
    (hb : b ∈ (tr.store y j).tree) (hFb : (tr.store y j).Anc (tr.store y j).F b)
    (hmax : (tr.store y j).hmax = (tr.store p i).hmax)
    (htop : (tr.store y j).hj + 1 = (tr.store y j).hmax →
      (tr.store p i).hj + 1 = (tr.store p i).hmax ∧ (tr.store p i).J = (tr.store y j).J)
    {S : Set (NodeBlock P ACP)} (hbS : b ∈ S) :
    let Φ := (tr.store y j).toFrame
    ∀ B ∈ S, Φ.Anc Φ.F B → Φ.Anc B b → B ∈ Φ.viableTree S :=
  proposal_line_mem_viableTree_of_le hr hp hy hD hv hpar hb hFb hmax.le (fun _ => htop) hbS

end Consensus.Goldilocks.Store.Growing

end
