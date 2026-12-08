module
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.State
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.ViableEntry

public section

/-! # FG viability of a delivered proposal

At a single cut, the witness is a proposal-line block in the actual walk domain. It need
not be an entry, and can be one height below the maximum if it extends the justification.

For bounded-window transfer, the observer may be behind the proposer but not ahead. If it has
reached a top justification at the same maximum, that justification must already have been top at
the proposal cut with the same root. These are window hypotheses, not consequences of delivery
or of the FG local execution contract.
-/

namespace Consensus.Goldilocks.Store.Growing

variable {P : Params} {ACP : Type} {acp₀ : ACP}

/-- A viable held descendant `W` of `b` in the actual walk domain `S` puts every block of `S`
between `F` and `b` in the viable tree of `S`. -/
private theorem line_mem_viableTree_of_viable {st : Store P ACP}
    {S : Set (NodeBlock P ACP)} {b W : NodeBlock P ACP}
    (hFb : st.Anc st.F b) (hW : W ∈ st.tree) (hWS : W ∈ S) (hbW : st.Anc b W)
    (hv : st.IsViable W) :
    ∀ B ∈ S, st.toFrame.Anc st.toFrame.F B → st.toFrame.Anc B b →
      B ∈ st.toFrame.viableTree S := by
  have hbW' : st.toFrame.Anc b W := by
    change Goldilocks.Anc st.toFrame.tree b W
    rw [toFrame_tree]
    exact Goldilocks.Anc.restrict hFb hbW
  intro B hBS hFB hBb
  have hWv : W ∈ st.toFrame.viableHeads := by
    rw [toFrame_viableHeads]
    exact ⟨hW, hFb.trans hbW, hv⟩
  exact ⟨hBS, hFB, W, hWS, hWv, hBb.trans hbW'⟩

/-- **Viability at a cut that may follow an FG crossing.** A held descendant `W` of `b` in the
actual walk domain (possibly `b` itself) suffices at the maximum height, or one height below it
if `W` extends the justification. A competing or late maximum-height entry need not be in `S`
or on the proposal's line. -/
theorem proposal_line_mem_viableTree_of_height {st : Store P ACP}
    {S : Set (NodeBlock P ACP)} {b W : NodeBlock P ACP}
    (hFb : st.Anc st.F b) (hW : W ∈ st.tree) (hWS : W ∈ S) (hbW : st.Anc b W)
    (hheight : st.hmax ≤ (st.σ W.root).h ∨
      (st.hmax ≤ (st.σ W.root).h + 1 ∧ st.Anc st.J W)) :
    ∀ B ∈ S, st.toFrame.Anc st.toFrame.F B → st.toFrame.Anc B b →
      B ∈ st.toFrame.viableTree S := by
  refine line_mem_viableTree_of_viable hFb hW hWS hbW ?_
  rw [isViable_iff]
  by_cases h : st.hmax ≤ (st.σ W.root).h
  · exact Or.inl h
  · obtain ⟨hnear, hJ⟩ := hheight.resolve_left h
    exact Or.inr ⟨by omega, Or.inr hJ⟩

/-- **(H1) The proposal line is above the reset height**: the line witness `W` has a state of
height at least `hz + 1`, where `hz` is the reset snapshot height (`H_z`). -/
def LineAboveReset (st : Store P ACP) (hz : Nat) (W : NodeBlock P ACP) : Prop :=
  hz + 1 ≤ (st.σ W.root).h

theorem lineAboveReset_iff {st : Store P ACP} {hz : Nat} {W : NodeBlock P ACP} :
    LineAboveReset st hz W ↔ hz + 1 ≤ (st.σ W.root).h := Iff.rfl

/-- **(H2) High left entries are below the line**: every held entry of height at least
`hz + 1` that a held descendant has left (an FG crossing) is a store ancestor of `W`. -/
def HighEntriesBelow (st : Store P ACP) (hz : Nat) (W : NodeBlock P ACP) : Prop :=
  ∀ E ∈ st.tree, ∀ C, (st.σ E.root).Th = E.root → hz + 1 ≤ (st.σ E.root).h →
    st.Anc E C → (st.σ E.root).h < (st.σ C.root).h → st.Anc E W

theorem highEntriesBelow_iff {st : Store P ACP} {hz : Nat} {W : NodeBlock P ACP} :
    HighEntriesBelow st hz W ↔ ∀ E ∈ st.tree, ∀ C, (st.σ E.root).Th = E.root →
      hz + 1 ≤ (st.σ E.root).h → st.Anc E C → (st.σ E.root).h < (st.σ C.root).h →
        st.Anc E W := Iff.rfl

/-- **(H2) from comparability at the top of the line.** If every high left entry is comparable
with `W`, and no held block strictly above `W` has a strict descendant (at a store whose blocks
are at most one slot past `W`'s), then every high left entry is below `W`. -/
theorem highEntriesBelow_of_comparable {st : Store P ACP} {hz : Nat} {W : NodeBlock P ACP}
    (hcmp : ∀ E ∈ st.tree, ∀ C, (st.σ E.root).Th = E.root → hz + 1 ≤ (st.σ E.root).h →
      st.Anc E C → (st.σ E.root).h < (st.σ C.root).h → st.Anc E W ∨ st.Anc W E)
    (htop : ∀ E C, st.Anc W E → E ≠ W → st.Anc E C → C = E) :
    HighEntriesBelow st hz W := by
  intro E hE C hT hh hEC hlt
  rcases hcmp E hE C hT hh hEC hlt with h | h
  · exact h
  by_cases hEW : E = W
  · exact hEW ▸ .refl
  obtain rfl := htop E C h hEW hEC
  exact absurd hlt (lt_irrefl _)

/-- **Proposal-line viability after an FG reset.** At a reachable store, a held descendant `W`
of `b` in the actual walk domain that satisfies (H1) and (H2) for the reset height `hz` puts
every block of the domain between `F` and `b` in its viable tree. The obligations are those of
the stock reset outcome; their discharge from the drain premises is separate. -/
theorem proposal_line_mem_viableTree_of_entries_below {st : Store P ACP}
    (hr : st.Reachable acp₀) {S : Set (NodeBlock P ACP)} {b W : NodeBlock P ACP}
    (hFb : st.Anc st.F b) (hW : W ∈ st.tree) (hWS : W ∈ S) (hbW : st.Anc b W) {hz : Nat}
    (hHigh : LineAboveReset st hz W) (hCross : HighEntriesBelow st hz W) :
    ∀ B ∈ S, st.toFrame.Anc st.toFrame.F B → st.toFrame.Anc B b →
      B ∈ st.toFrame.viableTree S :=
  line_mem_viableTree_of_viable hFb hW hWS hbW
    (Healing.isViable_of_entries_below hr hW hHigh hCross)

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
