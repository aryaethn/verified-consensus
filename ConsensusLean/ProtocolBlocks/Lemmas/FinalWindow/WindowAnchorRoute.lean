module
public import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowEntry
public import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchors

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Obligations/WindowAnchorRoute.lean`
-/

public section

/-! # Goldilocks Obligations: the store side of the anchor route to window coverage (fixed `δt`)

`δt` is a fixed constant, independent of the honest-proposer gap `g`. Honest proposers are used
only at the four anchors `P₀ ⪯ … ⪯ P₃`; the slots between anchors may be faulty.

* `Store.slot_lt_ThSlot_of_anc`: a held `Z ⪰ A` strictly above the height of `A` has its entry
  slot strictly above `A.slot`.
* `Store.anchor_window_hs`: with `X` the first crossing after `A` and `W.slot ≤ A.slot + δt`,
  every crossing `D ⪯ W` constrained by `finalized_covers_of_window''` is early. The bound is
  exact for this argument: the entry of height `σ[A].h + 1` can be at slot `A.slot + 1`.
* `Store.coverage_of_anchor_window`: coverage for `P₃` at a store holding three anchor steps. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

open Goldilocks.Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- A selected target quorum advances an anchor even before timeout maturity.
Only an equal-height parent needs rows; an already higher parent suffices directly. -/
theorem FGStoreExecution.anchor_height_step_or_crossed {ι : Type}
    {K : QuorumFamily ι P.n} {E : FGExecution P.fg K}
    (C : FGStoreExecution E acp₀ st)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    {A X Pr : NodeBlock P ACP} (hPr : Pr ∈ st.tree) (hX : X ∈ st.tree)
    (hpar : X.parent = some Pr.root) (hAPr : st.Anc A Pr)
    (hgenPr : st.Anc (P.genesisBlock acp₀) Pr)
    (hrows : (st.σ Pr.root).h = (st.σ A.root).h →
      ∃ S : Finset (Fin P.n), (K.model (E.index (C.stateAt Pr.root))).Q S ∧
        ∀ v ∈ S, ∃ a : FG.Att P.n, a.val = v ∧ a.h = (st.σ Pr.root).h ∧
          a.T = (st.σ Pr.root).Th ∧ a.timeout = false ∧
          ((st.σ Pr.root).previousHeightJustified →
            ((st.σ Pr.root).hj, (st.σ Pr.root).J) ∈ (st.σ Pr.root).pending →
            a.fin = some ((st.σ Pr.root).hj, (st.σ Pr.root).J)) ∧
          (a ∈ X.fgPayload ∨ st.OnChain Pr a)) :
    (st.σ A.root).h + 1 ≤ (st.σ X.root).h := by
  have ht := hstep Pr X hPr hX hpar
  have hle := (C.entry_eq_of_anc hstep hAPr).1
  by_cases hh : (st.σ Pr.root).h = (st.σ A.root).h
  · obtain ⟨S, hS, hrow⟩ := hrows hh
    have hj := (C.justify_step hPr ht S hS hrow (fun a ha hah haT =>
      (C.onChain_credit hstep hgenPr ha hah haT).2)).1
    have hi := E.invariant (C.replay X hX)
    rw [C.view_stateAt] at hi
    have hlt := hi.hj_lt_h
    omega
  · have hhX := E.step_ThSlot ht
    rw [C.view_stateAt, C.view_stateAt] at hhX
    rcases hhX with ⟨he, _, _⟩ | ⟨he, _, _⟩ <;> omega

/-- Slots grow along a store ancestry. -/
theorem slot_le_of_anc (hr : st.Reachable acp₀) {A Z : NodeBlock P ACP} (h : st.Anc A Z) :
    A.slot ≤ Z.slot := by
  induction h with
  | refl => exact le_rfl
  | @tail Y Y' _ hYY' ih =>
    obtain ⟨hY, hY', hp⟩ := hYY'
    have := (accepted_tree P ACP acp₀ st hr).2.1.2 Y hY Y' hY' hp
    omega

/-- **(a) The entry slot above an anchor.** In a reachable store, for a held `A ⪯ Z` with
`σ[A].h < σ[Z].h`, `A.slot < σ[Z].ThSlot`. -/
private theorem slot_lt_ThSlot_of_anc (hr : st.Reachable acp₀) {A Z : NodeBlock P ACP}
    (h : st.Anc A Z) (hh : (st.σ A.root).h < (st.σ Z.root).h) :
    A.slot < (st.σ Z.root).ThSlot := by
  suffices key : (st.σ A.root).h < (st.σ Z.root).h → A.slot < (st.σ Z.root).ThSlot from key hh
  clear hh
  induction h with
  | refl => exact fun h => absurd h (lt_irrefl _)
  | @tail Y Y' hAY hYY' ih =>
    intro hlt
    obtain ⟨hY, hY', hp⟩ := hYY'
    obtain ⟨-, -, -, ht⟩ := ProtocolBlocks.step_σ hr hY' hp
    have hsl := (accepted_tree P ACP acp₀ st hr).2.1.2 Y hY Y' hY' hp
    have hAs := slot_le_of_anc hr hAY
    rcases P.fg.stateTransition_ThSlot ht with ⟨e, e', -⟩ | ⟨-, e', -⟩
    · rw [e']; exact ih (e ▸ hlt)
    · rw [e']; change A.slot < Y'.slot; omega

/-- **The `hs` discharge of the anchor window.** In a reachable store, let `X ⪰ A` be at height
`σ[A].h + 1` and `W.slot ≤ A.slot + δt`. Every held `D ⪯ W` with held parent `Z ⪰ X` at height
`σ[X].h` or `σ[X].h + 1` that enters the next height is early (first disjunct), since
`D.slot ≤ W.slot ≤ A.slot + δt < σ[Z].ThSlot + δt`. -/
private theorem anchor_window_hs (hr : st.Reachable acp₀) {A X W : NodeBlock P ACP}
    (hAX : st.Anc A X) (hXh : (st.σ X.root).h = (st.σ A.root).h + 1)
    (hsl : W.slot ≤ A.slot + P.fg.δt) :
    ∀ D ∈ st.tree, ∀ Z ∈ st.tree, D.parent = some Z.root → st.Anc X Z → st.Anc D W →
      ((st.σ Z.root).h = (st.σ X.root).h ∨ (st.σ Z.root).h = (st.σ X.root).h + 1) →
      (st.σ D.root).h = (st.σ Z.root).h + 1 →
      D.slot < (st.σ Z.root).ThSlot + P.fg.δt ∨ (st.σ D.root).hj = (st.σ Z.root).h := by
  intro D _ Z _ _ hXZ hDW _ _
  have hle := Healing.h_le_of_store_anc hr hXZ
  have hlt := slot_lt_ThSlot_of_anc hr (hAX.trans hXZ) (by omega)
  have hD := slot_le_of_anc hr hDW
  exact Or.inl (by omega)

/-- **Window coverage from an anchor window (store form).** In a reachable store, for held
`A ⪯ B₃` with `σ[A].h + 3 ≤ σ[B₃].h` and `B₃.slot ≤ A.slot + δt`, the block `F` of root
`σ[B₃].F` is held and `A ⪯ F` (`finalized_covers_of_window''` with `X` the first crossing after
`A` and `W := B₃`). -/
theorem coverage_of_anchor_window (hr : st.Reachable acp₀) {A B₃ : NodeBlock P ACP}
    (hB₃ : B₃ ∈ st.tree) (hAB : st.Anc A B₃) (hadv : (st.σ A.root).h + 3 ≤ (st.σ B₃.root).h)
    (hsl : B₃.slot ≤ A.slot + P.fg.δt) :
    ∃ F, st.blocks (st.σ B₃.root).F = some F ∧ st.Anc A F := by
  obtain ⟨X, hX, hAX, hXB, hXh, hXT⟩ := first_crossing_of_anc hr hAB (by omega)
  exact finalized_covers_of_window'' hr hX hB₃ hXB Relation.ReflTransGen.refl (by omega)
    (anchor_window_hs hr hAX hXh hsl) (entry_anc_of_self hr hX hXT hAX)

private theorem coherent_slot_le (hc : Coherent st.tree) {A B : NodeBlock P ACP}
    (hAB : st.Anc A B) : A.slot ≤ B.slot := by
  induction hAB with
  | refl => exact le_rfl
  | tail _ hp ih => exact ih.trans (hc.2 _ hp.1 _ hp.2.1 hp.2.2).le

private theorem selected_slot_lt_ThSlot {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} (C : FGStoreExecution E acp₀ st)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    (hc : Coherent st.tree) {A Z : NodeBlock P ACP} (hAZ : st.Anc A Z)
    (hh : (st.σ A.root).h < (st.σ Z.root).h) : A.slot < (st.σ Z.root).ThSlot := by
  induction hAZ with
  | refl => omega
  | @tail Y Z hAY hp ih =>
    have ht := E.step_ThSlot (hstep _ _ hp.1 hp.2.1 hp.2.2)
    rw [C.view_stateAt, C.view_stateAt, C.block_view] at ht
    rcases ht with ⟨he, hslot, _⟩ | ⟨_, hslot, _⟩
    · rw [hslot]
      exact ih (by omega)
    · rw [hslot]
      have hAs := coherent_slot_le hc hAY
      have hYs := hc.2 _ hp.1 _ hp.2.1 hp.2.2
      change A.slot < Z.slot
      omega

/-- Three selected height steps within the timeout window cover the first anchor.
Only concrete parent-step agreement, coherent held blocks and held genesis are used. -/
theorem FGStoreExecution.coverage_of_anchor_window {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} (C : FGStoreExecution E acp₀ st)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    (hc : Coherent st.tree) (hg : P.genesisBlock acp₀ ∈ st.tree)
    {A B₃ : NodeBlock P ACP} (hB₃ : B₃ ∈ st.tree) (hAB : st.Anc A B₃)
    (hadv : (st.σ A.root).h + 3 ≤ (st.σ B₃.root).h)
    (hsl : B₃.slot ≤ A.slot + P.fg.δt) :
    ∃ F, st.blocks (st.σ B₃.root).F = some F ∧ st.Anc A F := by
  obtain ⟨X, hX, hAX, hXB, hXh, hXT⟩ := C.first_crossing_of_anc hstep hAB (by omega)
  apply C.finalized_covers_of_window'' hstep hc hg hX hB₃ hXB .refl (by omega) ?_
    (C.entry_anc_of_self hc hX hXT hAX)
  intro D _ Z _ _ hXZ hDB _ _
  have hle := (C.entry_eq_of_anc hstep hXZ).1
  have hlt := selected_slot_lt_ThSlot C hstep hc (hAX.trans hXZ) (by omega)
  have hD := coherent_slot_le hc hDB
  exact Or.inl (by omega)

end


end Consensus.ProtocolBlocks

end
