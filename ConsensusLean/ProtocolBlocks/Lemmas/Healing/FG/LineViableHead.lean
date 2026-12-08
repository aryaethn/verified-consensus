module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Live
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable

public section

/-! # A line's top block is itself viable when no block is two slots above it

`mem_viableTree_of_line` gives a block `P` of an honestly targeted line a viable descendant. When
the store holds no block more than one slot above `P`, `P` itself is a viable head: a block
raises the state height by at most one and has a later slot than its parent, so `P`'s line
reaches at most `h(P) + 1`; the top height's entry is honestly targeted, hence on `P`'s line, so
`h_max ≤ h(P) + 1`; and a justification at `h(P)` is honestly targeted, so it is `P`'s own entry
of that height, an ancestor of `P`. Stock Goldilocks needs no status-level viability; ePBS reads a
payload status `⟨P, FULL⟩` only at a viable head `P` without a binding child. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- **A line's top block is a viable head.** With fewer than `q` faulty validators, if every
honest attestation of a held block above height `H` names a block compatible with `B`, `B` is
held above the finalized tip at state height at least `H + 1`, and no held block is more than one
slot above `B`, then `B` is a viable head of the store's frame. -/
theorem mem_viableHeads_of_line_top (hr : st.Reachable acp₀) {Hs : Set (Fin P.n)}
    (hq : Hsᶜ.ncard < P.fg.q) (H : Nat) {B : NodeBlock P ACP}
    (hT : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, a.val ∈ Hs → H < a.h →
      ∀ E ∈ st.tree, E.root = a.T → st.Anc E B ∨ st.Anc B E)
    (hB : B ∈ st.tree) (hF : st.Anc st.F B) (hh : H + 1 ≤ (st.σ B.root).h)
    (hslot : ∀ Y ∈ st.tree, Y.slot ≤ B.slot + 1) : B ∈ st.toFrame.viableHeads := by
  have hcoh := (Goldilocks.Store.accepted_tree P ACP acp₀ _ hr).2.1
  obtain ⟨-, hJt, -, -, -, ⟨X, hX, hXh⟩, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hr
  -- slots increase strictly along strict ancestry
  have slot_lt : ∀ {A W : NodeBlock P ACP}, st.Anc A W → A ≠ W → A.slot < W.slot := by
    intro A W h hne
    induction h with
    | refl => exact absurd rfl hne
    | @tail Y W' hAY hYW ih =>
      obtain ⟨hY, hW', hp⟩ := hYW
      have hs := hcoh.2 Y hY W' hW' hp
      by_cases hA : A = Y
      · rw [hA]; exact hs
      · exact (ih hA).trans hs
  -- a block raises the state height by at most one
  have h_step : ∀ {Y W : NodeBlock P ACP}, ParentIn st.tree Y W →
      (st.σ W.root).h ≤ (st.σ Y.root).h + 1 := by
    intro Y W hYW
    obtain ⟨-, -, -, ht⟩ := hr.step_σ hYW.2.1 hYW.2.2
    rcases P.fg.stateTransition_ThSlot ht with ⟨e, -, -⟩ | ⟨e, -, -⟩ <;> omega
  -- the top height is at most one above `B`'s
  have hmax : st.hmax ≤ (st.σ B.root).h + 1 := by
    by_contra hn
    push Not at hn
    obtain ⟨Z, -, hZX, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
      entry_att_of_lt hr hq hX (st.hmax - 1) (by omega) (by omega)
    obtain ⟨E, hE, hEX, hEh, hET⟩ :=
      Goldilocks.Store.entry_at_height P ACP hr hX (h := st.hmax - 1) (by omega) (by omega)
    have hZT : (st.σ Z.root).Th = E.root := by
      rcases Anc.total hcoh hZX hEX with h | h
      · exact (Healing.Th_eq_of_anc hr h (hZh.trans hEh.symm).symm).symm.trans hET
      · exact (Healing.Th_eq_of_anc hr h (hZh.trans hEh.symm)).trans hET
    rcases hT Y hY a ha haH (by omega) E hE (hZT ▸ haT).symm with hEB | hBE
    · have := Healing.h_le_of_store_anc hr hEB
      omega
    · rcases hBE.cases_tail with hEB | ⟨Q, hBQ, hQE⟩
      · rw [hEB] at hEh
        omega
      have hQB : Q = B := by
        by_contra hne
        have h1 := slot_lt hBQ (Ne.symm hne)
        have h2 := hcoh.2 Q hQE.1 E hQE.2.1 hQE.2.2
        have h3 := hslot E hE
        omega
      subst hQB
      have hEs := h_step hQE
      have hXE : E ≠ X := by
        rintro rfl
        omega
      have h1 := slot_lt hEX hXE
      have h2 := hcoh.2 Q hQE.1 E hQE.2.1 hQE.2.2
      have h3 := hslot X hX
      omega
  refine ⟨hB, hF, ?_⟩
  by_cases hm : st.hmax ≤ (st.σ B.root).h
  · exact Or.inl hm
  have hjm := hj_lt_hmax_of_reachable hr
  by_cases hj : st.hj + 1 < st.hmax
  · exact Or.inr ⟨by omega, Or.inl hj⟩
  refine Or.inr ⟨by omega, Or.inr ?_⟩
  -- the justification is at `B`'s height, honestly targeted, so `B`'s own entry
  obtain ⟨Y, hY, a, ha, haH, haHa, haT⟩ := J_honest_att hr hq (H := H) (by omega)
  rcases hT Y hY a ha haH haHa st.J hJt haT.symm with hJB | hBJ
  · exact hJB
  obtain ⟨E, hE, hEB, hEh, hET⟩ :=
    Goldilocks.Store.entry_at_height P ACP hr hB (h := (st.σ B.root).h) (by omega) le_rfl
  rcases J_self_entry hr with ⟨-, h0⟩ | ⟨hJh, hJT⟩
  · omega
  have h1 := Healing.Th_eq_of_anc hr hBJ (by omega)
  have h2 := Healing.Th_eq_of_anc hr hEB hEh.symm
  obtain rfl : st.J = E := hcoh.1 hJt hE (by rw [← hJT, h1, h2, hET])
  exact hEB

end Consensus.ProtocolBlocks

end
