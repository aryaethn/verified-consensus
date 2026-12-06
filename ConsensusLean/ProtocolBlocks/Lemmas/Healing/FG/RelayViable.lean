module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Finality
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Geo
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

/-! # Viability passes back along a relay when honest targets agree

Two FG stores `st₁` (earlier) and `st₂` (later) over one coherent universe, fewer than `q` faulty
validators, every block of `st₁` above `st₂`'s finalized tip relayed into `st₂`, and the blocks
named by honest attestations of either store pairwise compatible. Then a block of `st₁`'s frame
that is a viable head of `st₂` is a viable head of `st₁` (`isViable_of_relay_targets`). This
replaces FG safety (quorum intersection) by agreement of honest targets:

* `st₂`'s top height is at least `st₁`'s: the entry of the height below `st₁`'s top is honestly
  targeted, so compatible with `st₂`'s finalized tip (which is below `st₂`'s honestly targeted
  justification); above it, the top block is relayed; below it, the finalized tip is a self entry
  of a higher height.
* At equal top heights `h + 1` with `st₁`'s justified height `h`, `st₁`'s justification is
  honestly targeted; it is relayed (with the block justifying it) or below `st₂`'s finalized tip,
  so `st₂`'s justified height is `h` too, and two compatible self entries of one height coincide. -/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

variable {P : Params} {ACP : Type} {acp₀ : ACP}

/-- A held block below the genesis block is the genesis block. -/
private theorem eq_genesis_of_anc {U : Set (NodeBlock P ACP)} {E : NodeBlock P ACP}
    (h : Goldilocks.Anc U E (P.genesisBlock acp₀)) : E = P.genesisBlock acp₀ := by
  rcases h.cases_tail with he | ⟨Z, -, hZ⟩
  · exact he.symm
  · exact absurd hZ.2.2 (by simp [Params.genesisBlock])

/-- A block below a held block is held, with store ancestry. -/
private theorem mem_of_anc_universe {st : Store P ACP} (hr : st.Reachable acp₀)
    {U : Set (NodeBlock P ACP)} (hU : Coherent U) (hsub : st.tree ⊆ U) {Z W : NodeBlock P ACP}
    (h : Goldilocks.Anc U Z W) (hW : W ∈ st.tree) : Z ∈ st.tree ∧ st.Anc Z W := by
  have h' := anc_of_anc_universe hr hU hsub h hW
  by_cases hZW : Z = W
  · exact ⟨hZW ▸ hW, h'⟩
  · exact ⟨(h'.mem hZW).1, h'⟩

/-- The justification is the genesis block, or a self entry of the justified height at least one
named by an honest attestation of the store. -/
private theorem J_cases {st : Store P ACP} (hr : st.Reachable acp₀) {Hs : Set (Fin P.n)}
    (hq : Hsᶜ.ncard < P.fg.q) :
    st.J = P.genesisBlock acp₀ ∨ (1 ≤ st.hj ∧ (st.σ st.J.root).h = st.hj ∧
      (st.σ st.J.root).Th = st.J.root ∧
      ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, a.val ∈ Hs ∧ a.T = st.J.root) := by
  obtain ⟨-, hJ, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hr
  rcases J_self_entry hr with ⟨hg, -⟩ | ⟨hh, hT⟩
  · exact Or.inl hg
  · have h1 := hj_lt_h hr hJ
    have hj1 : 1 ≤ st.hj := by
      by_contra h0
      have hJh : (st.σ st.J.root).h = 0 := by omega
      have := hj_lt_h hr hJ
      omega
    · obtain ⟨Y, hY, a, ha, haH, -, haT⟩ := J_honest_att hr hq (H := st.hj - 1) (by omega)
      exact Or.inr ⟨hj1, hh, hT, Y, hY, a, ha, haH, haT⟩

/-- **Viability of a shared block passes from a later store to an earlier one** when the earlier
store's blocks above the later finalized tip are relayed and honest targets agree. -/
theorem isViable_of_relay_targets {st₁ st₂ : Store P ACP} (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {U : Set (NodeBlock P ACP)} (hU : Coherent U)
    (hsub₁ : st₁.tree ⊆ U) (hsub₂ : st₂.tree ⊆ U) {Hs : Set (Fin P.n)}
    (hq : Hsᶜ.ncard < P.fg.q)
    (hpair : ∀ E₁ E₂ : NodeBlock P ACP, (E₁ ∈ st₁.tree ∨ E₁ ∈ st₂.tree) →
      (E₂ ∈ st₁.tree ∨ E₂ ∈ st₂.tree) →
      (∃ Y, (Y ∈ st₁.tree ∨ Y ∈ st₂.tree) ∧ ∃ a ∈ Y.fgPayload, a.val ∈ Hs ∧ a.T = E₁.root) →
      (∃ Y, (Y ∈ st₁.tree ∨ Y ∈ st₂.tree) ∧ ∃ a ∈ Y.fgPayload, a.val ∈ Hs ∧ a.T = E₂.root) →
      Goldilocks.Compatible U E₁ E₂)
    (hrelay : ∀ Z ∈ st₁.tree, Goldilocks.Anc U st₂.F Z → Z ∈ st₂.tree)
    {X : NodeBlock P ACP} (hX : X ∈ st₁.toFrame.tree) (hXv : X ∈ st₂.toFrame.viableHeads) :
    X ∈ st₁.toFrame.viableHeads := by
  rw [Store.toFrame_tree] at hX
  rw [Store.toFrame_viableHeads] at hXv ⊢
  obtain ⟨hX₁, hFX⟩ := hX
  obtain ⟨hX₂, -, hv⟩ := hXv
  let G := P.genesisBlock acp₀
  have hσ {Y : NodeBlock P ACP} (h₁ : Y ∈ st₁.tree) (h₂ : Y ∈ st₂.tree) :
      st₁.σ Y.root = st₂.σ Y.root := σ_eq_of_mem hR₁ hR₂ hU.1 hsub₁ hsub₂ h₁ h₂
  obtain ⟨hF₂, hJ₂, hFJ₂, -, hge₂, -, ⟨BF, hBF, hBFF⟩⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ _ hR₂
  obtain ⟨-, hJ₁, -, ⟨Bj, hBj, hBjJ, hBjhj⟩, -, ⟨Z, hZ, hZh⟩, -⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ _ hR₁
  have hjm₁ := hj_lt_hmax_of_reachable hR₁
  have hjm₂ := hj_lt_hmax_of_reachable hR₂
  have hG₂ : G ∈ st₂.tree := genesis_mem hR₂
  -- an honestly targeted block of either store is compatible with `st₂`'s finalized tip
  have hJ₂c : ∀ E, (E ∈ st₁.tree ∨ E ∈ st₂.tree) →
      (∃ Y, (Y ∈ st₁.tree ∨ Y ∈ st₂.tree) ∧ ∃ a ∈ Y.fgPayload, a.val ∈ Hs ∧ a.T = E.root) →
      Goldilocks.Compatible U E st₂.J := by
    intro E hE hT
    rcases J_cases hR₂ hq with hg | ⟨-, -, -, Y, hY, a, ha, haH, haT⟩
    · rw [hg]
      rcases hE with hE | hE
      · exact Or.inr (Goldilocks.Anc.mono hsub₁
          ((Goldilocks.Store.accepted_tree _ _ _ _ hR₁).2.2.2 E hE))
      · exact Or.inr (Goldilocks.Anc.mono hsub₂
          ((Goldilocks.Store.accepted_tree _ _ _ _ hR₂).2.2.2 E hE))
    · exact hpair E st₂.J hE (Or.inr hJ₂) hT ⟨Y, Or.inr hY, a, ha, haH, haT⟩
  have hFc : ∀ E, (E ∈ st₁.tree ∨ E ∈ st₂.tree) →
      (∃ Y, (Y ∈ st₁.tree ∨ Y ∈ st₂.tree) ∧ ∃ a ∈ Y.fgPayload, a.val ∈ Hs ∧ a.T = E.root) →
      Goldilocks.Compatible U E st₂.F := by
    intro E hE hT
    have hFJU := Goldilocks.Anc.mono hsub₂ hFJ₂
    rcases hJ₂c E hE hT with h | h
    · exact Anc.total hU h hFJU
    · exact Or.inr (hFJU.trans h)
  -- `st₂`'s finalized tip is genesis or a self entry
  have hFself : st₂.F = G ∨ (st₂.σ st₂.F.root).Th = st₂.F.root := by
    rcases fin_pair_self_entry hR₂ hBF with ⟨hg, -⟩ | ⟨W, hW, hWr, -, hWT⟩
    · left
      exact (Goldilocks.Store.accepted_tree _ _ _ _ hR₂).2.1.1 hF₂ hG₂ (hBFF.symm.trans hg)
    · obtain rfl : W = st₂.F := (Goldilocks.Store.accepted_tree _ _ _ _ hR₂).2.1.1 hW hF₂
        (hWr.trans hBFF)
      exact Or.inr hWT
  -- the top height of `st₂` is at least `st₁`'s
  have hM : st₁.hmax ≤ st₂.hmax := by
    by_contra hlt
    push Not at hlt
    rw [← hZh] at hlt
    have hZ2 : 2 ≤ (st₁.σ Z.root).h := by omega
    obtain ⟨Zb, hZb, hZbZ, hZbh, Y, hY, a, ha, haH, -, haT⟩ :=
      entry_att_of_lt hR₁ hq hZ ((st₁.σ Z.root).h - 1) (by omega) (by omega)
    obtain ⟨⟨E, hE, hEr, hEZb, hEh, hET⟩, -⟩ :=
      Goldilocks.Store.entry_state_of_source _ _ _ _ hR₁ Zb hZb
    have hETs : (st₁.σ E.root).Th = E.root := hET.trans hEr.symm
    by_cases hFE : Goldilocks.Anc U st₂.F E
    · have hZ₂ := hrelay Z hZ (hFE.trans (Goldilocks.Anc.mono hsub₁ (hEZb.trans hZbZ)))
      have := hge₂ Z hZ₂
      rw [← hσ hZ hZ₂] at this
      omega
    · rcases hFc E (Or.inl hE) ⟨Y, Or.inl hY, a, ha, haH, haT.trans hEr.symm⟩ with h | h
      swap
      · exact hFE h
      obtain ⟨hE₂, hEF⟩ := mem_of_anc_universe hR₂ hU hsub₂ h hF₂
      have hEh₂ : (st₂.σ E.root).h = (st₁.σ Z.root).h - 1 := by
        rw [← hσ hE hE₂, hEh, hZbh]
      have hle := Healing.h_le_of_store_anc hR₂ hEF
      have hFh := hge₂ _ hF₂
      have hTh := Healing.Th_eq_of_anc hR₂ hEF (by omega)
      rw [← hσ hE hE₂, hETs] at hTh
      rcases hFself with hg | hT
      · rw [hg] at hFE h
        have hEG := eq_genesis_of_anc h
        rw [hEG] at hFE
        exact hFE .refl
      · obtain rfl : E = st₂.F := hU.1 (hsub₂ hE₂) (hsub₂ hF₂) (hTh.symm.trans hT)
        exact hFE .refl
  -- viability at `st₁`
  refine ⟨hX₁, hFX, ?_⟩
  rw [Store.isViable_iff] at hv ⊢
  rw [← hσ hX₁ hX₂] at hv
  have hXh1 := hj_lt_h hR₁ hX₁
  by_cases hm : st₁.hmax ≤ (st₁.σ X.root).h
  · exact Or.inl hm
  have hmeq : st₁.hmax = st₂.hmax := by omega
  refine Or.inr ⟨by omega, ?_⟩
  by_cases hj : st₁.hj + 1 < st₁.hmax
  · exact Or.inl hj
  right
  set h := (st₁.σ X.root).h with hhdef
  have hj₁ : st₁.hj = h := by omega
  rcases J_cases hR₁ hq with hg₁ | ⟨-, hJ₁h, hJ₁T, Y, hY, a, ha, haH, haT⟩
  · rw [hg₁]
    exact (Goldilocks.Store.accepted_tree _ _ _ _ hR₁).2.2.2 X hX₁
  -- `st₁`'s justification is genesis, or in `st₂` with `st₂`'s justified height `h`
  have key : st₁.J = G ∨ (st₁.J ∈ st₂.tree ∧ st₂.hj = h) := by
    rcases hFc st₁.J (Or.inl hJ₁) ⟨Y, Or.inl hY, a, ha, haH, haT⟩ with h' | h'
    · obtain ⟨hJ₁₂, hJF⟩ := mem_of_anc_universe hR₂ hU hsub₂ h' hF₂
      rcases J_self_entry hR₂ with ⟨hg₂, -⟩ | ⟨hJ₂h, -⟩
      · rw [hg₂] at hFJ₂
        have hFG := eq_genesis_of_anc (Goldilocks.Anc.mono hsub₂ hFJ₂)
        rw [hFG] at h'
        exact Or.inl (eq_genesis_of_anc h')
      · have hle := Healing.h_le_of_store_anc hR₂ (hJF.trans hFJ₂)
        rw [← hσ hJ₁ hJ₁₂, hJ₁h] at hle
        exact Or.inr ⟨hJ₁₂, by omega⟩
    · obtain ⟨E', hE', hE'r, hE'B, -⟩ := J_entry_of_reachable hR₁ hBj
      obtain rfl : E' = st₁.J := (Goldilocks.Store.accepted_tree _ _ _ _ hR₁).2.1.1 hE' hJ₁
        (hE'r.trans hBjJ)
      have hBj₂ := hrelay Bj hBj (h'.trans (Goldilocks.Anc.mono hsub₁ hE'B))
      obtain ⟨hJ₁₂, -⟩ := mem_of_anc_universe hR₂ hU hsub₂ (Goldilocks.Anc.mono hsub₁ hE'B) hBj₂
      have hmx := (jMax_iff st₂).mp (jMax_of_reachable hR₂) Bj hBj₂ st₁.J hJ₁₂
        (by rw [← hσ hBj hBj₂, hBjJ]) (anc_of_anc_universe hR₂ hU hsub₂ h' hJ₁₂)
      rw [← hσ hBj hBj₂, hBjhj] at hmx
      exact Or.inr ⟨hJ₁₂, by omega⟩
  rcases key with hg₁ | ⟨hJ₁₂, hj₂⟩
  · rw [hg₁]
    exact (Goldilocks.Store.accepted_tree _ _ _ _ hR₁).2.2.2 X hX₁
  -- `st₂`'s justification is `st₁`'s: two compatible self entries of height `h`
  have hJeq : st₁.J = st₂.J := by
    obtain ⟨Y₂, hY₂, a₂, ha₂, haH₂, -, haT₂⟩ := J_honest_att hR₂ hq (H := h - 1) (by omega)
    have hJ₂T : (st₂.σ st₂.J.root).h = h ∧ (st₂.σ st₂.J.root).Th = st₂.J.root := by
      rcases J_self_entry hR₂ with ⟨-, h0⟩ | ⟨hh0, hT0⟩
      · omega
      · exact ⟨hh0.trans hj₂, hT0⟩
    have hJ₁₂h : (st₂.σ st₁.J.root).h = h := by rw [← hσ hJ₁ hJ₁₂, hJ₁h, hj₁]
    have hJ₁₂T : (st₂.σ st₁.J.root).Th = st₁.J.root := by rw [← hσ hJ₁ hJ₁₂, hJ₁T]
    rcases hpair st₁.J st₂.J (Or.inl hJ₁) (Or.inr hJ₂)
      ⟨Y, Or.inl hY, a, ha, haH, haT⟩ ⟨Y₂, Or.inr hY₂, a₂, ha₂, haH₂, haT₂⟩ with h' | h'
    · have hT := Healing.Th_eq_of_anc hR₂ (anc_of_anc_universe hR₂ hU hsub₂ h' hJ₂)
        (by rw [hJ₂T.1, hJ₁₂h])
      rw [hJ₂T.2, hJ₁₂T] at hT
      exact hU.1 (hsub₁ hJ₁) (hsub₂ hJ₂) hT.symm
    · have hT := Healing.Th_eq_of_anc hR₂ (anc_of_anc_universe hR₂ hU hsub₂ h' hJ₁₂)
        (by rw [hJ₂T.1, hJ₁₂h])
      rw [hJ₂T.2, hJ₁₂T] at hT
      exact hU.1 (hsub₁ hJ₁) (hsub₂ hJ₂) hT
  rcases hv with hv | ⟨-, hv | hv⟩
  · omega
  · omega
  · rw [hJeq]
    exact anc_of_anc_universe hR₁ hU hsub₁ (Goldilocks.Anc.mono hsub₂ hv) hX₁

end Consensus.ProtocolBlocks

end
