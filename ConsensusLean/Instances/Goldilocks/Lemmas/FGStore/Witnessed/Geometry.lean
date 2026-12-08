module
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Tree
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Normal
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Entry
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.HeldChains

public section

/-! # Witnessed timeout: chain geometry of a reachable store

The chain facts that the frame argument reads, for a store reachable under the witnessed rules
(`WReachable`: `stateTransitionW` and the gate `gated`), along ancestry inside `K`:

* the states of `K` are chain states of today's rules (`kept_chain_invariants`); along a parent
  edge the height grows by at most one, a new height is entered by the block itself, and the
  justification stays or becomes the parent's entry (`kept_step_fields`); heights grow and entries
  stay on a height plateau along ancestry (`kept_anc_height`); every state's entry and
  justification name blocks of `K` below it at the right heights (`kept_entry`, `kept_J_entry`);
* **crossing quorum** (`kept_crossing_quorum`): a block of `K` above height `j ≥ 1` has an entry
  `E` at `j` below it and a quorum of rows at height `j` on blocks below it, each naming `E` or a
  timeout whose witness is a block of `K` (the gate);
* **justification quorum** (`kept_justification_quorum`, from `Store.justification_quorum` on the
  normalized chain): a quorum of target votes `(h_j, J)` on blocks below. -/

namespace Consensus.Goldilocks.KStore

variable {P : Params} {ACP : Type} {acp₀ : ACP}

/-- The stores reachable under the witnessed rules. -/
abbrev WReachable (acp₀ : ACP) (st : KStore P ACP) : Prop :=
  Reachable (P.fg.stateTransitionW) FG.gated acp₀ st

variable {st : KStore P ACP} (h : WReachable acp₀ st)
include h

/-- A kept block's state is today's step from its parent's state on the normalized block. -/
theorem kept_step {A B : NodeBlock P ACP} (hA : A ∈ st.keptSet) (hB : B ∈ st.keptSet)
    (hp : B.parent = some A.root) :
    P.fg.stateTransition (st.σ A.root) (B.fgView.norm (st.σ A.root)) = some (st.σ B.root) :=
  (P.fg.stateTransitionW_eq_norm _ _) ▸ kept_σ_step h hA hB hp

/-- A kept block's state is at its slot. -/
theorem kept_σ_slot {B : NodeBlock P ACP} (hB : B ∈ st.keptSet) : (st.σ B.root).s = B.slot := by
  rcases kept_parent_closed h hB with rfl | ⟨A, hA, hp⟩
  · change (st.σ P.genesisRoot).s = 0
    rw [kept_σ_genesis h]
    rfl
  · exact (P.fg.stateTransition_L_s (kept_step h hA hB hp)).2.1.trans (FG.FGBlock.norm_slot _ _)

/-- Slots increase along the parent edges of `K`. -/
theorem kept_slot_lt {A B : NodeBlock P ACP} (hA : A ∈ st.keptSet) (hB : B ∈ st.keptSet)
    (hp : B.parent = some A.root) : A.slot < B.slot := by
  rw [← kept_σ_slot h hA]
  exact lt_of_lt_of_eq (P.fg.stateTransition_L_s (kept_step h hA hB hp)).2.2
    (FG.FGBlock.norm_slot _ _)

/-- The states of `K` are chain states of today's rules: G0.2 (a), (d) and `Q_target ⊆ Q_prog`. -/
theorem kept_chain_invariants {B : NodeBlock P ACP} (hB : B ∈ st.keptSet) :
    1 ≤ (st.σ B.root).h ∧ (st.σ B.root).hj < (st.σ B.root).h ∧
      ((st.σ B.root).hj = 0 → (st.σ B.root).J = P.genesisRoot) ∧
      (st.σ B.root).target ⊆ (st.σ B.root).prog := by
  obtain ⟨c, -, -, -, hc⟩ := kept_σ_chain h hB
  obtain ⟨c', hc'⟩ := P.fg.chainState_of_chainStateByW hc
  obtain ⟨h1, -, h2, h3, -, -, -, -, -, h4⟩ := FG.chain_invariants P.fg _ _ hc'
  exact ⟨h1, h2, h3, h4⟩

/-- Along a parent edge of `K`: the height stays with its entry or grows by one, entered by the
block; the justification stays or becomes the parent's entry at the parent's height. -/
theorem kept_step_fields {A B : NodeBlock P ACP} (hA : A ∈ st.keptSet) (hB : B ∈ st.keptSet)
    (hp : B.parent = some A.root) :
    (((st.σ B.root).h = (st.σ A.root).h ∧ (st.σ B.root).Th = (st.σ A.root).Th) ∨
      ((st.σ B.root).h = (st.σ A.root).h + 1 ∧ (st.σ B.root).Th = B.root)) ∧
    (((st.σ B.root).J = (st.σ A.root).J ∧ (st.σ B.root).hj = (st.σ A.root).hj) ∨
      ((st.σ B.root).J = (st.σ A.root).Th ∧ (st.σ B.root).hj = (st.σ A.root).h)) := by
  have := Store.step_fields (kept_step h hA hB hp)
  exact this.imp_left (Or.imp_right (And.imp_right fun e => e.trans (FG.FGBlock.norm_root _ _)))

/-- Heights grow along ancestry inside `K`, and the entry stays while the height does. -/
theorem kept_anc_height {A B : NodeBlock P ACP} (hAB : Goldilocks.Anc st.keptSet A B) :
    (st.σ A.root).h ≤ (st.σ B.root).h ∧
      ((st.σ B.root).h = (st.σ A.root).h → (st.σ B.root).Th = (st.σ A.root).Th) := by
  induction hAB with
  | refl => exact ⟨le_rfl, fun _ => rfl⟩
  | @tail Y Z _ e ih =>
    rcases (kept_step_fields h e.1 e.2.1 e.2.2).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ ih.1, fun he => h2.trans (ih.2 (h1.symm.trans he))⟩
    · have := ih.1
      exact ⟨by omega, fun he => absurd he (by omega)⟩

/-- **The entry of a kept state** is a block of `K` below it at its height, entering it. -/
theorem kept_entry {B : NodeBlock P ACP} (hB : B ∈ st.keptSet) :
    ∃ E ∈ st.keptSet, E.root = (st.σ B.root).Th ∧ Goldilocks.Anc st.keptSet E B ∧
      (st.σ E.root).h = (st.σ B.root).h ∧ (st.σ E.root).Th = E.root := by
  have hg := genesis_anc_kept h hB
  clear hB
  induction hg with
  | refl =>
    refine ⟨_, genesis_mem_keptSet h, ?_, .refl, rfl, ?_⟩
    · change P.genesisRoot = (st.σ P.genesisRoot).Th
      rw [kept_σ_genesis h]
      rfl
    · change (st.σ P.genesisRoot).Th = P.genesisRoot
      rw [kept_σ_genesis h]
      rfl
  | @tail Y Z _ e ih =>
    rcases (kept_step_fields h e.1 e.2.1 e.2.2).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨E, hE, hEr, hEY, hEh, hET⟩ := ih
      exact ⟨E, hE, hEr.trans h2.symm, hEY.tail e, hEh.trans h1.symm, hET⟩
    · exact ⟨Z, e.2.1, h2.symm, .refl, rfl, h2⟩

/-- **The justification of a kept state** with `h_j ≥ 1` is a block of `K` below it, the entry of
height `h_j`. -/
theorem kept_J_entry {B : NodeBlock P ACP} (hB : B ∈ st.keptSet) (hj : 1 ≤ (st.σ B.root).hj) :
    ∃ E ∈ st.keptSet, E.root = (st.σ B.root).J ∧ Goldilocks.Anc st.keptSet E B ∧
      (st.σ E.root).h = (st.σ B.root).hj ∧ (st.σ E.root).Th = E.root := by
  have hg := genesis_anc_kept h hB
  clear hB
  induction hg with
  | refl =>
    exfalso
    change 1 ≤ (st.σ P.genesisRoot).hj at hj
    rw [kept_σ_genesis h] at hj
    exact absurd hj (by simp [FG.ChainState.init])
  | @tail Y Z _ e ih =>
    rcases (kept_step_fields h e.1 e.2.1 e.2.2).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨E, hE, hEr, hEY, hEh, hET⟩ := ih (h2 ▸ hj)
      exact ⟨E, hE, hEr.trans h1.symm, hEY.tail e, hEh.trans h2.symm, hET⟩
    · obtain ⟨E, hE, hEr, hEY, hEh, hET⟩ := kept_entry h e.1
      exact ⟨E, hE, hEr.trans h1.symm, hEY.tail e, hEh.trans h2.symm, hET⟩

/-- The progress bits of a kept state: rows at its height on blocks below it, each naming its
entry or a timeout whose witness is kept. -/
private theorem kept_prog_rows {W : NodeBlock P ACP} (hW : W ∈ st.keptSet) :
    ∀ v ∈ (st.σ W.root).prog, ∃ Y ∈ st.keptSet, Goldilocks.Anc st.keptSet Y W ∧
      ∃ a ∈ Y.fgPayload, a.val = v ∧ a.h = (st.σ W.root).h ∧
        (a.T = (st.σ W.root).Th ∨ (a.timeout = true ∧ ∃ N ∈ st.keptSet, N.root = a.T)) := by
  have hg := genesis_anc_kept h hW
  clear hW
  induction hg with
  | refl =>
    change ∀ v ∈ (st.σ P.genesisRoot).prog, _
    rw [kept_σ_genesis h]
    intro v hv
    exact absurd hv (Finset.notMem_empty v)
  | @tail Y Z _ e ih =>
    obtain ⟨p, hpv, hcase⟩ := P.fg.step_progW (kept_σ_step h e.1 e.2.1 e.2.2)
      (kept_chain_invariants h e.1).2.2.2
    rcases hcase with ⟨hh, hT, hpe⟩ | ⟨-, he⟩
    · intro v hv
      rw [hpe] at hv
      rcases hpv v hv with hv | ⟨a, ha, hav, hah, hat⟩
      · obtain ⟨X, hX, hXY, a, ha, hav, hah, haT⟩ := ih v hv
        exact ⟨X, hX, hXY.tail e, a, ha, hav, hah.trans hh.symm, by rwa [hT]⟩
      · refine ⟨Z, e.2.1, .refl, a, ha, hav, hah.trans hh.symm, ?_⟩
        rcases hat with ht | hT'
        · exact Or.inr ⟨ht, kept_gate_closed h e.1 e.2.1 e.2.2 a.T
            (FG.mem_gated.2 ⟨a, ha, ht, hah, rfl⟩)⟩
        · exact Or.inl (hT'.trans hT.symm)
    · intro v hv
      rw [he] at hv
      exact absurd hv (Finset.notMem_empty v)

/-- **Crossing quorum under the witnessed rules.** A block of `K` whose state is above height
`j ≥ 1` has below it the entry `E` of height `j`, and a quorum of rows at height `j` on blocks
below it, each naming `E` or a timeout whose witness is a block of `K`. -/
theorem kept_crossing_quorum {W : NodeBlock P ACP} (hW : W ∈ st.keptSet) {j : Nat}
    (hj1 : 1 ≤ j) (hj2 : j < (st.σ W.root).h) :
    ∃ E ∈ st.keptSet, Goldilocks.Anc st.keptSet E W ∧ (st.σ E.root).h = j ∧
      (st.σ E.root).Th = E.root ∧
      ∃ Q : Finset (Fin P.n), P.fg.q ≤ Q.card ∧ ∀ v ∈ Q, ∃ Y ∈ st.keptSet,
        Goldilocks.Anc st.keptSet Y W ∧ ∃ a ∈ Y.fgPayload, a.val = v ∧ a.h = j ∧
          (a.T = E.root ∨ (a.timeout = true ∧ ∃ N ∈ st.keptSet, N.root = a.T)) := by
  have hg := genesis_anc_kept h hW
  clear hW
  induction hg generalizing j with
  | refl =>
    exfalso
    change j < (st.σ P.genesisRoot).h at hj2
    rw [kept_σ_genesis h] at hj2
    change j < 1 at hj2
    omega
  | @tail Y Z _ e ih =>
    by_cases hlt : j < (st.σ Y.root).h
    · obtain ⟨E, hE, hEY, hEh, hET, Q, hQ, hv⟩ := ih hj1 hlt
      exact ⟨E, hE, hEY.tail e, hEh, hET, Q, hQ, fun v hv' =>
        let ⟨X, hX, hXY, a, ha, h'⟩ := hv v hv'; ⟨X, hX, hXY.tail e, a, ha, h'⟩⟩
    have hs := (kept_step_fields h e.1 e.2.1 e.2.2).1
    have hjeq : j = (st.σ Y.root).h := by rcases hs with hs | hs <;> omega
    subst hjeq
    obtain ⟨p, hpv, hcase⟩ := P.fg.step_progW (kept_σ_step h e.1 e.2.1 e.2.2)
      (kept_chain_invariants h e.1).2.2.2
    have hq : P.fg.q ≤ p.card := by
      rcases hcase with ⟨he, -⟩ | ⟨hq, -⟩
      · omega
      · exact hq
    obtain ⟨E, hE, hEr, hEY, hEh, hET⟩ := kept_entry h e.1
    refine ⟨E, hE, hEY.tail e, hEh, hET, p, hq, fun v hv => ?_⟩
    rcases hpv v hv with hv | ⟨a, ha, hav, hah, hat⟩
    · obtain ⟨X, hX, hXY, a, ha, hav, hah, haT⟩ := kept_prog_rows h e.1 v hv
      exact ⟨X, hX, hXY.tail e, a, ha, hav, hah, haT.imp_left fun h' => h'.trans hEr.symm⟩
    · refine ⟨Z, e.2.1, .refl, a, ha, hav, hah, ?_⟩
      rcases hat with ht | hT'
      · exact Or.inr ⟨ht, kept_gate_closed h e.1 e.2.1 e.2.2 a.T
          (FG.mem_gated.2 ⟨a, ha, ht, hah, rfl⟩)⟩
      · exact Or.inl (hT'.trans hEr.symm)

/-- **Justification quorum under the witnessed rules** (`Store.justification_quorum` on the
normalized chain). A kept state with `h_j ≥ 1` has a quorum of target votes `(h_j, J)` on blocks
of `K` below it. -/
theorem kept_justification_quorum {Z : NodeBlock P ACP} (hZ : Z ∈ st.keptSet)
    (hj : 1 ≤ (st.σ Z.root).hj) :
    ∃ Q : Finset (Fin P.n), P.fg.q ≤ Q.card ∧ ∀ v ∈ Q, ∃ Y ∈ st.keptSet,
      Goldilocks.Anc st.keptSet Y Z ∧ ∃ a ∈ Y.fgPayload, a.val = v ∧
        a.h = (st.σ Z.root).hj ∧ a.T = (st.σ Z.root).J ∧ a.timeout = false := by
  obtain ⟨c, hc, hl, hend, hcs⟩ := kept_σ_chain h hZ
  obtain ⟨Q, hQ, hv⟩ := (Store.justification_quorum P.fg (P.fg.chainState_normChain hcs)).2 hj
  refine ⟨Q, hQ, fun v hvQ => ?_⟩
  obtain ⟨a, ha, hav, hah, haT, hat⟩ := hv v hvQ
  obtain ⟨a₀, ha₀, σ, rfl⟩ := P.fg.mem_chainAtts_of_normChain _ ha
  obtain ⟨-, -, ht, -⟩ := σ.normAtt_fields a₀
  have ht₀ : a₀.timeout = false := ht ▸ hat
  rw [FG.ChainState.normAtt_of_timeout_false ht₀] at hav hah haT
  obtain ⟨_, hY, haY⟩ := List.mem_flatMap.1
    (show a₀ ∈ (c.map Block.fgView).flatMap FG.FGBlock.atts from ha₀)
  obtain ⟨Y, hYc, rfl⟩ := List.mem_map.1 hY
  exact ⟨Y, hc Y hYc, anc_of_kept_chain h hc hl hend Y (Or.inr hYc), a₀, haY, hav, hah, haT, ht₀⟩

end Consensus.Goldilocks.KStore

end
