module
public import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.State
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree

public section

/-! # FG acceptance of a delivered honest block

A block held by an honest node is accepted by `fg_on_block` at another honest node that holds
its parent below its own finalized tip: the parent's chain state is the same at both nodes, so
the state transition that succeeded at the first succeeds at the second. Accepting a block keeps
the finalized tip below it, so a chain of carried ancestors, oldest first, is accepted one block
at a time. -/

namespace Consensus.Goldilocks

namespace Store

variable {P : Params} {ACP : Type}

/-- `fg_on_block` accepts a new block whose parent is held, whose transition from the parent's
state succeeds, and that extends the finalized tip. -/
theorem onBlock_of_transition {dst : Store P ACP} {B : NodeBlock P ACP} {pr : Nat}
    {σ' : FG.ChainState P.n} (hparent : B.parent = some pr) (hnew : dst.blocks B.root = none)
    (hheld : (dst.blocks pr).isSome)
    (htransition : P.fg.stateTransition (dst.σ pr) B.fgView = some σ')
    (hanc : Goldilocks.Anc (insert B dst.tree) dst.F B) :
    ∃ dst', dst.onBlock B = some dst' := by
  obtain ⟨parent, hparentHeld⟩ := Option.isSome_iff_exists.mp hheld
  unfold onBlock
  simp only [hparent, hnew, hparentHeld, Option.isSome_none, Option.isNone_some,
    Bool.false_eq_true, hanc, not_true_eq_false, or_self, ↓reduceIte, htransition]
  exact ⟨_, rfl⟩

/-- **The finalized tip stays below an accepted block.** -/
theorem F_anc_of_onBlock {acp₀ : ACP} {st st' : Store P ACP} (hr : st.Reachable acp₀)
    {B : NodeBlock P ACP} (h : st.onBlock B = some st') : st'.Anc st'.F B := by
  have hs := (accept_is_frame_step P ACP acp₀ st hr).1 B st' h
  have hT' : st'.tree = insert B st.tree := (tree_grows P ACP acp₀ st hr).1 B st' h
  have hsub : insert B st.toFrame.tree ⊆ st'.tree := by
    rw [hT']; exact Set.insert_subset_insert (fun _ hx => hx.1)
  exact Goldilocks.Anc.mono hsub hs.F'_anc_B

/-- **The chain state of a shared block is the same in two reachable stores** whose blocks
agree on shared roots. -/
theorem σ_eq_of_shared {acp₀ : ACP} {st st' : Store P ACP} (hr : st.Reachable acp₀)
    (hr' : st'.Reachable acp₀) (hSame : ∀ X ∈ st.tree, ∀ Y ∈ st'.tree, X.root = Y.root → X = Y)
    {B : NodeBlock P ACP} (hB : B ∈ st.tree) (hB' : B ∈ st'.tree) :
    st.σ B.root = st'.σ B.root := by
  have hg := (accepted_tree P ACP acp₀ _ hr).2.2.2
  have hg' := (accepted_tree P ACP acp₀ _ hr').2.2.2
  have hchain := hg B hB
  clear hB
  induction hchain with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, hr.σ_genesis, hr'.σ_genesis]
  | @tail W' W _ hpar ih =>
    obtain ⟨h1, h2, hp⟩ := hpar
    have hW' : W' ∈ st'.tree := by
      rcases Relation.ReflTransGen.cases_tail (hg' W hB') with heq | ⟨Z, -, hZ, -, hZp⟩
      · rw [heq] at hp
        cases hp
      · obtain rfl : W' = Z := hSame W' h1 Z hZ (Option.some.inj (hp.symm.trans hZp))
        exact hZ
    obtain ⟨X, hX, hXr, hs⟩ := hr.step_σ h2 hp
    obtain ⟨X', hX', hX'r, hs'⟩ := hr'.step_σ hB' hp
    rw [← (show W'.root = _ from rfl), ← ih hW'] at hs'
    rw [hs] at hs'
    exact Option.some.inj hs'

/-- The parent edge extends the finalized ancestry to the new block. -/
theorem anc_insert_of_parent {st : Store P ACP} {B D : NodeBlock P ACP}
    (hD : D ∈ st.tree) (hFD : st.Anc st.F D) (hpar : B.parent = some D.root) :
    Goldilocks.Anc (insert B st.tree) st.F B :=
  (Goldilocks.Anc.mono (Set.subset_insert _ _) hFD).tail
    ⟨Set.mem_insert_of_mem _ hD, Set.mem_insert _ _, hpar⟩

/-- **A block accepted by one reachable store is accepted by another** that holds its parent,
does not hold it yet, has it above its finalized tip, and agrees with the first on shared
roots: the parent's chain state is the same in both, so the transition succeeds. -/
theorem onBlock_accepts_of_accepted {acp₀ : ACP} {st st' : Store P ACP}
    (hr : st.Reachable acp₀) (hr' : st'.Reachable acp₀)
    (hSame : ∀ X ∈ st.tree, ∀ Y ∈ st'.tree, X.root = Y.root → X = Y)
    {B : NodeBlock P ACP} {pr : Nat} (hp : B.parent = some pr) (hP : (st.blocks pr).isSome)
    (hnew : st.blocks B.root = none) (hF : Goldilocks.Anc (insert B st.tree) st.F B)
    (hacc : (st'.onBlock B).isSome) : (st.onBlock B).isSome := by
  obtain ⟨st'', h''⟩ := Option.isSome_iff_exists.mp hacc
  obtain ⟨pr', σ', hp', -, hP', -, hσ', -⟩ := onBlock_eq_some h''
  obtain rfl : pr' = pr := Option.some.inj (hp'.symm.trans hp)
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hP
  obtain ⟨X', hX'⟩ := Option.isSome_iff_exists.mp hP'
  have hXr : X.root = pr' := hr.blocks_root hX
  have hX'r : X'.root = pr' := hr'.blocks_root hX'
  have hXt : X ∈ st.tree := by
    change st.blocks X.root = some X
    rw [hXr]; exact hX
  have hX't : X' ∈ st'.tree := by
    change st'.blocks X'.root = some X'
    rw [hX'r]; exact hX'
  obtain rfl : X = X' := hSame X hXt X' hX't (hXr.trans hX'r.symm)
  have hσ := σ_eq_of_shared hr hr' hSame hXt hX't
  rw [hXr] at hσ
  obtain ⟨dst', h⟩ := onBlock_of_transition hp hnew hP (hσ ▸ hσ') hF
  rw [h]; rfl

end Store

namespace Store.Growing

variable {P : Params} {ACP : Type} {acp₀ : ACP}
  {H : Time → Set (Fin P.n)} {U : Set (NodeBlock P ACP)} {tr : FGTrace P ACP}

/-- **An honest block is accepted where its parent is held below the finalized tip.** A block
held by honest `p` at cut `i` is, at honest `y`'s cut `j` whose store holds its parent below the
finalized tip, already held or accepted by `fg_on_block`. -/
theorem onBlock_of_held (hr : Goldilocks.Growing.FGLocalRun acp₀ H U tr)
    {p y : Fin P.n} {i j : Nat} (hp : p ∈ H (tr.time i)) (hy : y ∈ H (tr.time j))
    {b D : NodeBlock P ACP} (hb : b ∈ (tr.store p i).tree) (hpar : b.parent = some D.root)
    (hD : D ∈ (tr.store y j).tree) (hFD : (tr.store y j).Anc (tr.store y j).F D) :
    b ∈ (tr.store y j).tree ∨ ∃ st', (tr.store y j).onBlock b = some st' := by
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => hr.time_mono hk.le
  have hj : ∀ k < j, tr.time k ≤ tr.time j := fun _ hk => hr.time_mono hk.le
  have hrp := hr.store_reachable hp
  cases hX : (tr.store y j).blocks b.root with
  | some X =>
    left
    have hXr := Reachable.blocks_root (hr.store_reachable hy) hX
    have hXt : X ∈ (tr.store y j).tree := by
      change (tr.store y j).blocks X.root = some X
      rw [hXr]; exact hX
    have hUX := hr.tree_subset y j _ (hr.time_nonneg j) hj hy hXt
    have hUb := hr.tree_subset p i _ (hr.time_nonneg i) hi hp hb
    have hXb : X = b := hr.coherent.1 hUX hUb hXr
    exact hXb ▸ hXt
  | none =>
    right
    obtain ⟨D', hD', hD'r, htr⟩ := hrp.step_σ hb hpar
    have hD'D : D' = D := hr.coherent.1
      (hr.tree_subset p i _ (hr.time_nonneg i) hi hp hD')
      (hr.tree_subset y j _ (hr.time_nonneg j) hj hy hD) hD'r
    subst D'
    have hσ := σ_eq_of_held hr (hr.time_nonneg j) (hr.time_nonneg i) hy hp hj hi hD hD'
    refine Store.onBlock_of_transition hpar hX ?_ (hσ ▸ htr) ?_
    · exact Option.isSome_iff_exists.mpr ⟨D, hD⟩
    · exact (Goldilocks.Anc.mono (Set.subset_insert _ _) hFD).tail
        ⟨Set.mem_insert_of_mem _ hD, Set.mem_insert _ _, hpar⟩

end Store.Growing

end Consensus.Goldilocks

end
