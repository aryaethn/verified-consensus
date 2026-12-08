module
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.KStore
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Local
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers

public section

/-! # Witnessed timeout: the reachable-state invariant of the dependency store

One invariant of the states that `KStore.onBlock` and `KStore.onAttestation` reach, by induction
over the steps, for any transition `δ` and gate:

* `K` is kept by root, holds genesis, and is closed under parents and under the roots that the
  gate names (`kept_parent_closed`, `kept_gate_closed`), each block's state being its transition
  from its parent's (`kept_σ_step`);
* the state of a block of `K` is the fold of `δ` over its chain in `K` (`kept_σ_chain`, the shape
  of G0.1);
* `Σ.T ⊆ K` (`tree_sub_kept`), and every block of `K` that extends `Σ.F` inside `K` is in `Σ.T`
  (`kept_ext_F_sub_tree`): a block kept off `Σ.F` never re-enters the frame, since `Σ.F` moves
  only to descendants inside `Σ.T`.

Two reachable stores that agree on the block at every root they share have the same state at
every shared root (`sameRootσ_of_coherent`). -/

namespace Consensus.Goldilocks.KStore

variable {P : Params} {ACP : Type}
  (δ : FG.ChainState P.n → FG.FGBlock P.n → Option (FG.ChainState P.n))
  (gate : FG.ChainState P.n → FG.FGBlock P.n → List Nat) (acp₀ : ACP)

/-- The states that the handlers reach from the initial state. -/
inductive Reachable : KStore P ACP → Prop
  | init : Reachable (init acp₀)
  | block {st st' : KStore P ACP} (B : NodeBlock P ACP) :
      Reachable st → onBlock δ gate st B = some st' → Reachable st'
  | attestation {st : KStore P ACP} (a : FG.Att P.n) :
      Reachable st → Reachable (onAttestation st a)

/-- Two stores have the same chain state at every root that both keep. -/
def SameRootσ (a b : KStore P ACP) : Prop :=
  ∀ r, (a.kept r).isSome → (b.kept r).isSome → a.σ r = b.σ r

theorem sameRootσ_iff {a b : KStore P ACP} :
    SameRootσ a b ↔ ∀ r, (a.kept r).isSome → (b.kept r).isSome → a.σ r = b.σ r := Iff.rfl

/-! ## Chains linked from genesis -/

/-- A chain extended by one block is linked when the chain is and the block names the chain's
last root (genesis for the empty chain) as its parent. -/
theorem linked_append {c : List (NodeBlock P ACP)} {B : NodeBlock P ACP} :
    Store.LinkedFromGenesis P ACP (c ++ [B]) ↔
      Store.LinkedFromGenesis P ACP c ∧
        B.parent = (P.genesisRoot :: c.map Block.root).getLast? := by
  have key : ∀ l : List (NodeBlock P ACP), Store.LinkedFromGenesis P ACP l ↔
      l.map Block.parent = ((P.genesisRoot :: l.map Block.root).dropLast).map some := by
    intro l
    simp [Store.LinkedFromGenesis, List.dropLast_eq_take]
  have hne : P.genesisRoot :: c.map Block.root ≠ [] := List.cons_ne_nil _ _
  have hd : (P.genesisRoot :: (c ++ [B]).map Block.root).dropLast =
      P.genesisRoot :: c.map Block.root := by
    rw [List.map_append, ← List.cons_append, List.map_singleton, List.dropLast_concat]
  rw [key, key, hd, List.getLast?_eq_some_getLast hne]
  conv_lhs => rw [← List.dropLast_concat_getLast hne]
  simp only [List.map_append, List.map_cons, List.map_nil]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- The last root of a chain ending at `A` (genesis for the empty chain). -/
theorem lastRoot_of_ends {c : List (NodeBlock P ACP)} {A : NodeBlock P ACP}
    (h : (c = [] ∧ A = P.genesisBlock acp₀) ∨ c.getLast? = some A) :
    (P.genesisRoot :: c.map Block.root).getLast? = some A.root := by
  rcases h with ⟨rfl, rfl⟩ | h
  · rfl
  · rw [List.getLast?_cons, List.getLast?_map, h]
    rfl

/-! ## The invariant -/

/-- The invariant of a reachable store, without the frame part. -/
private structure InvK (st : KStore P ACP) : Prop where
  keyed : ∀ r B, st.kept r = some B → B.root = r
  genesis : st.kept P.genesisRoot = some (P.genesisBlock acp₀)
  σ_genesis : st.σ P.genesisRoot = FG.ChainState.init P.fg
  parent : ∀ B ∈ st.keptSet, B = P.genesisBlock acp₀ ∨ ∃ A ∈ st.keptSet, B.parent = some A.root ∧
    (∀ w ∈ gate (st.σ A.root) B.fgView, (st.kept w).isSome) ∧
    δ (st.σ A.root) B.fgView = some (st.σ B.root)
  tree_sub : ∀ r B, st.blocks r = some B → st.kept r = some B
  chain : ∀ B ∈ st.keptSet, ∃ c : List (NodeBlock P ACP), (∀ X ∈ c, X ∈ st.keptSet) ∧
    Store.LinkedFromGenesis P ACP c ∧ ((c = [] ∧ B = P.genesisBlock acp₀) ∨ c.getLast? = some B) ∧
    FG.FGParams.chainStateBy δ (FG.ChainState.init P.fg) (c.map Block.fgView) = some (st.σ B.root)

/-- The invariant of a reachable store: `InvK` and every block of `K` extending `Σ.F` inside `K`
is in `Σ.T`. -/
private def Inv (st : KStore P ACP) : Prop :=
  InvK δ gate acp₀ st ∧ ∀ X, Goldilocks.Anc st.keptSet st.F X → X ∈ st.tree

/-- The invariant reads only `K`, `Σ.σ`, the tree table and `Σ.F`. -/
private theorem Inv.congr {st st' : KStore P ACP} (h : Inv δ gate acp₀ st)
    (hk : st'.kept = st.kept) (hσ : st'.σ = st.σ) (hb : st'.blocks = st.blocks)
    (hF : st'.F = st.F) :
    Inv δ gate acp₀ st' := by
  have hK : st'.keptSet = st.keptSet := by
    ext Y
    rw [mem_keptSet, mem_keptSet, hk]
  have hT : st'.tree = st.tree := Store.tree_congr hb
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hk]; exact h1
  · rw [hk]; exact h2
  · rw [hσ]; exact h3
  · rw [hK, hσ, hk]; exact h4
  · rw [hb, hk]; exact h5
  · rw [hK, hσ]; exact h6
  · rw [hK, hF, hT]; exact h7

private theorem inv_init : Inv δ gate acp₀ (init acp₀ : KStore P ACP) := by
  have hk : ∀ r B, (init acp₀ : KStore P ACP).kept r = some B ↔
      r = P.genesisRoot ∧ B = P.genesisBlock acp₀ := by
    intro r B
    rw [init_kept]
    change (if r = P.genesisRoot then some (P.genesisBlock acp₀) else none) = some B ↔ _
    split_ifs with h
    · refine ⟨fun e => ⟨h, (Option.some.inj e).symm⟩, ?_⟩
      rintro ⟨-, rfl⟩
      rfl
    · refine ⟨fun e => (by cases e), ?_⟩
      rintro ⟨e, -⟩
      exact absurd e h
  have hb : (init acp₀ : KStore P ACP).blocks = (init acp₀ : KStore P ACP).kept := by
    rw [init_kept, init_toStore]
  have hσ : ∀ r, (init acp₀ : KStore P ACP).σ r = FG.ChainState.init P.fg := by
    intro r
    rw [init_toStore]
    rfl
  have hF : (init acp₀ : KStore P ACP).F = P.genesisBlock acp₀ := by
    rw [init_toStore]
    rfl
  have hmem : ∀ B, B ∈ (init acp₀ : KStore P ACP).keptSet → B = P.genesisBlock acp₀ :=
    fun B hB => ((hk _ _).1 (mem_keptSet.1 hB)).2
  refine ⟨⟨fun r B e => ?_, (hk _ _).2 ⟨rfl, rfl⟩, hσ _, fun B hB => Or.inl (hmem B hB),
    fun r B e => hb ▸ e, fun B hB => ?_⟩, fun X hX => ?_⟩
  · obtain ⟨rfl, rfl⟩ := (hk _ _).1 e
    rfl
  · obtain rfl := hmem B hB
    exact ⟨[], by simp, by simp [Store.LinkedFromGenesis], Or.inl ⟨rfl, rfl⟩, by
      exact (FG.FGParams.chainStateBy_nil δ _).trans (congrArg some (hσ _).symm)⟩
  · change (init acp₀ : KStore P ACP).blocks X.root = some X
    rw [hb]
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hX with h | ⟨_, _, e⟩
    · rw [h, hF]
      exact (hk _ _).2 ⟨rfl, rfl⟩
    · exact mem_keptSet.1 e.2.1

/-- `K` after keeping `B` under a new root. -/
private theorem keptSet_update {st st' : KStore P ACP} {B : NodeBlock P ACP}
    (hnew : st.kept B.root = none) (hk : st'.kept = Function.update st.kept B.root (some B)) :
    st'.keptSet = insert B st.keptSet := by
  ext Y
  rw [Set.mem_insert_iff, mem_keptSet, mem_keptSet, hk, Function.update_apply]
  split_ifs with hY
  · refine ⟨fun e => Or.inl (Option.some.inj e).symm, ?_⟩
    rintro (rfl | e)
    · rfl
    · rw [hY, hnew] at e
      cases e
  · refine ⟨Or.inr, ?_⟩
    rintro (rfl | e)
    · exact absurd rfl hY
    · exact e

/-- Ancestry from `Σ.F` inside `K` stays inside `Σ.T` when every block extending `Σ.F` in `K` is
in `Σ.T`. -/
private theorem anc_tree_of_anc_kept {K T : Set (NodeBlock P ACP)} {F X : NodeBlock P ACP}
    (hext : ∀ Y, Goldilocks.Anc K F Y → Y ∈ T) (h : Goldilocks.Anc K F X) :
    Goldilocks.Anc T F X := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail Y Z hY e ih => exact ih.tail ⟨hext Y hY, hext Z (hY.tail e), e.2.2⟩

private theorem inv_onBlock {st st' : KStore P ACP} {B : NodeBlock P ACP}
    (h : Inv δ gate acp₀ st) (hs : onBlock δ gate st B = some st') : Inv δ gate acp₀ st' := by
  obtain ⟨hI, hext⟩ := h
  obtain ⟨st₁, hkeep, rfl⟩ := (onBlock_eq_some_iff δ gate).1 hs
  obtain ⟨pr, σ', hpr, hnew, hpar, hwit, hσ', hk₁, hσ₁, hb₁, hF₁⟩ := keep_spec δ gate hkeep
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 hpar
  have hAr : A.root = pr := hI.keyed _ _ hA
  have hAK : A ∈ st.keptSet := by
    rw [mem_keptSet, hAr]
    exact hA
  -- Roots of `K` other than the new one.
  have hne : ∀ r, (st.kept r).isSome → r ≠ B.root := by
    rintro r hr rfl
    rw [hnew] at hr
    cases hr
  have hKX : ∀ X ∈ st.keptSet, X.root ≠ B.root := fun X hX =>
    hne _ (Option.isSome_iff_exists.2 ⟨X, mem_keptSet.1 hX⟩)
  have hσX : ∀ X ∈ st.keptSet, st₁.σ X.root = st.σ X.root := fun X hX => by
    rw [hσ₁, Function.update_of_ne (hKX X hX)]
  have hkmono : ∀ w, (st.kept w).isSome → (st₁.kept w).isSome := fun w hw => by
    rw [hk₁, Function.update_of_ne (hne w hw)]
    exact hw
  have hK₁ : st₁.keptSet = insert B st.keptSet := keptSet_update hnew hk₁
  have hT₁ : st₁.tree = st.tree := Store.tree_congr hb₁
  have hBnew : st.blocks B.root = none := by
    cases e : st.blocks B.root with
    | none => rfl
    | some Y =>
      rw [hI.tree_sub _ _ e] at hnew
      cases hnew
  have hσB : st₁.σ B.root = σ' := by rw [hσ₁, Function.update_self]
  -- No block of `K` names the new root as its parent.
  have hleaf : ∀ V ∈ st.keptSet, V.parent ≠ some B.root := by
    intro V hV hVp
    rcases hI.parent V hV with rfl | ⟨W, hW, hWp, -⟩
    · cases hVp
    · rw [hWp] at hVp
      exact hKX W hW (Option.some.inj hVp)
  have hFT : st.F ∈ st.tree := hext _ Relation.ReflTransGen.refl
  have hBF : B ≠ st.F := by
    rintro rfl
    exact hKX _ (mem_keptSet.2 (hI.tree_sub _ _ hFT)) rfl
  have hB_ne_pr : B.root ≠ pr := fun e => hne pr hpar e.symm
  -- Blocks other than `B` that extend `Σ.F` inside the new `K` are in `Σ.T`.
  have hrest : ∀ X, X ≠ B → Goldilocks.Anc (insert B st.keptSet) st.F X → X ∈ st.tree := by
    intro X hXB hX
    by_cases hXF : st.F = X
    · exact hXF ▸ hFT
    · have hXK : X ∈ st.keptSet := (Set.mem_insert_iff.1 (Anc.mem hX hXF).2).resolve_left hXB
      exact hext X (hX.of_insert hXK hleaf)
  -- The invariant after `keep`, without the frame part.
  have h₁ : InvK δ gate acp₀ st₁ := by
    refine ⟨fun r X e => ?_, ?_, ?_, ?_, fun r X e => ?_, ?_⟩
    · rw [hk₁, Function.update_apply] at e
      split_ifs at e with hr
      · rw [← Option.some.inj e, hr]
      · exact hI.keyed _ _ e
    · rw [hk₁, Function.update_of_ne (hne _ (Option.isSome_iff_exists.2 ⟨_, hI.genesis⟩))]
      exact hI.genesis
    · rw [hσ₁, Function.update_of_ne (hne _ (Option.isSome_iff_exists.2 ⟨_, hI.genesis⟩))]
      exact hI.σ_genesis
    · rw [hK₁]
      rintro X (rfl | hX)
      · refine Or.inr ⟨A, Set.mem_insert_of_mem _ hAK, hAr ▸ hpr, ?_, ?_⟩
        · rw [hσX A hAK, hAr]
          exact fun w hw => hkmono w (hwit w hw)
        · rw [hσX A hAK, hσB, hAr]
          exact hσ'
      · rcases hI.parent X hX with hg | ⟨W, hW, hWp, hWg, hWδ⟩
        · exact Or.inl hg
        · refine Or.inr ⟨W, Set.mem_insert_of_mem _ hW, hWp, ?_, ?_⟩
          · rw [hσX W hW]
            exact fun w hw => hkmono w (hWg w hw)
          · rw [hσX W hW, hσX X hX]
            exact hWδ
    · rw [hb₁] at e
      rw [hk₁, Function.update_of_ne (hne r (Option.isSome_iff_exists.2 ⟨_, hI.tree_sub _ _ e⟩))]
      exact hI.tree_sub _ _ e
    · rw [hK₁]
      rintro X (rfl | hX)
      · obtain ⟨c, hc, hl, hend, hfold⟩ := hI.chain A hAK
        refine ⟨c ++ [X], fun Y hY => ?_, linked_append.2 ⟨hl, ?_⟩, Or.inr (by simp), ?_⟩
        · rcases List.mem_append.1 hY with hY | hY
          · exact Set.mem_insert_of_mem _ (hc Y hY)
          · rw [List.mem_singleton.1 hY]
            exact Set.mem_insert _ _
        · rw [lastRoot_of_ends acp₀ hend, hAr]
          exact hpr
        · simp only [List.map_append, List.map_cons, List.map_nil]
          refine (FG.FGParams.chainStateBy_append_singleton δ _ _ _).trans ?_
          rw [hfold, Option.bind_some, hσB, hAr]
          exact hσ'
      · obtain ⟨c, hc, hl, hend, hfold⟩ := hI.chain X hX
        exact ⟨c, fun Y hY => Set.mem_insert_of_mem _ (hc Y hY), hl, hend, by rw [hfold, hσX X hX]⟩
  -- `acceptT`: the frame part.
  have hK' : (acceptT st₁ B).keptSet = insert B st.keptSet := by
    rw [← hK₁]
    ext Y
    rw [mem_keptSet, mem_keptSet, acceptT_kept]
  have hI' : InvK δ gate acp₀ (acceptT st₁ B) := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h₁
    have hk := acceptT_kept st₁ B
    have hσ := acceptT_σ st₁ B
    have hKs : (acceptT st₁ B).keptSet = st₁.keptSet := by
      ext Y
      rw [mem_keptSet, mem_keptSet, hk]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hk]; exact h1
    · rw [hk]; exact h2
    · rw [hσ]; exact h3
    · rw [hKs, hσ, hk]; exact h4
    · intro r X e
      rw [hk]
      rcases acceptT_spec (st := st₁) (B := B) (hb₁ ▸ hBnew) with ⟨-, hb, -⟩ | ⟨-, hst⟩
      · rw [hb, Function.update_apply] at e
        split_ifs at e with hr
        · rw [← Option.some.inj e, hr, hk₁, Function.update_self]
        · exact h5 _ _ e
      · rw [show (acceptT st₁ B).blocks = st₁.blocks from congrArg Store.blocks hst] at e
        exact h5 _ _ e
    · rw [hKs, hσ]; exact h6
  rcases acceptT_spec (st := st₁) (B := B) (hb₁ ▸ hBnew) with ⟨-, -, htree, hFcase⟩ | ⟨hA', hst⟩
  · refine ⟨hI', fun X hX => ?_⟩
    rw [hK'] at hX
    rw [htree, hT₁]
    rw [hT₁, hF₁] at hFcase
    have hFX : Goldilocks.Anc (insert B st.keptSet) st.F X := by
      rcases hFcase with e | e
      · rwa [e] at hX
      · have hTK : st.tree ⊆ st.keptSet := fun Y hY => mem_keptSet.2 (hI.tree_sub _ _ hY)
        exact (Anc.mono (Set.insert_subset_insert hTK) e).trans hX
    by_cases hXB : X = B
    · exact hXB ▸ Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hrest X hXB hFX)
  · refine ⟨hI', fun X hX => ?_⟩
    have hT' : (acceptT st₁ B).tree = st.tree := by
      rw [hst]
      exact hT₁
    have hF' : (acceptT st₁ B).F = st.F := by
      rw [hst]
      exact hF₁
    rw [hK', hF'] at hX
    rw [hT']
    by_cases hXB : X = B
    · subst hXB
      exfalso
      apply hA'
      rw [hT₁, hF₁]
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hX with e | ⟨Z, hZ, e⟩
      · exact absurd e hBF
      · have hZB : Z ≠ X := by
          rintro rfl
          exact hB_ne_pr (Option.some.inj (e.2.2.symm.trans hpr))
        have hZK : Z ∈ st.keptSet := (Set.mem_insert_iff.1 e.1).resolve_left hZB
        have hZ' : Goldilocks.Anc st.keptSet st.F Z := Anc.of_insert hZ hZK hleaf
        exact (Anc.mono (Set.subset_insert _ _) (anc_tree_of_anc_kept hext hZ')).tail
          ⟨Set.mem_insert_of_mem _ (hext Z hZ'), Set.mem_insert _ _, e.2.2⟩
    · exact hrest X hXB hX

private theorem inv_onAttestation {st : KStore P ACP} (h : Inv δ gate acp₀ st) (a : FG.Att P.n) :
    Inv δ gate acp₀ (onAttestation st a) := by
  obtain ⟨atts, he⟩ := Store.onAttestation_eq st.toStore a
  have hst : (onAttestation st a).toStore = { st.toStore with atts } :=
    (onAttestation_toStore st a).trans he
  exact Inv.congr δ gate acp₀ h (onAttestation_kept st a) (by rw [hst]) (by rw [hst])
    (by rw [hst])

private theorem inv_of_reachable {st : KStore P ACP} (h : Reachable δ gate acp₀ st) :
    Inv δ gate acp₀ st := by
  induction h with
  | init => exact inv_init δ gate acp₀
  | block _ _ hs ih => exact inv_onBlock δ gate acp₀ ih hs
  | attestation a _ ih => exact inv_onAttestation δ gate acp₀ ih a

/-! ## The invariant of a reachable store -/

variable {δ gate acp₀}

/-- `K` is kept by root. -/
theorem kept_keyed {st : KStore P ACP} (h : Reachable δ gate acp₀ st) {r : Nat}
    {B : NodeBlock P ACP} (hB : st.kept r = some B) : B.root = r :=
  (inv_of_reachable δ gate acp₀ h).1.keyed _ _ hB

/-- Genesis is kept. -/
theorem genesis_mem_keptSet {st : KStore P ACP} (h : Reachable δ gate acp₀ st) :
    P.genesisBlock acp₀ ∈ st.keptSet :=
  mem_keptSet.2 (inv_of_reachable δ gate acp₀ h).1.genesis

/-- The state of genesis is the initial state. -/
theorem kept_σ_genesis {st : KStore P ACP} (h : Reachable δ gate acp₀ st) :
    st.σ P.genesisRoot = FG.ChainState.init P.fg :=
  (inv_of_reachable δ gate acp₀ h).1.σ_genesis

/-- **`K` is closed under parents.** Every kept block other than genesis has its parent kept. -/
theorem kept_parent_closed {st : KStore P ACP} (h : Reachable δ gate acp₀ st)
    {B : NodeBlock P ACP} (hB : B ∈ st.keptSet) :
    B = P.genesisBlock acp₀ ∨ ∃ A ∈ st.keptSet, B.parent = some A.root := by
  rcases (inv_of_reachable δ gate acp₀ h).1.parent B hB with hg | ⟨A, hA, hp, -⟩
  · exact Or.inl hg
  · exact Or.inr ⟨A, hA, hp⟩

/-- The kept parent named by a kept block is the one the invariant records. -/
private theorem kept_parent_record {st : KStore P ACP} (h : Reachable δ gate acp₀ st)
    {A B : NodeBlock P ACP} (hA : A ∈ st.keptSet) (hB : B ∈ st.keptSet)
    (hp : B.parent = some A.root) :
    (∀ w ∈ gate (st.σ A.root) B.fgView, (st.kept w).isSome) ∧
      δ (st.σ A.root) B.fgView = some (st.σ B.root) := by
  rcases (inv_of_reachable δ gate acp₀ h).1.parent B hB with rfl | ⟨A', hA', hp', hg, hδ⟩
  · cases hp
  · have hr : A'.root = A.root := Option.some.inj (hp'.symm.trans hp)
    have : A' = A := Option.some.inj ((mem_keptSet.1 hA').symm.trans (hr ▸ mem_keptSet.1 hA))
    subst this
    exact ⟨hg, hδ⟩

/-- **The state of a kept block is its transition from its parent's.** -/
theorem kept_σ_step {st : KStore P ACP} (h : Reachable δ gate acp₀ st)
    {A B : NodeBlock P ACP} (hA : A ∈ st.keptSet) (hB : B ∈ st.keptSet)
    (hp : B.parent = some A.root) : δ (st.σ A.root) B.fgView = some (st.σ B.root) :=
  (kept_parent_record h hA hB hp).2

/-- **`K` is closed under the gate.** Every root that the gate names for a kept block, against
its parent's state, is the root of a kept block. -/
theorem kept_gate_closed {st : KStore P ACP} (h : Reachable δ gate acp₀ st)
    {A B : NodeBlock P ACP} (hA : A ∈ st.keptSet) (hB : B ∈ st.keptSet)
    (hp : B.parent = some A.root) :
    ∀ w ∈ gate (st.σ A.root) B.fgView, ∃ W ∈ st.keptSet, W.root = w := by
  intro w hw
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 ((kept_parent_record h hA hB hp).1 w hw)
  have hr : W.root = w := kept_keyed h hW
  exact ⟨W, mem_keptSet.2 (hr ▸ hW), hr⟩

/-- **The state of a kept block is its `K` chain's fold** (the shape of G0.1). Every kept block
`B` has a chain in `K`: blocks linked from genesis, oldest first, ending at `B` (empty for
genesis); and `Σ.σ[B]` is the fold of `δ` over that chain from the initial state. -/
theorem kept_σ_chain {st : KStore P ACP} (h : Reachable δ gate acp₀ st)
    {B : NodeBlock P ACP} (hB : B ∈ st.keptSet) :
    ∃ c : List (NodeBlock P ACP), (∀ X ∈ c, X ∈ st.keptSet) ∧ Store.LinkedFromGenesis P ACP c ∧
      ((c = [] ∧ B = P.genesisBlock acp₀) ∨ c.getLast? = some B) ∧
      FG.FGParams.chainStateBy δ (FG.ChainState.init P.fg) (c.map Block.fgView) =
        some (st.σ B.root) :=
  (inv_of_reachable δ gate acp₀ h).1.chain B hB

/-- **`Σ.T ⊆ K`.** -/
theorem tree_sub_kept {st : KStore P ACP} (h : Reachable δ gate acp₀ st) :
    st.tree ⊆ st.keptSet :=
  fun _ hB => mem_keptSet.2 ((inv_of_reachable δ gate acp₀ h).1.tree_sub _ _ hB)

/-- **A kept block extending `Σ.F` is in `Σ.T`.** Every block of `K` that extends `Σ.F` inside
`K` is in the tree: a block kept off `Σ.F` never enters the frame later. -/
theorem kept_ext_F_sub_tree {st : KStore P ACP} (h : Reachable δ gate acp₀ st)
    {X : NodeBlock P ACP} (hX : Goldilocks.Anc st.keptSet st.F X) : X ∈ st.tree :=
  (inv_of_reachable δ gate acp₀ h).2 X hX

/-- **Coherent stores have the same states.** Two reachable stores (one transition, one gate,
one genesis) that hold the same block at every root both keep have the same chain state at every
such root. -/
theorem sameRootσ_of_coherent {a b : KStore P ACP} (ha : Reachable δ gate acp₀ a)
    (hb : Reachable δ gate acp₀ b)
    (hcoh : ∀ r X Y, a.kept r = some X → b.kept r = some Y → X = Y) : SameRootσ a b := by
  have Ia := inv_of_reachable δ gate acp₀ ha
  have Ib := inv_of_reachable δ gate acp₀ hb
  have key : ∀ (c : List (NodeBlock P ACP)) (X : NodeBlock P ACP), (∀ Z ∈ c, Z ∈ a.keptSet) →
      Store.LinkedFromGenesis P ACP c →
      ((c = [] ∧ X = P.genesisBlock acp₀) ∨ c.getLast? = some X) →
      X ∈ a.keptSet → X ∈ b.keptSet → a.σ X.root = b.σ X.root := by
    intro c
    induction c using List.reverseRecOn with
    | nil =>
      rintro X - - (⟨-, rfl⟩ | h) - -
      · exact Ia.1.σ_genesis.trans Ib.1.σ_genesis.symm
      · cases h
    | append_singleton c Y ih =>
      rintro X hc hl (⟨h, -⟩ | hend) hXa hXb
      · exact absurd h (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      obtain rfl : Y = X := by simpa using hend
      obtain ⟨hl', hpar⟩ := linked_append.1 hl
      -- The block that `c` ends at.
      obtain ⟨A, hAa, hendA⟩ : ∃ A ∈ a.keptSet,
          (c = [] ∧ A = P.genesisBlock acp₀) ∨ c.getLast? = some A := by
        cases hc' : c.getLast? with
        | none =>
          exact ⟨_, mem_keptSet.2 Ia.1.genesis, Or.inl ⟨List.getLast?_eq_none_iff.1 hc', rfl⟩⟩
        | some Z => exact ⟨Z, hc Z (List.mem_append_left _ (List.mem_of_getLast? hc')), Or.inr rfl⟩
      have hpA : Y.parent = some A.root := hpar.trans (lastRoot_of_ends acp₀ hendA)
      have hδa := kept_σ_step ha hAa hXa hpA
      rcases Ib.1.parent Y hXb with rfl | ⟨A', hA'b, hp', -, hδb⟩
      · cases hpA
      have hr : A'.root = A.root := Option.some.inj (hp'.symm.trans hpA)
      obtain rfl : A = A' := hcoh _ _ _ (mem_keptSet.1 hAa) (hr ▸ mem_keptSet.1 hA'b)
      have hAσ := ih A (fun Z hZ => hc Z (List.mem_append_left _ hZ)) hl' hendA hAa hA'b
      rw [hAσ, hδb] at hδa
      exact (Option.some.inj hδa).symm
  intro r hra hrb
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 hra
  obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.1 hrb
  obtain rfl := hcoh _ _ _ hX hY
  have hXr : X.root = r := Ia.1.keyed _ _ hX
  subst hXr
  obtain ⟨c, hc, hl, hend, -⟩ := Ia.1.chain X (mem_keptSet.2 hX)
  exact key c X hc hl hend (mem_keptSet.2 hX) (mem_keptSet.2 hY)

end Consensus.Goldilocks.KStore

end
