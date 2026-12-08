module
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree

public section

/-! # Witnessed timeout: the tree and the caches of a reachable store

For any transition `δ` and gate, a reachable store with a dependency store satisfies today's tree
and cache facts (G0.3 shape) on its FG part (`treeCaches`): `Σ.T` holds genesis, is kept by root
and closed under parents; `Σ.F ⪯ Σ.J` are blocks of `Σ.T`; `(Σ.J, Σ.h_j)` is the justification of a
state of `Σ.T`; `Σ.h_max` is the greatest state height of `Σ.T`. The caches read `Σ.T` only, so the
blocks kept in `K` off `Σ.F` do not reach them.

Every block of `K` extends genesis inside `K` (`genesis_anc_kept`), and ancestry inside `K` below
a block of `Σ.T` is ancestry inside `Σ.T` (`anc_tree_of_anc_kept`). -/

namespace Consensus.Goldilocks

namespace Store

variable {P : Params} {ACP : Type}

/-- The tree and cache facts of an FG state. -/
structure TreeCaches (acp₀ : ACP) (st : Store P ACP) : Prop where
  root : ∀ r X, st.blocks r = some X → X.root = r
  genesis_mem : P.genesisBlock acp₀ ∈ st.tree
  parent : ∀ X ∈ st.tree, X = P.genesisBlock acp₀ ∨ ∃ A ∈ st.tree, X.parent = some A.root
  F_mem : st.F ∈ st.tree
  J_mem : st.J ∈ st.tree
  F_J : st.Anc st.F st.J
  J_just : ∃ B ∈ st.tree, (st.σ B.root).J = st.J.root ∧ (st.σ B.root).hj = st.hj
  hmax_ge : ∀ B ∈ st.tree, (st.σ B.root).h ≤ st.hmax
  hmax_eq : ∃ B ∈ st.tree, (st.σ B.root).h = st.hmax

/-- The facts read only the tree table, the caches and the states of the tree. -/
theorem TreeCaches.congr {acp₀ : ACP} {st st' : Store P ACP} (h : TreeCaches acp₀ st)
    (hb : st'.blocks = st.blocks) (hF : st'.F = st.F) (hJ : st'.J = st.J) (hj : st'.hj = st.hj)
    (hm : st'.hmax = st.hmax) (hσ : ∀ X ∈ st.tree, st'.σ X.root = st.σ X.root) :
    TreeCaches acp₀ st' := by
  have hT : st'.tree = st.tree := tree_congr hb
  have hA : st'.Anc = st.Anc := by
    change Goldilocks.Anc st'.tree = Goldilocks.Anc st.tree
    rw [hT]
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨Z, hZ, hZ1, hZ2⟩, h8, ⟨W, hW, hWe⟩⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨Z, hT ▸ hZ, ?_, ?_⟩, ?_, ⟨W, hT ▸ hW, ?_⟩⟩
  · rw [hb]; exact h1
  · rw [hT]; exact h2
  · rw [hT]; exact h3
  · rw [hT, hF]; exact h4
  · rw [hT, hJ]; exact h5
  · rw [hA, hF, hJ]; exact h6
  · rw [hσ Z hZ, hJ]; exact hZ1
  · rw [hσ Z hZ, hj]; exact hZ2
  · intro X hX
    rw [hT] at hX
    rw [hσ X hX, hm]
    exact h8 X hX
  · rw [hσ W hW, hm]; exact hWe

/-- A block held under a root is a block of the tree. -/
theorem TreeCaches.mem_tree {acp₀ : ACP} {st : Store P ACP} (h : TreeCaches acp₀ st) {r : Nat}
    {X : NodeBlock P ACP} (hX : st.blocks r = some X) : X ∈ st.tree := by
  change st.blocks X.root = some X
  rw [h.root r X hX]
  exact hX

/-- **Accepting a block that extends `Σ.F`** (the tree write, `update_finality` with the block's
recorded state, the pool) keeps the facts. -/
theorem TreeCaches.accept {acp₀ : ACP} {st : Store P ACP} (h : TreeCaches acp₀ st)
    {B : NodeBlock P ACP} (hnew : st.blocks B.root = none) (hpar : B.parent ≠ some B.root)
    (hA : Goldilocks.Anc (insert B st.tree) st.F B) :
    TreeCaches acp₀ ((Store.updateFinality
      { st with blocks := Function.update st.blocks B.root (some B) } (st.σ B.root)).addAtts
        B.fgPayload) := by
  obtain ⟨hb, hσ, -, hm, hJ, hF⟩ := Store.updateFinality_spec
    { st with blocks := Function.update st.blocks B.root (some B) } (st.σ B.root)
  obtain ⟨atts, he⟩ := Store.addAtts_eq (Store.updateFinality
    { st with blocks := Function.update st.blocks B.root (some B) } (st.σ B.root)) B.fgPayload
  rw [he]
  have ht₁ : ({ st with blocks := Function.update st.blocks B.root (some B) } : Store P ACP).tree =
      insert B st.tree := KStore.tree_update hnew
  generalize hs : ({ (Store.updateFinality
    { st with blocks := Function.update st.blocks B.root (some B) } (st.σ B.root)) with
      atts := atts } : Store P ACP) = s
  have hsb : s.blocks = Function.update st.blocks B.root (some B) := hs ▸ hb
  have hsσ : s.σ = st.σ := hs ▸ hσ
  have hsm : s.hmax = max st.hmax (st.σ B.root).h := hs ▸ hm
  have hst : s.tree = insert B st.tree := (tree_congr hsb).trans ht₁
  have hJ' : (s.J = st.J ∧ s.hj = st.hj) ∨ (Function.update st.blocks B.root (some B)
      (st.σ B.root).J = some s.J ∧ s.hj = (st.σ B.root).hj ∧ s.Anc st.F s.J) := by
    rw [Store.Anc, hst]
    subst hs
    rcases hJ with hJ | ⟨h1, h2, h3, -⟩
    · exact Or.inl hJ
    · rw [Store.Anc, ht₁] at h3
      exact Or.inr ⟨h1, h2, h3⟩
  have hF' : s.F = st.F ∨ (Function.update st.blocks B.root (some B) (st.σ B.root).F = some s.F ∧
      s.Anc st.F s.F ∧ s.Anc s.F s.J) := by
    rw [Store.Anc, hst]
    subst hs
    rcases hF with hF | ⟨h1, h2, -, h4⟩
    · exact Or.inl hF
    · rw [Store.Anc, ht₁] at h2 h4
      exact Or.inr ⟨h1, h2, h4⟩
  clear hs hb hσ hm hJ hF he
  have hmem : ∀ {Y}, Y ∈ s.tree ↔ Y = B ∨ Y ∈ st.tree := by
    intro Y; rw [hst]; rfl
  have hold : ∀ {Y}, Y ∈ st.tree → Y ∈ s.tree := fun hY => hmem.2 (Or.inr hY)
  have hBt : B ∈ s.tree := hmem.2 (Or.inl rfl)
  have hroot : ∀ r Y, s.blocks r = some Y → Y.root = r := by
    intro r Y hY
    rw [hsb, Function.update_apply] at hY
    split_ifs at hY with hr
    · cases hY; exact hr.symm
    · exact h.root r Y hY
  have hmemr : ∀ {r Y}, Function.update st.blocks B.root (some B) r = some Y → Y ∈ s.tree :=
    fun {r Y} hY => by
      change s.blocks Y.root = some Y
      rw [hroot r Y (hsb ▸ hY), hsb]
      exact hY
  have hBF : B ≠ st.F := by
    rintro rfl
    rw [(h.F_mem : st.blocks st.F.root = some st.F)] at hnew
    cases hnew
  refine ⟨hroot, hold h.genesis_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    rcases hmem.1 hX with rfl | hX
    · rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hA with e | ⟨Z, -, e⟩
      · exact absurd e hBF
      · have hZB : Z ≠ X := by
          rintro rfl
          exact hpar e.2.2
        exact Or.inr ⟨Z, hold ((Set.mem_insert_iff.1 e.1).resolve_left hZB), e.2.2⟩
    · rcases h.parent X hX with hg | ⟨A, hA, hp⟩
      · exact Or.inl hg
      · exact Or.inr ⟨A, hold hA, hp⟩
  · rcases hF' with hF' | ⟨h1, -, -⟩
    · exact hF' ▸ hold h.F_mem
    · exact hmemr h1
  · rcases hJ' with ⟨hJ', -⟩ | ⟨h1, -, -⟩
    · exact hJ' ▸ hold h.J_mem
    · exact hmemr h1
  · have hmono : st.Anc st.F st.J → s.Anc st.F st.J := Anc.mono fun Y hY => hold hY
    rcases hF' with hF' | ⟨-, -, h3⟩
    · rw [hF']
      rcases hJ' with ⟨hJ', -⟩ | ⟨-, -, h3⟩
      · exact hJ' ▸ hmono h.F_J
      · exact h3
    · exact h3
  · rcases hJ' with ⟨hJ', hj'⟩ | ⟨h1, h2, -⟩
    · obtain ⟨W, hW, h1, h2⟩ := h.J_just
      exact ⟨W, hold hW, by rw [hsσ, h1, hJ'], by rw [hsσ, h2, hj']⟩
    · exact ⟨B, hBt, by rw [hsσ]; exact (hroot _ _ (by rw [hsb]; exact h1)).symm,
        by rw [hsσ, h2]⟩
  · intro Y hY
    rw [hsm, hsσ]
    rcases hmem.1 hY with rfl | hY
    · exact le_max_right _ _
    · exact (h.hmax_ge Y hY).trans (le_max_left _ _)
  · rw [hsm, hsσ]
    rcases le_total st.hmax (st.σ B.root).h with hle | hle
    · exact ⟨B, hBt, by rw [max_eq_right hle]⟩
    · obtain ⟨W, hW, hWe⟩ := h.hmax_eq
      exact ⟨W, hold hW, by rw [hWe, max_eq_left hle]⟩

end Store

namespace KStore

variable {P : Params} {ACP : Type}
  {δ : FG.ChainState P.n → FG.FGBlock P.n → Option (FG.ChainState P.n)}
  {gate : FG.ChainState P.n → FG.FGBlock P.n → List Nat} {acp₀ : ACP}

/-- Every block of a chain of `K` linked from genesis, and genesis, is an ancestor inside `K` of
the chain's last block. -/
theorem anc_of_kept_chain {st : KStore P ACP} (h : Reachable δ gate acp₀ st) :
    ∀ {c : List (NodeBlock P ACP)} {B : NodeBlock P ACP}, (∀ X ∈ c, X ∈ st.keptSet) →
      Store.LinkedFromGenesis P ACP c →
      ((c = [] ∧ B = P.genesisBlock acp₀) ∨ c.getLast? = some B) →
      ∀ X, (X = P.genesisBlock acp₀ ∨ X ∈ c) → Goldilocks.Anc st.keptSet X B := by
  intro c
  induction c using List.reverseRecOn with
  | nil =>
    rintro B - - (⟨-, rfl⟩ | hB) X (rfl | hX)
    · exact .refl
    · cases hX
    · cases hB
    · cases hX
  | append_singleton c Y ih =>
    rintro B hc hl (⟨hn, -⟩ | hend) X hX
    · exact absurd hn (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    obtain rfl : Y = B := by simpa using hend
    obtain ⟨hl', hpar⟩ := linked_append.1 hl
    obtain ⟨A, hAK, hendA⟩ : ∃ A ∈ st.keptSet,
        (c = [] ∧ A = P.genesisBlock acp₀) ∨ c.getLast? = some A := by
      cases hc' : c.getLast? with
      | none => exact ⟨_, genesis_mem_keptSet h, Or.inl ⟨List.getLast?_eq_none_iff.1 hc', rfl⟩⟩
      | some Z => exact ⟨Z, hc Z (List.mem_append_left _ (List.mem_of_getLast? hc')), Or.inr rfl⟩
    have he : ParentIn st.keptSet A Y :=
      ⟨hAK, hc Y (by simp), hpar.trans (lastRoot_of_ends acp₀ hendA)⟩
    have hc' : ∀ Z ∈ c, Z ∈ st.keptSet := fun Z hZ => hc Z (List.mem_append_left _ hZ)
    rcases hX with rfl | hX
    · exact (ih hc' hl' hendA _ (Or.inl rfl)).tail he
    · rcases List.mem_append.1 hX with hX | hX
      · exact (ih hc' hl' hendA X (Or.inr hX)).tail he
      · rw [List.mem_singleton.1 hX]
        exact .refl

/-- Every block of `K` extends genesis inside `K`. -/
theorem genesis_anc_kept {st : KStore P ACP} (h : Reachable δ gate acp₀ st) {B : NodeBlock P ACP}
    (hB : B ∈ st.keptSet) : Goldilocks.Anc st.keptSet (P.genesisBlock acp₀) B := by
  obtain ⟨c, hc, hl, hend, -⟩ := kept_σ_chain h hB
  exact anc_of_kept_chain h hc hl hend _ (Or.inl rfl)

private theorem treeCaches_init :
    Store.TreeCaches acp₀ (init acp₀ : KStore P ACP).toStore := by
  rw [init_toStore]
  have hmem : ∀ X : NodeBlock P ACP, X ∈ (Store.init acp₀ : Store P ACP).tree ↔
      X = P.genesisBlock acp₀ := by
    intro X
    change (if X.root = P.genesisRoot then some (P.genesisBlock acp₀) else none) = some X ↔ _
    split_ifs with hX
    · exact ⟨fun e => (Option.some.inj e).symm, fun e => e ▸ rfl⟩
    · exact ⟨fun e => (nomatch e), fun e => absurd (by rw [e]; rfl) hX⟩
  have hg := (hmem _).2 rfl
  refine ⟨fun r X e => ?_, hg, fun X hX => Or.inl ((hmem X).1 hX), hg, hg, .refl,
    ⟨_, hg, rfl, rfl⟩, fun X _ => le_rfl, ⟨_, hg, rfl⟩⟩
  change (if r = P.genesisRoot then some (P.genesisBlock acp₀) else none) = some X at e
  split_ifs at e with hr
  · cases e
    exact hr.symm

/-- **The tree and cache facts of a reachable store.** -/
theorem treeCaches {st : KStore P ACP} (h : Reachable δ gate acp₀ st) :
    Store.TreeCaches acp₀ st.toStore := by
  induction h with
  | init => exact treeCaches_init
  | @block st st' B hr hs ih =>
    obtain ⟨st₁, hkeep, rfl⟩ := (onBlock_eq_some_iff δ gate).1 hs
    obtain ⟨pr, σ', hpr, hnew, hpar, -, -, hst₁⟩ := (keep_eq_some_iff δ gate).1 hkeep
    have hTK := tree_sub_kept hr
    have hne : ∀ X ∈ st.tree, X.root ≠ B.root := fun X hX e => by
      have := mem_keptSet.1 (hTK hX)
      rw [e, hnew] at this
      cases this
    have hb₁ : st₁.blocks = st.blocks := by rw [hst₁]
    have hσ₁ : st₁.σ = Function.update st.σ B.root σ' := by rw [hst₁]
    have h₁ : Store.TreeCaches acp₀ st₁.toStore :=
      ih.congr hb₁ (by rw [hst₁]) (by rw [hst₁]) (by rw [hst₁]) (by rw [hst₁])
        fun X hX => by rw [hσ₁, Function.update_of_ne (hne X hX)]
    by_cases hA : Goldilocks.Anc (insert B st₁.tree) st₁.F B
    · rw [acceptT_of_anc hA]
      refine h₁.accept ?_ ?_ hA
      · rw [hb₁]
        cases e : st.blocks B.root with
        | none => rfl
        | some Y => exact absurd (ih.root _ _ e) (hne Y (ih.mem_tree e))
      · rw [hpr]
        intro e
        rw [Option.some.inj e, hnew] at hpar
        cases hpar
    · rw [acceptT_of_not_anc hA]
      exact h₁
  | attestation a _ ih =>
    obtain ⟨atts, he⟩ := Store.onAttestation_eq _ a
    rw [onAttestation_toStore, he]
    exact ih.congr rfl rfl rfl rfl rfl fun _ _ => rfl

/-- `Σ.T` is closed under ancestry inside `K`: an ancestor in `K` of a block of `Σ.T` is a block
of `Σ.T`, and the ancestry runs inside `Σ.T`. -/
theorem anc_tree_of_anc_kept {st : KStore P ACP} (h : Reachable δ gate acp₀ st)
    {A C : NodeBlock P ACP} (hAC : Goldilocks.Anc st.keptSet A C) (hC : C ∈ st.tree) :
    A ∈ st.tree ∧ st.Anc A C := by
  have hc := treeCaches h
  induction hAC with
  | refl => exact ⟨hC, .refl⟩
  | @tail Y Z _ e ih =>
    rcases hc.parent Z hC with rfl | ⟨W, hW, hWp⟩
    · exact absurd e.2.2 (by simp [Params.genesisBlock])
    have hWY : W = Y := by
      have h1 := mem_keptSet.1 (tree_sub_kept h hW)
      have h2 := mem_keptSet.1 e.1
      have hr : W.root = Y.root := Option.some.inj (hWp.symm.trans e.2.2)
      rw [hr] at h1
      exact Option.some.inj (h1.symm.trans h2)
    have hY : Y ∈ st.tree := hWY ▸ hW
    obtain ⟨h1, h2⟩ := ih hY
    exact ⟨h1, h2.tail ⟨hY, hC, e.2.2⟩⟩

end KStore

end Consensus.Goldilocks

end
