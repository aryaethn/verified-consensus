module
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Geometry
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Relay
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
public import Mathlib.Data.Set.Card

public section

/-! # Witnessed timeout: the outage frame argument

The frame facts of the outage proof under the witnessed rules, for the stores of the honest nodes
up to a read cut `i` (`WitnessedRead`: each reachable under `stateTransitionW` and the gate, no
root collision across their `K`s). Honesty is read at the cut: `Hon` is the set of nodes honest at
`i`, the fault bound is `2 |Honᶜ| < n`, and a source is held by a node of `Hon` at a cut `k ≤ i`.

An honest row is sourced with its height pair (`HonestRowsSourcedW`): the honest signer read
`(h, T)` as the height and entry of a block `D` of its tree, so the row names the block at height
`h` of `D`'s chain. Under the witnessed rules a timeout at a chain's height counts for progress
whatever block it names, so the rows that let a chain cross height `h` need not name the chain's
own entry; what replaces the entry is the row's *named block*:

* **Fact N** (`named_block_of_crossing`): a block `X` of an honest tree above height `h ≥ 1` has
  a row at height `h` below it signed by a node honest at the read cut, naming the entry of `X` at
  `h` or (a timeout) a block `N` of the reader's `K` at height `h` (the gate), with a source `D`
  above `N`; `N` is in the reader's tree when it extends the reader's `Σ.F`.
* **OB-F** (`J_compatible_of_rows`): a block compatible with every source is compatible with
  `Σ.J` (target rows of the justification quorum).
* **(VA)** (`held_candidate_of_rows`): a held block of the frame compatible with every source is
  a viable-ancestor candidate. In a top frame (`h_max = h_j + 1`) through `Σ.J` (OB-F); in a wider
  frame through the named block of the honest crossing row at `h_max − 1`, compared with the held
  block inside the source chain, which is not assumed to lie below the `h_max` carrier. -/

namespace Consensus.Goldilocks.KStore

variable {P : Params} {ACP : Type} {acp₀ : ACP}

/-- The blocks kept, at a cut `k ≤ i`, by the nodes of `Hon`. -/
def HonestKept (st : Fin P.n → Nat → KStore P ACP) (Hon : Set (Fin P.n)) (i : Nat) :
    Set (NodeBlock P ACP) :=
  {B | ∃ x ∈ Hon, ∃ k ≤ i, B ∈ (st x k).keptSet}

theorem mem_honestKept {st : Fin P.n → Nat → KStore P ACP} {Hon : Set (Fin P.n)} {i : Nat}
    {B : NodeBlock P ACP} : B ∈ HonestKept st Hon i ↔ ∃ x ∈ Hon, ∃ k ≤ i, B ∈ (st x k).keptSet :=
  Iff.rfl

/-- The honest stores up to the read cut `i`: reachable under the witnessed rules, with no two
blocks under one root across their `K`s (authenticated occurrence). -/
structure WitnessedRead (acp₀ : ACP) (st : Fin P.n → Nat → KStore P ACP) (Hon : Set (Fin P.n))
    (i : Nat) : Prop where
  reachable : ∀ x ∈ Hon, ∀ k ≤ i, WReachable acp₀ (st x k)
  noCollision : ∀ B ∈ HonestKept st Hon i, ∀ C ∈ HonestKept st Hon i, B.root = C.root → B = C

/-- `D` is a source of the height pair `(h, T)`: a block of the tree of a node honest at the read
cut `i`, at a cut `k ≤ i`, whose state has height `h` and entry `T`. -/
def IsHonestSourceW (st : Fin P.n → Nat → KStore P ACP) (Hon : Set (Fin P.n)) (i : Nat)
    (D : NodeBlock P ACP) (T h : Nat) : Prop :=
  ∃ x ∈ Hon, ∃ k ≤ i, D ∈ (st x k).tree ∧ ((st x k).σ D.root).Th = T ∧ ((st x k).σ D.root).h = h

theorem isHonestSourceW_iff {st : Fin P.n → Nat → KStore P ACP} {Hon : Set (Fin P.n)} {i : Nat}
    {D : NodeBlock P ACP} {T h : Nat} : IsHonestSourceW st Hon i D T h ↔
      ∃ x ∈ Hon, ∃ k ≤ i, D ∈ (st x k).tree ∧ ((st x k).σ D.root).Th = T ∧
        ((st x k).σ D.root).h = h := Iff.rfl

/-- Every row of `y`'s tree at the read cut `i` whose signer is honest at `i` has a source
satisfying `G` with the row's own height pair (the height provenance of the signing). -/
def HonestRowsSourcedW (st : Fin P.n → Nat → KStore P ACP) (Hon : Set (Fin P.n))
    (G : NodeBlock P ACP → Prop) (y : Fin P.n) (i : Nat) : Prop :=
  ∀ X ∈ (st y i).tree, ∀ a ∈ X.fgPayload, a.val ∈ Hon →
    ∃ D, G D ∧ IsHonestSourceW st Hon i D a.T a.h

theorem honestRowsSourcedW_iff {st : Fin P.n → Nat → KStore P ACP} {Hon : Set (Fin P.n)}
    {G : NodeBlock P ACP → Prop} {y : Fin P.n} {i : Nat} : HonestRowsSourcedW st Hon G y i ↔
      ∀ X ∈ (st y i).tree, ∀ a ∈ X.fgPayload, a.val ∈ Hon →
        ∃ D, G D ∧ IsHonestSourceW st Hon i D a.T a.h := Iff.rfl

variable {st : Fin P.n → Nat → KStore P ACP} {Hon : Set (Fin P.n)} {i : Nat}

theorem keptSet_sub_honestKept {x : Fin P.n} (hx : x ∈ Hon) {k : Nat} (hk : k ≤ i) :
    (st x k).keptSet ⊆ HonestKept st Hon i := fun _ hB => ⟨x, hx, k, hk, hB⟩

namespace WitnessedRead

variable (hw : WitnessedRead acp₀ st Hon i)
include hw

/-- The honest blocks form a coherent set. -/
theorem coherent : Coherent (HonestKept st Hon i) := by
  refine ⟨fun B hB C hC he => hw.noCollision B hB C hC he, fun B hB C hC hp => ?_⟩
  obtain ⟨x, hx, k, hk, hCK⟩ := hC
  have hR := hw.reachable x hx k hk
  rcases kept_parent_closed hR hCK with rfl | ⟨A, hA, hpA⟩
  · cases hp
  obtain rfl : A = B :=
    hw.noCollision A (keptSet_sub_honestKept hx hk hA) B hB (Option.some.inj (hpA.symm.trans hp))
  exact kept_slot_lt hR hA hCK hpA

/-- Ancestry among the honest blocks below a block of an honest `K` runs inside that `K`. -/
theorem anc_kept {x : Fin P.n} (hx : x ∈ Hon) {k : Nat} (hk : k ≤ i) {A C : NodeBlock P ACP}
    (h : Goldilocks.Anc (HonestKept st Hon i) A C) (hC : C ∈ (st x k).keptSet) :
    Goldilocks.Anc (st x k).keptSet A C := by
  have hR := hw.reachable x hx k hk
  induction h with
  | refl => exact .refl
  | @tail Y Z _ e ih =>
    rcases kept_parent_closed hR hC with rfl | ⟨W, hW, hWp⟩
    · exact absurd e.2.2 (by simp [Params.genesisBlock])
    obtain rfl : W = Y :=
      hw.noCollision W (keptSet_sub_honestKept hx hk hW) Y e.1
        (Option.some.inj (hWp.symm.trans e.2.2))
    exact (ih hW).tail ⟨hW, hC, e.2.2⟩

/-- Two honest stores have the same state at a root both keep. -/
theorem σ_agree {x x' : Fin P.n} (hx : x ∈ Hon) (hx' : x' ∈ Hon) {k k' : Nat} (hk : k ≤ i)
    (hk' : k' ≤ i) {B : NodeBlock P ACP} (hB : B ∈ (st x k).keptSet)
    (hB' : B ∈ (st x' k').keptSet) : (st x k).σ B.root = (st x' k').σ B.root :=
  sameRootσ_iff.1 (sameRootσ_of_sub_coherent _ _ (hw.reachable x hx k hk)
    (hw.reachable x' hx' k' hk') hw.noCollision (keptSet_sub_honestKept hx hk)
    (keptSet_sub_honestKept hx' hk')) B.root
    (Option.isSome_iff_exists.2 ⟨B, mem_keptSet.1 hB⟩)
    (Option.isSome_iff_exists.2 ⟨B, mem_keptSet.1 hB'⟩)

/-- **The named block of a source.** A source of `(h, T)` has below it, in its holder's `K`, the
block with root `T`, at height `h` and entering it. -/
theorem source_entry {D : NodeBlock P ACP} {T h : Nat} (hD : IsHonestSourceW st Hon i D T h) :
    ∃ x ∈ Hon, ∃ k ≤ i, ∃ E ∈ (st x k).keptSet, E.root = T ∧
      Goldilocks.Anc (st x k).keptSet E D ∧ ((st x k).σ E.root).h = h ∧
      ((st x k).σ E.root).Th = E.root := by
  obtain ⟨x, hx, k, hk, hDt, hDT, hDh⟩ := hD
  have hR := hw.reachable x hx k hk
  obtain ⟨E, hE, hEr, hED, hEh, hET⟩ := kept_entry hR (tree_sub_kept hR hDt)
  exact ⟨x, hx, k, hk, E, hE, hEr.trans hDT, hED, hEh.trans hDh, hET⟩

end WitnessedRead

/-- A quorum has an honest member. -/
private theorem honest_mem_of_quorum (hf : 2 * Honᶜ.ncard < P.n) {Q : Finset (Fin P.n)}
    (hQ : P.fg.q ≤ Q.card) : ∃ v ∈ Q, v ∈ Hon := by
  by_contra hno
  have hsub : (↑Q : Set (Fin P.n)) ⊆ Honᶜ := fun v hv hvH => hno ⟨v, hv, hvH⟩
  have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hc
  have hq : P.fg.q = (2 * P.n + 2) / 3 := rfl
  omega

variable (hw : WitnessedRead acp₀ st Hon i) (hf : 2 * Honᶜ.ncard < P.n) {y : Fin P.n}
  (hy : y ∈ Hon) {G : NodeBlock P ACP → Prop} (hsrc : HonestRowsSourcedW st Hon G y i)
include hw hf hy hsrc

/-- **Fact N: the named block of an honest crossing row.** Let `X` be a block of the tree of a
node `y` honest at the read cut, above height `h ≥ 1`. Below `X` lie its entry `E` at `h` and a
row `a` at height `h` signed by a node honest at the read cut, naming `E` or a timeout. The block
`N` that `a` names is in `y`'s `K` (the gate holds the witness), at height `h` and entering it,
and in `y`'s tree when it extends `y`'s `Σ.F`; a source `D` of `a`'s height pair satisfies `G` and
lies above `N`. `N` need not lie below `X`. -/
theorem named_block_of_crossing {X : NodeBlock P ACP} (hX : X ∈ (st y i).tree) {h : Nat}
    (h1 : 1 ≤ h) (hh : h < ((st y i).σ X.root).h) :
    ∃ E ∈ (st y i).tree, (st y i).Anc E X ∧ ((st y i).σ E.root).h = h ∧
      ((st y i).σ E.root).Th = E.root ∧
      ∃ Y ∈ (st y i).tree, (st y i).Anc Y X ∧ ∃ a ∈ Y.fgPayload, a.val ∈ Hon ∧ a.h = h ∧
        (a.T = E.root ∨ a.timeout = true) ∧
        ∃ N ∈ (st y i).keptSet, N.root = a.T ∧ ((st y i).σ N.root).h = h ∧
          ((st y i).σ N.root).Th = N.root ∧
          (Goldilocks.Anc (st y i).keptSet (st y i).F N → N ∈ (st y i).tree) ∧
          ∃ D, G D ∧ IsHonestSourceW st Hon i D a.T h ∧
            Goldilocks.Anc (HonestKept st Hon i) N D := by
  have hR := hw.reachable y hy i le_rfl
  obtain ⟨E, hE, hEX, hEh, hET, Q, hQ, hv⟩ :=
    kept_crossing_quorum hR (tree_sub_kept hR hX) h1 hh
  obtain ⟨hEt, hEXt⟩ := anc_tree_of_anc_kept hR hEX hX
  obtain ⟨v, hvQ, hvH⟩ := honest_mem_of_quorum hf hQ
  obtain ⟨Y, -, hYX, a, ha, rfl, hah, hcase⟩ := hv v hvQ
  obtain ⟨hYt, hYXt⟩ := anc_tree_of_anc_kept hR hYX hX
  obtain ⟨N, hN, hNr, hrow⟩ : ∃ N ∈ (st y i).keptSet, N.root = a.T ∧
      (a.T = E.root ∨ a.timeout = true) := by
    rcases hcase with he | ⟨ht, N, hN, hNr⟩
    · exact ⟨E, hE, he.symm, Or.inl he⟩
    · exact ⟨N, hN, hNr, Or.inr ht⟩
  obtain ⟨D, hD, hDs⟩ := hsrc Y hYt a ha hvH
  rw [hah] at hDs
  obtain ⟨x, hx, k, hk, E', hE', hE'r, hE'D, hE'h, hE'T⟩ := hw.source_entry hDs
  obtain rfl : E' = N := hw.noCollision E' (keptSet_sub_honestKept hx hk hE') N
    (keptSet_sub_honestKept hy le_rfl hN)
    (hE'r.trans hNr.symm)
  have hσ := hw.σ_agree hy hx le_rfl hk hN hE'
  refine ⟨E, hEt, hEXt, hEh, hET, Y, hYt, hYXt, a, ha, hvH, hah, hrow, E', hN, hNr,
    by rw [hσ, hE'h], by rw [hσ, hE'T], fun hF => kept_ext_F_sub_tree hR hF, D, hD, hDs,
    Anc.mono (keptSet_sub_honestKept hx hk) hE'D⟩

omit hf hsrc in
/-- The justification of `y`'s store is genesis when `h_j = 0` and otherwise has height `h_j` and
enters it; `h_j < h_max`. -/
theorem justified_facts :
    ((st y i).hj = 0 → (st y i).J = P.genesisBlock acp₀) ∧
      (1 ≤ (st y i).hj → ((st y i).σ (st y i).J.root).h = (st y i).hj ∧
        ((st y i).σ (st y i).J.root).Th = (st y i).J.root) ∧
      (st y i).hj < (st y i).hmax := by
  have hR := hw.reachable y hy i le_rfl
  have tc := treeCaches hR
  obtain ⟨Z, hZ, hZJ, hZj⟩ := tc.J_just
  have hZK := tree_sub_kept hR hZ
  have hJK := tree_sub_kept hR tc.J_mem
  refine ⟨fun h0 => ?_, fun h1 => ?_, ?_⟩
  · have hJr : (st y i).J.root = P.genesisRoot :=
      hZJ.symm.trans ((kept_chain_invariants hR hZK).2.2.1 (hZj.trans h0))
    exact hw.noCollision _ (keptSet_sub_honestKept hy le_rfl hJK) _
      (keptSet_sub_honestKept hy le_rfl (genesis_mem_keptSet hR)) hJr
  · obtain ⟨E, hE, hEr, -, hEh, hET⟩ := kept_J_entry hR hZK (hZj ▸ h1)
    obtain rfl : E = (st y i).J := Option.some.inj ((mem_keptSet.1 hE).symm.trans
      ((hEr.trans hZJ) ▸ mem_keptSet.1 hJK))
    exact ⟨hEh.trans hZj, hET⟩
  · exact lt_of_lt_of_le ((hZj ▸ (kept_chain_invariants hR hZK).2.1)) (tc.hmax_ge Z hZ)

omit hf hsrc in
/-- The state of a held block has height at least one. -/
private theorem one_le_height {B : NodeBlock P ACP} (hB : B ∈ (st y i).keptSet) :
    1 ≤ ((st y i).σ B.root).h :=
  (kept_chain_invariants (hw.reachable y hy i le_rfl) hB).1

omit hf hsrc in
/-- In a top frame (`h_max = h_j + 1`), `Σ.J` is viable: its height is `h_j` (or it is genesis, of
height `1 = h_max`). -/
theorem J_viable_of_top (htop : (st y i).hmax = (st y i).hj + 1) :
    (st y i).IsViable (st y i).J := by
  obtain ⟨-, hJh, -⟩ := justified_facts hw hy
  have hR := hw.reachable y hy i le_rfl
  have hJK := tree_sub_kept hR (treeCaches hR).J_mem
  by_cases h0 : (st y i).hj = 0
  · exact Or.inl (by have := one_le_height hw hy hJK; omega)
  · exact Or.inr ⟨by rw [(hJh (by omega)).1]; omega, Or.inr .refl⟩

/-- **A source above `Σ.J`.** With `h_j ≥ 1`, the justification quorum of `y`'s store is a quorum
of target votes for `Σ.J` (`kept_justification_quorum`); one is signed by a node honest at the
read cut, and its source satisfies `G` and lies above `Σ.J`. -/
theorem J_below_source (hj : 1 ≤ (st y i).hj) :
    ∃ D, G D ∧ Goldilocks.Anc (HonestKept st Hon i) (st y i).J D := by
  have hR := hw.reachable y hy i le_rfl
  have tc := treeCaches hR
  obtain ⟨Z, hZ, hZJ, hZj⟩ := tc.J_just
  obtain ⟨Q, hQ, hv⟩ := kept_justification_quorum hR (tree_sub_kept hR hZ) (by omega)
  obtain ⟨v, hvQ, hvH⟩ := honest_mem_of_quorum hf hQ
  obtain ⟨Y, -, hYZ, a, ha, rfl, hah, haT, -⟩ := hv v hvQ
  obtain ⟨hYt, -⟩ := anc_tree_of_anc_kept hR hYZ hZ
  obtain ⟨D, hD, hDs⟩ := hsrc Y hYt a ha hvH
  obtain ⟨x, hx, k, hk, E, hE, hEr, hED, -, -⟩ := hw.source_entry hDs
  obtain rfl : E = (st y i).J := hw.noCollision E (keptSet_sub_honestKept hx hk hE) _
    (keptSet_sub_honestKept hy le_rfl (tree_sub_kept hR tc.J_mem)) (hEr.trans (haT.trans hZJ))
  exact ⟨D, hD, Anc.mono (keptSet_sub_honestKept hx hk) hED⟩

/-- **OB-F under the witnessed rules.** A block compatible with every source is compatible with
`Σ.J`: the justification quorum is a quorum of target votes for `Σ.J`
(`kept_justification_quorum`), one of them signed by a node honest at the read cut, whose source
lies above `Σ.J`. -/
theorem J_compatible_of_rows {B : NodeBlock P ACP}
    (hGB : ∀ D, G D → Compatible (HonestKept st Hon i) D B) (hB : B ∈ HonestKept st Hon i) :
    Compatible (HonestKept st Hon i) (st y i).J B := by
  by_cases h0 : (st y i).hj = 0
  · rw [(justified_facts hw hy).1 h0]
    obtain ⟨x, hx, k, hk, hBK⟩ := hB
    exact Or.inl (Anc.mono (keptSet_sub_honestKept hx hk)
      (genesis_anc_kept (hw.reachable x hx k hk) hBK))
  obtain ⟨D, hD, hJD⟩ := J_below_source hw hf hy hsrc (by omega)
  rcases hGB D hD with hDB | hBD
  · exact Or.inl (hJD.trans hDB)
  · exact Anc.total hw.coherent hJD hBD

/-- **(VA) under the witnessed rules.** A held block of `y`'s frame compatible with every source
is at or below `Σ.F` or in the viable tree. The sources need not be pairwise compatible. -/
theorem held_candidate_of_rows {B : NodeBlock P ACP}
    (hGB : ∀ D, G D → Compatible (HonestKept st Hon i) D B)
    (hBt : B ∈ (st y i).toFrame.tree) :
    (st y i).toFrame.Anc B (st y i).toFrame.F ∨
      B ∈ (st y i).toFrame.viableTree (st y i).toFrame.tree := by
  have hR := hw.reachable y hy i le_rfl
  have tc := treeCaches hR
  obtain ⟨hBT, hFB⟩ := hBt
  have hBK := tree_sub_kept hR hBT
  have hBU := keptSet_sub_honestKept hy le_rfl hBK
  obtain ⟨hJg, hJh, hjm⟩ := justified_facts hw hy
  have hJK := tree_sub_kept hR tc.J_mem
  -- a viable held descendant of `B`
  have hW : ∃ W ∈ (st y i).tree, (st y i).Anc B W ∧ (st y i).IsViable W := by
    by_cases hv : (st y i).IsViable B
    · exact ⟨B, hBT, .refl, hv⟩
    have hBm := tc.hmax_ge B hBT
    by_cases htop : (st y i).hmax = (st y i).hj + 1
    · -- top frame: through `Σ.J`
      have hJ1 : (st y i).hj ≤ ((st y i).σ (st y i).J.root).h := by
        by_cases h0 : (st y i).hj = 0
        · omega
        · exact ((hJh (by omega)).1).ge
      rcases J_compatible_of_rows hw hf hy hsrc hGB hBU with hJB | hBJ
      · obtain ⟨-, hJBt⟩ := anc_tree_of_anc_kept hR (hw.anc_kept hy le_rfl hJB hBK) hBT
        have := (kept_anc_height hR (hw.anc_kept hy le_rfl hJB hBK)).1
        exact absurd (by
          by_cases hh : (st y i).hmax ≤ ((st y i).σ B.root).h
          · exact Or.inl hh
          · exact Or.inr ⟨by omega, Or.inr hJBt⟩) hv
      · obtain ⟨-, hBJt⟩ := anc_tree_of_anc_kept hR (hw.anc_kept hy le_rfl hBJ hJK) tc.J_mem
        exact ⟨_, tc.J_mem, hBJt, J_viable_of_top hw hy htop⟩
    · -- wider frame: through the named block of the honest crossing row at `h_max − 1`
      have hgap : (st y i).hj + 1 < (st y i).hmax := by omega
      have hBlow : ((st y i).σ B.root).h + 1 < (st y i).hmax := by
        by_contra hn
        exact hv (by
          by_cases hh : (st y i).hmax ≤ ((st y i).σ B.root).h
          · exact Or.inl hh
          · exact Or.inr ⟨by omega, Or.inl hgap⟩)
      obtain ⟨X, hX, hXh⟩ := tc.hmax_eq
      obtain ⟨-, -, -, -, -, -, -, -, a, -, -, hah, -, N, hN, -, hNh, -, hNt, D, hD, -, hND⟩ :=
        named_block_of_crossing hw hf hy hsrc hX (h := (st y i).hmax - 1) (by omega) (by omega)
      have not_below : ¬ Goldilocks.Anc (HonestKept st Hon i) N B := fun hNB => by
        have := (kept_anc_height hR (hw.anc_kept hy le_rfl hNB hBK)).1
        omega
      have hBN : Goldilocks.Anc (HonestKept st Hon i) B N := by
        rcases hGB D hD with hDB | hBD
        · exact absurd (hND.trans hDB) not_below
        · exact (Anc.total hw.coherent hND hBD).resolve_left not_below
      have hBNK := hw.anc_kept hy le_rfl hBN hN
      have hNT : N ∈ (st y i).tree :=
        hNt ((Anc.mono (tree_sub_kept hR) hFB).trans hBNK)
      refine ⟨N, hNT, (anc_tree_of_anc_kept hR hBNK hNT).2, Or.inr ⟨by omega, Or.inl hgap⟩⟩
  obtain ⟨W, hWs, hBW, hWv⟩ := hW
  exact Or.inr ⟨⟨hBT, hFB⟩, Anc.restrict .refl hFB, W, ⟨hWs, hFB.trans hBW⟩,
    ⟨hWs, hFB.trans hBW, hWv⟩, Anc.restrict hFB hBW⟩

end Consensus.Goldilocks.KStore

end
