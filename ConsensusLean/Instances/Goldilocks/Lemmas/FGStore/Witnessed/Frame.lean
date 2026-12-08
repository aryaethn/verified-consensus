module
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Geometry
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Relay
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
public import Mathlib.Data.Set.Card

public section

/-! # Witnessed timeout: the outage frame argument

The frame facts of the outage proof under the witnessed rules, for the stores of the nodes of `Hon`
at cuts up to `m` and a run-wide coherent universe `U` of honest blocks (`WitnessedRead`, the
premise a run keeping `K` in its trace must supply). The read is at a cut `i ≤ m` of a node
`y ∈ Hon`, with the fault bound `2 |Honᶜ| < n` counted on the same `Hon`: in the outage proof
`Hon = H(t)` for a reader at time `t`, and `H(time i)` for the store after a call at cut `i`
(so `m = i + 1` there).

An honest row carries its signing record (`HonestRowsSourcedW`, `RowSource`): its signer held a
source `D` at a cut `≤ m`, and the row's height pair is the height and entry of `D`'s state. Under
the witnessed rules a timeout at a chain's height counts for progress whatever block it names, so
the rows that let a chain cross height `h` need not name the chain's own entry; what replaces the
entry is the row's *named block*:

* **Fact N** (`named_block_of_crossing`): a block `X` of `y`'s tree above height `h ≥ 1` has a row
  at height `h` below it signed by a node of `Hon`, naming the entry of `X` at `h` or (a timeout) a
  block `N` of `y`'s `K` at height `h` (the gate), with a source `D` above `N`; `N` is in `y`'s
  tree when it extends `y`'s `Σ.F`. `N` need not lie below `X`.
* **OB-F** (`J_compatible_of_rows`, `caches_compatible_of_rows`): a block of `U` compatible with
  every source is compatible with `Σ.J` and `Σ.F` in `U` (target rows of the justification
  quorum; genesis ancestry when `h_j = 0`). The block need only be held while honest at some time;
  it need not be kept by the stores read here.
* **(VA)** (`held_candidate_of_rows`, `held_candidate_of_rows_below`): a held block of the frame
  compatible in `U` with every source is a viable-ancestor candidate. In a top frame
  (`h_max = h_j + 1`) through `Σ.J` (OB-F, `J_viable_of_top`); in a wider frame through the named
  block of the honest crossing row at `h_max − 1`, compared with the held block inside the source
  chain, which is not assumed to lie below the `h_max` carrier. -/

namespace Consensus.Goldilocks.KStore

variable {P : Params} {ACP : Type} {acp₀ : ACP}

/-- The blocks kept, at a cut `k ≤ m`, by the nodes of `Hon`: their `K`s, off-frame and nested
dependency blocks included. -/
def HonestKept (st : Fin P.n → Nat → KStore P ACP) (Hon : Set (Fin P.n)) (m : Nat) :
    Set (NodeBlock P ACP) :=
  {B | ∃ x ∈ Hon, ∃ k ≤ m, B ∈ (st x k).keptSet}

theorem mem_honestKept {st : Fin P.n → Nat → KStore P ACP} {Hon : Set (Fin P.n)} {m : Nat}
    {B : NodeBlock P ACP} : B ∈ HonestKept st Hon m ↔ ∃ x ∈ Hon, ∃ k ≤ m, B ∈ (st x k).keptSet :=
  Iff.rfl

/-- **The read premise.** The stores of the nodes of `Hon` at cuts `k ≤ m`, and a run-wide
universe `U` of honest blocks built from trees (in the outage proof `tr.HonestBlocksAt H`: every
block held in a tree by a node while honest, at any time):

* each store is reachable under the witnessed rules, and its tree lies in `U` (tree membership:
  `U` is defined from trees, so this is an inclusion, not an occurrence fact);
* `U` is coherent and extends genesis (as `honestBlocksAt_coherent`, `honestAt_genesis_anc`);
* **`occurrence`, the bridge a witnessed run must prove**: no two distinct blocks of `U` and of the
  honest `K`s share a root. Keyed local maps give this within one store only; across stores, and
  for the blocks of `K` outside every tree (witnesses kept off `Σ.F`, nested dependencies), it is
  the authenticated occurrence of every kept block in the run (the handler projection, a
  digest-valid genesis, and no digest collision over every block a node keeps). When every `K`
  equals its tree it is the injectivity of `U`. -/
structure WitnessedRead (acp₀ : ACP) (st : Fin P.n → Nat → KStore P ACP) (Hon : Set (Fin P.n))
    (m : Nat) (U : Set (NodeBlock P ACP)) : Prop where
  reachable : ∀ x ∈ Hon, ∀ k ≤ m, WReachable acp₀ (st x k)
  tree_sub : ∀ x ∈ Hon, ∀ k ≤ m, (st x k).tree ⊆ U
  coherent : Coherent U
  rooted : ∀ B ∈ U, Goldilocks.Anc U (P.genesisBlock acp₀) B
  occurrence : ∀ B ∈ U ∪ HonestKept st Hon m, ∀ C ∈ U ∪ HonestKept st Hon m,
    B.root = C.root → B = C

/-- **The signing record of a row** (`createAtt_some`): its signer `a.val`, at a cut `k ≤ m`, held
the source `D` in its tree, and `a`'s height pair is the height and entry of `D`'s state there. -/
def RowSource (st : Fin P.n → Nat → KStore P ACP) (m : Nat) (D : NodeBlock P ACP)
    (a : FG.Att P.n) : Prop :=
  ∃ k ≤ m, D ∈ (st a.val k).tree ∧ ((st a.val k).σ D.root).Th = a.T ∧
    ((st a.val k).σ D.root).h = a.h

theorem rowSource_iff {st : Fin P.n → Nat → KStore P ACP} {m : Nat} {D : NodeBlock P ACP}
    {a : FG.Att P.n} : RowSource st m D a ↔ ∃ k ≤ m, D ∈ (st a.val k).tree ∧
      ((st a.val k).σ D.root).Th = a.T ∧ ((st a.val k).σ D.root).h = a.h := Iff.rfl

/-- Every row of `y`'s tree at cut `i` whose signer is in `Hon` has a signing record (`RowSource`,
cut `≤ m`) whose source satisfies `G`. In the outage proof, `Hon = H(t)` at the read time `t`
(`H(time i)` for the store after a call at cut `i`), and the record is `rows_sourced_by` with the
height field of `createAtt_some`. -/
def HonestRowsSourcedW (st : Fin P.n → Nat → KStore P ACP) (Hon : Set (Fin P.n)) (m : Nat)
    (G : NodeBlock P ACP → Prop) (y : Fin P.n) (i : Nat) : Prop :=
  ∀ X ∈ (st y i).tree, ∀ a ∈ X.fgPayload, a.val ∈ Hon → ∃ D, G D ∧ RowSource st m D a

theorem honestRowsSourcedW_iff {st : Fin P.n → Nat → KStore P ACP} {Hon : Set (Fin P.n)}
    {m : Nat} {G : NodeBlock P ACP → Prop} {y : Fin P.n} {i : Nat} :
    HonestRowsSourcedW st Hon m G y i ↔ ∀ X ∈ (st y i).tree, ∀ a ∈ X.fgPayload, a.val ∈ Hon →
      ∃ D, G D ∧ RowSource st m D a := Iff.rfl

variable {st : Fin P.n → Nat → KStore P ACP} {Hon : Set (Fin P.n)} {m : Nat}
  {U : Set (NodeBlock P ACP)}

theorem kept_mem_union {x : Fin P.n} (hx : x ∈ Hon) {k : Nat} (hk : k ≤ m) {B : NodeBlock P ACP}
    (hB : B ∈ (st x k).keptSet) : B ∈ U ∪ HonestKept st Hon m := Or.inr ⟨x, hx, k, hk, hB⟩

namespace WitnessedRead

variable (hw : WitnessedRead acp₀ st Hon m U)
include hw

/-- Ancestry in `U` below a block of an honest `K` runs inside that `K`. -/
theorem anc_kept {x : Fin P.n} (hx : x ∈ Hon) {k : Nat} (hk : k ≤ m) {A C : NodeBlock P ACP}
    (h : Goldilocks.Anc U A C) (hC : C ∈ (st x k).keptSet) :
    Goldilocks.Anc (st x k).keptSet A C := by
  have hR := hw.reachable x hx k hk
  induction h with
  | refl => exact .refl
  | @tail Y Z _ e ih =>
    rcases kept_parent_closed hR hC with rfl | ⟨W, hW, hWp⟩
    · exact absurd e.2.2 (by simp [Params.genesisBlock])
    obtain rfl : W = Y := hw.occurrence W (kept_mem_union hx hk hW) Y (Or.inl e.1)
      (Option.some.inj (hWp.symm.trans e.2.2))
    exact (ih hW).tail ⟨hW, hC, e.2.2⟩

/-- Two honest stores have the same state at a root both keep. -/
theorem σ_agree {x x' : Fin P.n} (hx : x ∈ Hon) (hx' : x' ∈ Hon) {k k' : Nat} (hk : k ≤ m)
    (hk' : k' ≤ m) {B : NodeBlock P ACP} (hB : B ∈ (st x k).keptSet)
    (hB' : B ∈ (st x' k').keptSet) : (st x k).σ B.root = (st x' k').σ B.root :=
  sameRootσ_iff.1 (sameRootσ_of_sub_coherent _ _ (hw.reachable x hx k hk)
    (hw.reachable x' hx' k' hk') hw.occurrence (fun _ h => kept_mem_union hx hk h)
    (fun _ h => kept_mem_union hx' hk' h)) B.root
    (Option.isSome_iff_exists.2 ⟨B, mem_keptSet.1 hB⟩)
    (Option.isSome_iff_exists.2 ⟨B, mem_keptSet.1 hB'⟩)

/-- **The named block of a row's source.** The signer's tree holds, below the source, the block
with root `a.T`, at height `a.h` and entering it (`kept_entry`: the height of the signing entry is
the actual source's height); it lies below the source in `U`. -/
theorem source_entry {D : NodeBlock P ACP} {a : FG.Att P.n} (hav : a.val ∈ Hon)
    (hD : RowSource st m D a) :
    ∃ x ∈ Hon, ∃ k ≤ m, ∃ E ∈ (st x k).tree, E.root = a.T ∧ Goldilocks.Anc U E D ∧
      ((st x k).σ E.root).h = a.h ∧ ((st x k).σ E.root).Th = E.root := by
  obtain ⟨k, hk, hDt, hDT, hDh⟩ := hD
  have hR := hw.reachable a.val hav k hk
  obtain ⟨E, -, hEr, hED, hEh, hET⟩ := kept_entry hR (tree_sub_kept hR hDt)
  obtain ⟨hEt, hEDt⟩ := anc_tree_of_anc_kept hR hED hDt
  exact ⟨a.val, hav, k, hk, E, hEt, hEr.trans hDT, Anc.mono (hw.tree_sub a.val hav k hk) hEDt,
    hEh.trans hDh, hET⟩

end WitnessedRead

/-- A block below a block compatible with `C` is compatible with `C`. -/
private theorem compatible_of_anc_right (hU : Coherent U) {B B' C : NodeBlock P ACP}
    (hBB' : Goldilocks.Anc U B B') (h : Compatible U C B') : Compatible U C B := by
  rcases h with h | h
  · exact Anc.total hU h hBB'
  · exact Or.inr (hBB'.trans h)

/-- A block below a block compatible with `B` is compatible with `B`. -/
private theorem compatible_of_anc_left (hU : Coherent U) {A A' B : NodeBlock P ACP}
    (hAA' : Goldilocks.Anc U A A') (h : Compatible U A' B) : Compatible U A B := by
  rcases h with h | h
  · exact Or.inl (hAA'.trans h)
  · exact Anc.total hU hAA' h

/-- A quorum has an honest member. -/
private theorem honest_mem_of_quorum (hf : 2 * Honᶜ.ncard < P.n) {Q : Finset (Fin P.n)}
    (hQ : P.fg.q ≤ Q.card) : ∃ v ∈ Q, v ∈ Hon := by
  by_contra hno
  have hsub : (↑Q : Set (Fin P.n)) ⊆ Honᶜ := fun v hv hvH => hno ⟨v, hv, hvH⟩
  have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hc
  have hq : P.fg.q = (2 * P.n + 2) / 3 := rfl
  omega

variable (hw : WitnessedRead acp₀ st Hon m U) (hf : 2 * Honᶜ.ncard < P.n) {y : Fin P.n}
  (hy : y ∈ Hon) {i : Nat} (hi : i ≤ m) {G : NodeBlock P ACP → Prop}
  (hsrc : HonestRowsSourcedW st Hon m G y i)
include hw hf hy hi hsrc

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
          ∃ D, G D ∧ RowSource st m D a ∧
            Goldilocks.Anc (U) N D := by
  have hR := hw.reachable y hy i hi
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
  obtain ⟨x, hx, k, hk, E', hE', hE'r, hE'D, hE'h, hE'T⟩ := hw.source_entry hvH hDs
  obtain rfl : E' = N := hw.occurrence E' (Or.inl (hw.tree_sub x hx k hk hE')) N
    (kept_mem_union hy hi hN)
    (hE'r.trans hNr.symm)
  have hσ := hw.σ_agree hy hx hi hk hN (tree_sub_kept (hw.reachable x hx k hk) hE')
  refine ⟨E, hEt, hEXt, hEh, hET, Y, hYt, hYXt, a, ha, hvH, hah, hrow, E', hN, hNr,
    by rw [hσ, hE'h, hah], by rw [hσ, hE'T], fun hF => kept_ext_F_sub_tree hR hF, D, hD, hDs,
    hE'D⟩

omit hf hsrc in
/-- The justification of `y`'s store is genesis when `h_j = 0` and otherwise has height `h_j` and
enters it; `h_j < h_max`. -/
theorem justified_facts :
    ((st y i).hj = 0 → (st y i).J = P.genesisBlock acp₀) ∧
      (1 ≤ (st y i).hj → ((st y i).σ (st y i).J.root).h = (st y i).hj ∧
        ((st y i).σ (st y i).J.root).Th = (st y i).J.root) ∧
      (st y i).hj < (st y i).hmax := by
  have hR := hw.reachable y hy i hi
  have tc := treeCaches hR
  obtain ⟨Z, hZ, hZJ, hZj⟩ := tc.J_just
  have hZK := tree_sub_kept hR hZ
  have hJK := tree_sub_kept hR tc.J_mem
  refine ⟨fun h0 => ?_, fun h1 => ?_, ?_⟩
  · have hJr : (st y i).J.root = P.genesisRoot :=
      hZJ.symm.trans ((kept_chain_invariants hR hZK).2.2.1 (hZj.trans h0))
    exact Option.some.inj ((mem_keptSet.1 hJK).symm.trans
      (by rw [hJr]; exact mem_keptSet.1 (genesis_mem_keptSet hR)))
  · obtain ⟨E, hE, hEr, -, hEh, hET⟩ := kept_J_entry hR hZK (hZj ▸ h1)
    obtain rfl : E = (st y i).J := Option.some.inj ((mem_keptSet.1 hE).symm.trans
      ((hEr.trans hZJ) ▸ mem_keptSet.1 hJK))
    exact ⟨hEh.trans hZj, hET⟩
  · exact lt_of_lt_of_le ((hZj ▸ (kept_chain_invariants hR hZK).2.1)) (tc.hmax_ge Z hZ)

omit hf hsrc in
/-- The state of a held block has height at least one. -/
private theorem one_le_height {B : NodeBlock P ACP} (hB : B ∈ (st y i).keptSet) :
    1 ≤ ((st y i).σ B.root).h :=
  (kept_chain_invariants (hw.reachable y hy i hi) hB).1

omit hf hsrc in
/-- In a top frame (`h_max = h_j + 1`), `Σ.J` is viable: its height is `h_j` (or it is genesis, of
height `1 = h_max`). -/
theorem J_viable_of_top (htop : (st y i).hmax = (st y i).hj + 1) :
    (st y i).IsViable (st y i).J := by
  obtain ⟨-, hJh, -⟩ := justified_facts hw hy hi
  have hR := hw.reachable y hy i hi
  have hJK := tree_sub_kept hR (treeCaches hR).J_mem
  by_cases h0 : (st y i).hj = 0
  · exact Or.inl (by have := one_le_height hw hy hi hJK; omega)
  · exact Or.inr ⟨by rw [(hJh (by omega)).1]; omega, Or.inr .refl⟩

/-- **A source above `Σ.J`.** With `h_j ≥ 1`, the justification quorum of `y`'s store is a quorum
of target votes for `Σ.J` (`kept_justification_quorum`); one is signed by a node honest at the
read cut, and its source satisfies `G` and lies above `Σ.J`. -/
theorem J_below_source (hj : 1 ≤ (st y i).hj) :
    ∃ D, G D ∧ Goldilocks.Anc (U) (st y i).J D := by
  have hR := hw.reachable y hy i hi
  have tc := treeCaches hR
  obtain ⟨Z, hZ, hZJ, hZj⟩ := tc.J_just
  obtain ⟨Q, hQ, hv⟩ := kept_justification_quorum hR (tree_sub_kept hR hZ) (by omega)
  obtain ⟨v, hvQ, hvH⟩ := honest_mem_of_quorum hf hQ
  obtain ⟨Y, -, hYZ, a, ha, rfl, hah, haT, -⟩ := hv v hvQ
  obtain ⟨hYt, -⟩ := anc_tree_of_anc_kept hR hYZ hZ
  obtain ⟨D, hD, hDs⟩ := hsrc Y hYt a ha hvH
  obtain ⟨x, hx, k, hk, E, hE, hEr, hED, -, -⟩ := hw.source_entry hvH hDs
  obtain rfl : E = (st y i).J := hw.coherent.1 (hw.tree_sub x hx k hk hE)
    (hw.tree_sub y hy i hi tc.J_mem) (hEr.trans (haT.trans hZJ))
  exact ⟨D, hD, hED⟩

/-- **OB-F under the witnessed rules.** A block compatible with every source is compatible with
`Σ.J`: the justification quorum is a quorum of target votes for `Σ.J`
(`kept_justification_quorum`), one of them signed by a node honest at the read cut, whose source
lies above `Σ.J`. -/
theorem J_compatible_of_rows {B : NodeBlock P ACP}
    (hGB : ∀ D, G D → Compatible (U) D B) (hB : B ∈ U) :
    Compatible (U) (st y i).J B := by
  by_cases h0 : (st y i).hj = 0
  · rw [(justified_facts hw hy hi).1 h0]
    exact Or.inl (hw.rooted B hB)
  obtain ⟨D, hD, hJD⟩ := J_below_source hw hf hy hi hsrc (by omega)
  rcases hGB D hD with hDB | hBD
  · exact Or.inl (hJD.trans hDB)
  · exact Anc.total hw.coherent hJD hBD

/-- **OB-F for both caches.** A block of `U` compatible with every source is compatible with `Σ.F`
and `Σ.J` (`Σ.F ⪯ Σ.J` lifted to `U`). -/
theorem caches_compatible_of_rows {B : NodeBlock P ACP}
    (hGB : ∀ D, G D → Compatible U D B) (hB : B ∈ U) :
    Compatible U (st y i).F B ∧ Compatible U (st y i).J B := by
  have hR := hw.reachable y hy i hi
  have hJ := J_compatible_of_rows hw hf hy hi hsrc hGB hB
  have hFJ : Goldilocks.Anc U (st y i).F (st y i).J :=
    Anc.mono (hw.tree_sub y hy i hi) (treeCaches hR).F_J
  exact ⟨compatible_of_anc_left hw.coherent hFJ hJ, hJ⟩

/-- **(VA) under the witnessed rules.** A held block of `y`'s frame compatible with every source
is at or below `Σ.F` or in the viable tree. The sources need not be pairwise compatible. -/
theorem held_candidate_of_rows {B : NodeBlock P ACP}
    (hGB : ∀ D, G D → Compatible (U) D B)
    (hBt : B ∈ (st y i).toFrame.tree) :
    (st y i).toFrame.Anc B (st y i).toFrame.F ∨
      B ∈ (st y i).toFrame.viableTree (st y i).toFrame.tree := by
  have hR := hw.reachable y hy i hi
  have tc := treeCaches hR
  obtain ⟨hBT, hFB⟩ := hBt
  have hBK := tree_sub_kept hR hBT
  have hBU := hw.tree_sub y hy i hi hBT
  obtain ⟨hJg, hJh, hjm⟩ := justified_facts hw hy hi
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
      rcases J_compatible_of_rows hw hf hy hi hsrc hGB hBU with hJB | hBJ
      · obtain ⟨-, hJBt⟩ := anc_tree_of_anc_kept hR (hw.anc_kept hy hi hJB hBK) hBT
        have := (kept_anc_height hR (hw.anc_kept hy hi hJB hBK)).1
        exact absurd (by
          by_cases hh : (st y i).hmax ≤ ((st y i).σ B.root).h
          · exact Or.inl hh
          · exact Or.inr ⟨by omega, Or.inr hJBt⟩) hv
      · obtain ⟨-, hBJt⟩ := anc_tree_of_anc_kept hR (hw.anc_kept hy hi hBJ hJK) tc.J_mem
        exact ⟨_, tc.J_mem, hBJt, J_viable_of_top hw hy hi htop⟩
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
        named_block_of_crossing hw hf hy hi hsrc hX (h := (st y i).hmax - 1) (by omega) (by omega)
      have not_below : ¬ Goldilocks.Anc (U) N B := fun hNB => by
        have := (kept_anc_height hR (hw.anc_kept hy hi hNB hBK)).1
        omega
      have hBN : Goldilocks.Anc (U) B N := by
        rcases hGB D hD with hDB | hBD
        · exact absurd (hND.trans hDB) not_below
        · exact (Anc.total hw.coherent hND hBD).resolve_left not_below
      have hBNK := hw.anc_kept hy hi hBN hN
      have hNT : N ∈ (st y i).tree :=
        hNt ((Anc.mono (tree_sub_kept hR) hFB).trans hBNK)
      refine ⟨N, hNT, (anc_tree_of_anc_kept hR hBNK hNT).2, Or.inr ⟨by omega, Or.inl hgap⟩⟩
  obtain ⟨W, hWs, hBW, hWv⟩ := hW
  exact Or.inr ⟨⟨hBT, hFB⟩, Anc.restrict .refl hFB, W, ⟨hWs, hFB.trans hBW⟩,
    ⟨hWs, hFB.trans hBW, hWv⟩, Anc.restrict hFB hBW⟩

/-- **(VA) below a protected block** (the reader's wrapper): a held block of `y`'s frame below a
block `Pr` compatible with every source is at or below `Σ.F` or in the viable tree. -/
theorem held_candidate_of_rows_below {Pr B : NodeBlock P ACP}
    (hGP : ∀ D, G D → Compatible U D Pr) (hBP : Goldilocks.Anc U B Pr)
    (hBt : B ∈ (st y i).toFrame.tree) :
    (st y i).toFrame.Anc B (st y i).toFrame.F ∨
      B ∈ (st y i).toFrame.viableTree (st y i).toFrame.tree :=
  held_candidate_of_rows hw hf hy hi hsrc
    (fun D hD => compatible_of_anc_right hw.coherent hBP (hGP D hD)) hBt

end Consensus.Goldilocks.KStore

end
