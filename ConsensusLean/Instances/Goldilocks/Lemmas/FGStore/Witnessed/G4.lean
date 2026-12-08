module
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree

public section

/-! # Witnessed timeout: G4 in the frozen vote domain

At a restored vote by `y`, G4 asks that the protected block `Pr` be viable *in the vote's frozen
domain* (the walk reads only the blocks that are frozen at the vote), not only in `y`'s tree (not
through the whole-tree (VA), nor through G3′, which fails under the witnessed rule). The frozen
domain is abstracted by what the outage proof uses of it (`FrozenDomain`): a set of blocks of
`y`'s frame, closed downward inside the frame, that holds every *supported head* above `Σ.F` (the
head of a vote of slot `≤ q` by a node honest at its cast, which `y` has accepted by the vote:
`honest_head_accepted_after_at`). The honest rows of `y`'s tree carry signing records whose
sources satisfy `SupportedSource` (the cast-specific `rows_supported_at`): compatible in the
run-wide universe `U` with `Pr` and below a supported head. `Pr` need only be in `U`.

Under the witnessed rule the crossing rows need not name the carrier's entries, so the floor entry
of the `h_max` carrier is replaced by the named block `N` of the honest crossing row at `h_max − 1`
(fact N, `named_block_of_crossing`). The three cases:

* **Lo** (`Σ.J ⪯ Pr`, `viable_in_frozen_of_lo`): the supported head above `Pr`, unless it is below
  the floor `h_max − 1`; then `N` is above `Pr` (it is higher than `Pr` and below a source
  compatible with `Pr`), and the supported head above `N`'s source is frozen, above `Pr` and at
  height `≥ h_max − 1`.
* **Hi, top frame** (`Pr ≺ Σ.J`, `h_max = h_j + 1`, `viable_in_frozen_of_hi_top`): the supported
  head above the source of an honest target vote for `Σ.J`, at height `≥ h_j` above `Σ.J`.
* **Hi, wider frame** (`Pr ≺ Σ.J`, `h_j + 1 < h_max`, `viable_in_frozen_of_hi_wide`): `N` is at
  height `h_max − 1 > h_j ≥` the height of `Pr`, so `N` is above `Pr`, and the supported head
  above its source is frozen, above `Pr` and at height `≥ h_max − 1`.

The Hi cases need no supported head above `Pr`. Not covered here (they read the AC, outside this
standalone model): that the AC's frozen vote domain and the vote heads give a `FrozenDomain` and
`SupportedSource` rows at a restored vote under the witnessed store (receiver service, which needs
the `K` relay theorem), and the majority (batch) walk that turns viability in the frozen domain
into a vote extending `Pr`, now also in the Hi case (`S5Step`: `vote_extends_of_batch_at`,
`faults_lt_voters`, the holders count for `q = r`). -/

namespace Consensus.Goldilocks.KStore

variable {P : Params} {ACP : Type} {acp₀ : ACP}
  {st : Fin P.n → Nat → KStore P ACP} {Hon : Set (Fin P.n)}

/-- The sources of the restored votes at a cast of slot `q + 1` (the cast-specific
`rows_supported_at`): compatible in `U` with the protected block `Pr` and below a supported head,
a block of `Hd` (in the outage proof, the heads of the votes of slot `≤ q` by nodes honest at their
cast). -/
def SupportedSource (U : Set (NodeBlock P ACP)) (Pr : NodeBlock P ACP) (Hd : Set (NodeBlock P ACP))
    (Ds : NodeBlock P ACP) : Prop :=
  Compatible U Ds Pr ∧ ∃ W ∈ Hd, Goldilocks.Anc U Ds W

theorem supportedSource_iff {U : Set (NodeBlock P ACP)} {Pr : NodeBlock P ACP}
    {Hd : Set (NodeBlock P ACP)} {Ds : NodeBlock P ACP} : SupportedSource U Pr Hd Ds ↔
      Compatible U Ds Pr ∧ ∃ W ∈ Hd, Goldilocks.Anc U Ds W := Iff.rfl

/-- The frozen domain `Fz` of a vote by `y` read at cut `i`: blocks of `y`'s frame, closed
downward inside the frame, holding every supported head (`Hd`) above `Σ.F`. -/
structure FrozenDomain (st : Fin P.n → Nat → KStore P ACP) (U : Set (NodeBlock P ACP))
    (y : Fin P.n) (i : Nat) (Hd Fz : Set (NodeBlock P ACP)) : Prop where
  sub : Fz ⊆ (st y i).toFrame.tree
  down : ∀ W ∈ Fz, ∀ B ∈ (st y i).toFrame.tree, (st y i).Anc B W → B ∈ Fz
  heads : ∀ W ∈ Hd, Goldilocks.Anc U (st y i).F W → W ∈ Fz

variable {m : Nat} {U : Set (NodeBlock P ACP)} (hw : WitnessedRead acp₀ st Hon m U) {y : Fin P.n}
  (hy : y ∈ Hon) {i : Nat} (hi : i ≤ m) {Pr : NodeBlock P ACP} {Hd Fz : Set (NodeBlock P ACP)}
  (hFz : FrozenDomain st U y i Hd Fz) (hFP : Goldilocks.Anc U (st y i).F Pr)
include hw hy hi hFz hFP

/-- A frozen viable block above `Pr` puts `Pr` in the viable tree of the frozen domain. -/
private theorem mem_viableTree_of_frozen {W : NodeBlock P ACP} (hW : W ∈ Fz)
    (hPW : Goldilocks.Anc (U) Pr W) (hv : (st y i).IsViable W) :
    Pr ∈ (st y i).toFrame.viableTree Fz := by
  have hR := hw.reachable y hy i hi
  obtain ⟨hWT, hFW⟩ := hFz.sub hW
  have hWK := tree_sub_kept hR hWT
  obtain ⟨hPT, hPW'⟩ := anc_tree_of_anc_kept hR (hw.anc_kept hy hi hPW hWK) hWT
  obtain ⟨-, hFP'⟩ := anc_tree_of_anc_kept hR
    (hw.anc_kept hy hi hFP (tree_sub_kept hR hPT)) hPT
  have hPFz := hFz.down W hW Pr ⟨hPT, hFP'⟩ hPW'
  exact ⟨hPFz, Anc.restrict .refl hFP', W, hW, ⟨hWT, hFW, hv⟩, Anc.restrict hFP' hPW'⟩

/-- A supported head above `Pr` is frozen, a block of `y`'s tree above `Pr`, and at least as high
as any block of `y`'s `K` below it. -/
private theorem frozen_head {W : NodeBlock P ACP} (hW : W ∈ Hd)
    (hPW : Goldilocks.Anc (U) Pr W) :
    W ∈ Fz ∧ W ∈ (st y i).tree ∧ ∀ N ∈ (st y i).keptSet,
      Goldilocks.Anc (U) N W → ((st y i).σ N.root).h ≤ ((st y i).σ W.root).h := by
  have hR := hw.reachable y hy i hi
  have hWFz := hFz.heads W hW (hFP.trans hPW)
  have hWT := (hFz.sub hWFz).1
  refine ⟨hWFz, hWT, fun _ _ hNW => ?_⟩
  exact (kept_anc_height hR (hw.anc_kept hy hi hNW (tree_sub_kept hR hWT))).1

omit hFz hFP in
/-- A block higher than `Pr` (heights read in `y`'s store) and below a source compatible with
`Pr` is above `Pr`. -/
private theorem above_of_higher {N D : NodeBlock P ACP} (hPK : Pr ∈ (st y i).keptSet)
    (hlt : ((st y i).σ Pr.root).h < ((st y i).σ N.root).h)
    (hND : Goldilocks.Anc (U) N D)
    (hDP : Compatible (U) D Pr) :
    Goldilocks.Anc (U) Pr N := by
  have hR := hw.reachable y hy i hi
  have not_below : ¬ Goldilocks.Anc (U) N Pr := fun hNP => by
    have := (kept_anc_height hR (hw.anc_kept hy hi hNP hPK)).1
    omega
  rcases hDP with hDP | hPD
  · exact absurd (hND.trans hDP) not_below
  · exact (Anc.total hw.coherent hND hPD).resolve_left not_below

omit hFz hFP in
/-- `Pr` is a block of `y`'s `K` when it lies below one. -/
private theorem pr_kept {W : NodeBlock P ACP} (hW : W ∈ (st y i).keptSet)
    (hPW : Goldilocks.Anc (U) Pr W) : Pr ∈ (st y i).keptSet := by
  have h := hw.anc_kept hy hi hPW hW
  by_cases he : Pr = W
  · exact he ▸ hW
  · exact (Anc.mem h he).1

variable (hf : 2 * Honᶜ.ncard < P.n)
  (hsrc : HonestRowsSourcedW st Hon m (SupportedSource U Pr Hd) y i)
include hf hsrc

/-- **G4, Lo.** Under Lo (`Pr` not strictly below `Σ.J`) with a supported head above `Pr`, `Pr`
is in the viable tree of the frozen domain. -/
theorem viable_in_frozen_of_lo
    (hLo : ¬ (Goldilocks.Anc (U) Pr (st y i).J ∧ Pr ≠ (st y i).J))
    (hhead : ∃ W ∈ Hd, Goldilocks.Anc (U) Pr W) :
    Pr ∈ (st y i).toFrame.viableTree Fz := by
  have hR := hw.reachable y hy i hi
  have tc := treeCaches hR
  obtain ⟨-, -, hjm⟩ := justified_facts hw hy hi
  obtain ⟨Hx, hHx, hPHx⟩ := hhead
  obtain ⟨hHxFz, hHxT, hHxh⟩ := frozen_head hw hy hi hFz hFP hHx hPHx
  have hPK := pr_kept hw hy hi (tree_sub_kept hR hHxT) hPHx
  have hPU : Pr ∈ U := by
    by_cases he : (st y i).F = Pr
    · exact he ▸ hw.tree_sub y hy i hi tc.F_mem
    · exact (Anc.mem hFP he).2
  -- Lo is `Σ.J ⪯ Pr` (OB-F)
  have hJP : Goldilocks.Anc (U) (st y i).J Pr := by
    rcases J_compatible_of_rows hw hf hy hi hsrc (fun D hD => hD.1) hPU with h | h
    · exact h
    · by_cases he : Pr = (st y i).J
      · exact he ▸ .refl
      · exact absurd ⟨h, he⟩ hLo
  -- a block of `y`'s tree above `Pr` at height `≥ h_max − 1` is viable
  have viab : ∀ {W}, W ∈ (st y i).tree → Goldilocks.Anc (U) Pr W →
      (st y i).hmax - 1 ≤ ((st y i).σ W.root).h → (st y i).IsViable W := by
    intro W hWT hPW hh
    by_cases h1 : (st y i).hmax ≤ ((st y i).σ W.root).h
    · exact Or.inl h1
    by_cases h2 : (st y i).hj + 1 < (st y i).hmax
    · exact Or.inr ⟨by omega, Or.inl h2⟩
    · exact Or.inr ⟨by omega, Or.inr (anc_tree_of_anc_kept hR
        (hw.anc_kept hy hi (hJP.trans hPW) (tree_sub_kept hR hWT)) hWT).2⟩
  by_cases hle : (st y i).hmax - 1 ≤ ((st y i).σ Hx.root).h
  · exact mem_viableTree_of_frozen hw hy hi hFz hFP hHxFz hPHx (viab hHxT hPHx hle)
  -- below the floor: the named block of the honest crossing row at `h_max − 1` is above `Pr`
  have hPh := hHxh Pr hPK hPHx
  have hHx1 := (kept_chain_invariants hR (tree_sub_kept hR hHxT)).1
  obtain ⟨X, hX, hXh⟩ := tc.hmax_eq
  obtain ⟨-, -, -, -, -, -, -, -, a, -, -, -, -, N, hN, -, hNh, -, -, D, ⟨hDP, W, hW, hDW⟩, -,
    hND⟩ := named_block_of_crossing hw hf hy hi hsrc hX (h := (st y i).hmax - 1) (by omega)
      (by omega)
  have hPN := above_of_higher hw hy hi hPK (by omega) hND hDP
  have hPW := hPN.trans (hND.trans hDW)
  obtain ⟨hWFz, hWT, hWh⟩ := frozen_head hw hy hi hFz hFP hW hPW
  exact mem_viableTree_of_frozen hw hy hi hFz hFP hWFz hPW
    (viab hWT hPW (by have := hWh N hN (hND.trans hDW); omega))

omit hFz hFP hf hsrc in
/-- Under Hi (`Pr ≺ Σ.J`), `h_j ≥ 1` and `Pr` is a block of `y`'s `K` of height at most `h_j`. -/
private theorem hi_facts
    (hHi : Goldilocks.Anc (U) Pr (st y i).J ∧ Pr ≠ (st y i).J) :
    1 ≤ (st y i).hj ∧ Pr ∈ (st y i).keptSet ∧ ((st y i).σ Pr.root).h ≤ (st y i).hj := by
  have hR := hw.reachable y hy i hi
  have hJK := tree_sub_kept hR (treeCaches hR).J_mem
  obtain ⟨hJg, hJh, -⟩ := justified_facts hw hy hi
  have hj1 : 1 ≤ (st y i).hj := by
    by_contra h0
    have hg := hJg (by omega)
    obtain ⟨hPJ, hne⟩ := hHi
    rw [hg] at hPJ hne
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hPJ with e | ⟨Z, -, e⟩
    · exact hne e.symm
    · exact absurd e.2.2 (by simp [Params.genesisBlock])
  refine ⟨hj1, pr_kept hw hy hi hJK hHi.1, ?_⟩
  have := (kept_anc_height hR (hw.anc_kept hy hi hHi.1 hJK)).1
  rw [(hJh hj1).1] at this
  exact this

/-- **G4, Hi in a top frame** (`h_max = h_j + 1`). Under Hi (`Pr ≺ Σ.J`), the supported head above
the source of an honest target vote for `Σ.J` is frozen, above `Σ.J` and viable, so `Pr` is in the
viable tree of the frozen domain. No supported head above `Pr` is needed. -/
theorem viable_in_frozen_of_hi_top
    (hHi : Goldilocks.Anc (U) Pr (st y i).J ∧ Pr ≠ (st y i).J)
    (htop : (st y i).hmax = (st y i).hj + 1) :
    Pr ∈ (st y i).toFrame.viableTree Fz := by
  have hR := hw.reachable y hy i hi
  have hJK := tree_sub_kept hR (treeCaches hR).J_mem
  obtain ⟨-, hJh, -⟩ := justified_facts hw hy hi
  obtain ⟨hj1, -, -⟩ := hi_facts hw hy hi hHi
  obtain ⟨D, ⟨-, W, hW, hDW⟩, hJD⟩ := J_below_source hw hf hy hi hsrc hj1
  have hJW := hJD.trans hDW
  have hPW := hHi.1.trans hJW
  obtain ⟨hWFz, hWT, hWh⟩ := frozen_head hw hy hi hFz hFP hW hPW
  have hJWh := hWh _ hJK hJW
  rw [(hJh hj1).1] at hJWh
  refine mem_viableTree_of_frozen hw hy hi hFz hFP hWFz hPW ?_
  by_cases h1 : (st y i).hmax ≤ ((st y i).σ W.root).h
  · exact Or.inl h1
  · exact Or.inr ⟨by omega, Or.inr (anc_tree_of_anc_kept hR
      (hw.anc_kept hy hi hJW (tree_sub_kept hR hWT)) hWT).2⟩

/-- **G4, Hi in a wider frame** (`h_j + 1 < h_max`). Under Hi, the named block `N` of the honest
crossing row at `h_max − 1` is higher than `Σ.J`, hence than `Pr`, so it is above `Pr`; the
supported head above its source is frozen and viable, so `Pr` is in the viable tree of the frozen
domain. -/
theorem viable_in_frozen_of_hi_wide
    (hHi : Goldilocks.Anc (U) Pr (st y i).J ∧ Pr ≠ (st y i).J)
    (hgap : (st y i).hj + 1 < (st y i).hmax) :
    Pr ∈ (st y i).toFrame.viableTree Fz := by
  have hR := hw.reachable y hy i hi
  obtain ⟨hj1, hPK, hPh⟩ := hi_facts hw hy hi hHi
  obtain ⟨X, hX, hXh⟩ := (treeCaches hR).hmax_eq
  obtain ⟨-, -, -, -, -, -, -, -, a, -, -, -, -, N, hN, -, hNh, -, -, D, ⟨hDP, W, hW, hDW⟩, -,
    hND⟩ := named_block_of_crossing hw hf hy hi hsrc hX (h := (st y i).hmax - 1) (by omega)
      (by omega)
  have hPN := above_of_higher hw hy hi hPK (by omega) hND hDP
  have hPW := hPN.trans (hND.trans hDW)
  obtain ⟨hWFz, -, hWh⟩ := frozen_head hw hy hi hFz hFP hW hPW
  have := hWh N hN (hND.trans hDW)
  refine mem_viableTree_of_frozen hw hy hi hFz hFP hWFz hPW ?_
  by_cases h1 : (st y i).hmax ≤ ((st y i).σ W.root).h
  · exact Or.inl h1
  · exact Or.inr ⟨by omega, Or.inl hgap⟩

/-- **G4, Hi.** Under Hi (`Pr ≺ Σ.J`), `Pr` is in the viable tree of the frozen domain. -/
theorem viable_in_frozen_of_hi
    (hHi : Goldilocks.Anc (U) Pr (st y i).J ∧ Pr ≠ (st y i).J) :
    Pr ∈ (st y i).toFrame.viableTree Fz := by
  obtain ⟨-, -, hjm⟩ := justified_facts hw hy hi
  by_cases htop : (st y i).hmax = (st y i).hj + 1
  · exact viable_in_frozen_of_hi_top hw hy hi hFz hFP hf hsrc hHi htop
  · exact viable_in_frozen_of_hi_wide hw hy hi hFz hFP hf hsrc hHi (by omega)

end Consensus.Goldilocks.KStore

end
