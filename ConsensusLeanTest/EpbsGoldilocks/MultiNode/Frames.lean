module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Run

@[expose] public section

/-! # The two-node run: FG stores and frames

A node's FG store is the initial one until it accepts the slot-1 block `B` (`onBlock_init`), and
then holds genesis and `B` with genesis finalized (`Store1`). The frames of both, erased, hold
only genesis and `B`. `blk it` is the beacon of an item proposed by key `k0`; `FOK` is the frame
predicate of the run: genesis, and `blk it` from time `4`, binding genesis EMPTY. -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks

/-- The node's blocks. -/
noncomputable abbrev Blk := NodeBlock sp2.toParams (Header sp2.n)

/-- Genesis. -/
noncomputable abbrev Gen : Blk := sp2.toParams.genesisBlock ac2.genesisPayload

noncomputable abbrev st0 : Store sp2.toParams (Header sp2.n) := Store.init ac2.genesisPayload

theorem Gen_root : Gen.root = 0 := rfl

theorem eraseBlock_Gen : eraseBlock Gen = Gen := rfl

theorem st0_blocks (r : Nat) : st0.blocks r = if r = 0 then some Gen else none := rfl

theorem mem_tree_st0 {C : Blk} : C ∈ st0.tree ↔ C = Gen := by
  change st0.blocks C.root = some C ↔ _
  rw [st0_blocks]
  split_ifs with h
  · simp only [Option.some.injEq]; exact eq_comm
  · simp only [false_iff]; rintro rfl; exact h rfl

theorem anc_refl {S : Set (Blk)} {C : Blk} : Goldilocks.Anc S C C :=
  Relation.ReflTransGen.refl

/-- The blocks of a store that holds genesis and `B`. -/
noncomputable def blocks1 (B : Blk) : Nat → Option (Blk) :=
  Function.update st0.blocks B.root (some B)

/-- The initial store with some attestation pool. -/
def Store0 (st : Store sp2.toParams (Header sp2.n)) : Prop := ∃ as, st = {st0 with atts := as}

theorem store0_st0 : Store0 st0 := ⟨[], rfl⟩

/-- A store with genesis finalized, holding genesis and `B` (other fields free). -/
def Store1 (B : Blk) (st : Store sp2.toParams (Header sp2.n)) : Prop :=
  st.blocks = blocks1 B ∧ st.F = Gen

section Block

variable {B : Blk} (hr : B.root ≠ 0) (hp : B.parent = some 0) (hs : B.slot = 1)
  (hf : B.fgPayload = [])
include hr

omit hr in
theorem blocks1_eq {C : Blk} : blocks1 B C.root = some C → C = Gen ∨ C = B := by
  unfold blocks1
  by_cases h : C.root = B.root
  · rw [h, Function.update_self]; intro e; exact Or.inr (Option.some.inj e).symm
  · rw [Function.update_of_ne h, st0_blocks]
    split_ifs
    · intro e; exact Or.inl (Option.some.inj e).symm
    · intro e; cases e

theorem blocks1_Gen : blocks1 B 0 = some Gen := by
  rw [blocks1, Function.update_of_ne (Ne.symm hr)]; rfl

include hp hs hf in
/-- The initial store, whatever its attestation pool, accepts `B`: genesis stays finalized. -/
theorem onBlock_init (as : List (FG.Att sp2.toParams.n)) :
    ∃ st, ({st0 with atts := as} : Store sp2.toParams (Header sp2.n)).onBlock B = some st ∧
      Store1 B st := by
  classical
  unfold Store.onBlock
  rw [hp]
  dsimp only
  have hnone : st0.blocks B.root = none := by rw [st0_blocks, ite_eq_right_iff.2 (absurd · hr)]
  have hanc : Goldilocks.Anc (insert B st0.tree) st0.F B :=
    Relation.ReflTransGen.single ⟨Set.mem_insert_of_mem _ (mem_tree_st0.2 rfl),
      Set.mem_insert _ _, hp⟩
  rw [ite_eq_right_iff.2 (absurd · (by simp [hnone, st0_blocks]; exact hanc))]
  obtain ⟨σ', ht, hJ, hF, hhj⟩ : ∃ σ', sp2.toParams.fg.stateTransition (st0.σ 0) B.fgView =
      some σ' ∧ σ'.J = 0 ∧ σ'.F = 0 ∧ σ'.hj = 0 := by
    have hc : (st0.σ 0).s < (Block.fgView B).slot ∧ ∀ a ∈ (Block.fgView B).atts,
        a.WellFormed ∧ (st0.σ 0).validAtt a := by
      simp [Block.fgView, hs, hf, st0, Store.init, FG.ChainState.init]
    have hq : ¬ (2 * sp2.toParams.n + 2) / 3 ≤ 0 := by decide
    have hg : sp2.toParams.genesisRoot = 0 := rfl
    refine ⟨_, by
      unfold FG.FGParams.stateTransition; split
      · rfl
      · contradiction, ?_⟩
    simp only [Block.fgView, hf, FG.FGParams.heightEvents, FG.FGParams.finalizePrune,
      FG.FGParams.bestFinal, FG.FGParams.justifies, FG.FGParams.timesOut, FG.ChainState.init,
      FG.FGParams.q, Goldilocks.Params.fg, st0, Store.init, List.foldl_nil]
    split_ifs with h1 h2
    · exact absurd h1.1 hq
    · exact absurd h2.1 hq
    · exact ⟨rfl, rfl, rfl⟩
  rw [ht]
  dsimp only
  refine ⟨_, rfl, ?_⟩
  simp only [Store.addAtts, hf, List.foldl_nil]
  unfold Store.updateFinality
  simp only [hJ, hF, hhj]
  simp only [Function.update_of_ne (Ne.symm hr), st0_blocks, ↓reduceIte, Store.LexLt]
  have hg : sp2.toParams.genesisRoot = 0 := rfl
  have hr' : (0 : Nat) ≠ B.root := Ne.symm hr
  simp [st0, Store.init, Store1, blocks1, hr', hg]

end Block

/-- The beacon of an item proposed by key `k0`, as a node admits it. -/
noncomputable def blk (it : Wire.Item pub2.n) : Blk :=
  it.beacon ep2.genesisRoot (hash2 it) k0

theorem blk_root_ne (it : Wire.Item pub2.n) : (blk it).root ≠ 0 := by
  simp [blk, Wire.Item.beacon, Wire.taggedRoot, ep2]

theorem eraseBlock_blk (it : Wire.Item pub2.n) : eraseBlock (blk it) = blk it := rfl

theorem blk_proposer (it : Wire.Item pub2.n) : (blk it).proposer = k0 := rfl

/-- The frame predicate of the run: genesis, and `B` from time `4`, binding genesis EMPTY. -/
def FOK (B : Blk) (Φ : Frame sp2.n) (t : Time) : Prop :=
  (∀ C ∈ Φ.tree, C.root = 0 → C = Gen) ∧
    (∀ C ∈ Φ.tree, C.parent = some 0 → C.acPayload.parentPayload = none) ∧
    ∀ C ∈ Φ.tree, C.root ≠ 0 → C = B ∧ 4 ≤ t

theorem frame_st0 {C : Blk} (h : C ∈ (eraseFrame st0.toFrame).tree) : C = Gen := by
  obtain ⟨D, ⟨hD, -⟩, rfl⟩ := h
  rw [mem_tree_st0.1 hD]; rfl

theorem Gen_mem_st0 : Gen ∈ (eraseFrame st0.toFrame).tree :=
  ⟨Gen, ⟨mem_tree_st0.2 rfl, anc_refl⟩, rfl⟩

theorem fok_st0 (B : Blk) (t : Time) : FOK B (eraseFrame st0.toFrame) t := by
  refine ⟨fun C hC _ => frame_st0 hC, fun C hC hp => ?_, fun C hC hr => ?_⟩
  · rw [frame_st0 hC] at hp; cases hp
  · rw [frame_st0 hC] at hr; exact absurd rfl hr

section Item

variable {it : Wire.Item pub2.n}

theorem frame_store1 {st : Store sp2.toParams (Header sp2.n)} (hs : Store1 (blk it) st) {C : Blk}
    (h : C ∈ (eraseFrame st.toFrame).tree) : C = Gen ∨ C = blk it := by
  obtain ⟨D, ⟨hD, -⟩, rfl⟩ := h
  have : st.blocks D.root = some D := hD
  rw [hs.1] at this
  rcases blocks1_eq this with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem Gen_mem_store1 {st : Store sp2.toParams (Header sp2.n)} (hs : Store1 (blk it) st) :
    Gen ∈ (eraseFrame st.toFrame).tree := by
  refine ⟨Gen, ⟨?_, ?_⟩, rfl⟩
  · change st.blocks 0 = some Gen; rw [hs.1]; exact blocks1_Gen (blk_root_ne it)
  · change Goldilocks.Anc st.tree st.F Gen; rw [hs.2]; exact anc_refl

theorem fok_store1 (hpp : it.header.parentPayload = none) {st : Store sp2.toParams (Header sp2.n)}
    (hs : Store1 (blk it) st) {t : Time} (ht : 4 ≤ t) : FOK (blk it) (eraseFrame st.toFrame) t := by
  refine ⟨fun C hC h0 => ?_, fun C hC _ => ?_, fun C hC hr => ?_⟩
  · rcases frame_store1 hs hC with rfl | rfl
    · rfl
    · exact absurd h0 (blk_root_ne it)
  · rcases frame_store1 hs hC with rfl | rfl
    · rfl
    · exact hpp
  · rcases frame_store1 hs hC with rfl | rfl
    · exact absurd rfl hr
    · exact ⟨rfl, ht⟩

end Item

end Consensus.EpbsGoldilocks.MultiNode
