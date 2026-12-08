module
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.LongRun.Run

@[expose] public section

/-! # The long two-validator run: FG stores and frames

The node's FG store is the initial one until it accepts its own slot-1 block `B`
(`onBlock_init`), and then holds genesis and `B` with genesis finalized (`Store1`). The frames
of both, erased, hold only genesis and `B`. -/

namespace Consensus.EpbsGoldilocks.MultiNode.LongRun

open Goldilocks

/-- The public parameters and the AC clock of the run. -/
noncomputable abbrev pub1 : Model.Public := Model.pubOf env1

noncomputable abbrev sp1 : Goldilocks.AC.ACParams := clock ep1 pub1 (by decide)

noncomputable abbrev ac1 : NodeAC sp1.toParams := epbsAC sp1

/-- The node's blocks. -/
noncomputable abbrev Blk := NodeBlock sp1.toParams (Header sp1.n)

/-- Genesis. -/
noncomputable abbrev G1 : Blk := sp1.toParams.genesisBlock ac1.genesisPayload

noncomputable abbrev st0 : Store sp1.toParams (Header sp1.n) := Store.init ac1.genesisPayload

theorem G1_root : G1.root = 0 := rfl

theorem eraseBlock_G1 : eraseBlock G1 = G1 := rfl

theorem st0_blocks (r : Nat) : st0.blocks r = if r = 0 then some G1 else none := rfl

theorem mem_tree_st0 {C : Blk} : C ∈ st0.tree ↔ C = G1 := by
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
def Store0 (st : Store sp1.toParams (Header sp1.n)) : Prop := ∃ as, st = {st0 with atts := as}

theorem store0_st0 : Store0 st0 := ⟨[], rfl⟩

/-- A store with genesis finalized, holding genesis and `B` (other fields free). -/
def Store1 (B : Blk) (st : Store sp1.toParams (Header sp1.n)) : Prop :=
  st.blocks = blocks1 B ∧ st.F = G1

section Block

variable {B : Blk} (hr : B.root ≠ 0) (hp : B.parent = some 0) (hs : B.slot = 1)
  (hf : B.fgPayload = [])
include hr

omit hr in
theorem blocks1_eq {C : Blk} : blocks1 B C.root = some C → C = G1 ∨ C = B := by
  unfold blocks1
  by_cases h : C.root = B.root
  · rw [h, Function.update_self]; intro e; exact Or.inr (Option.some.inj e).symm
  · rw [Function.update_of_ne h, st0_blocks]
    split_ifs
    · intro e; exact Or.inl (Option.some.inj e).symm
    · intro e; cases e

theorem blocks1_G1 : blocks1 B 0 = some G1 := by
  rw [blocks1, Function.update_of_ne (Ne.symm hr)]; rfl

include hp hs hf in
/-- The initial store, whatever its attestation pool, accepts `B`: genesis stays finalized. -/
theorem onBlock_init (as : List (FG.Att sp1.toParams.n)) :
    ∃ st, ({st0 with atts := as} : Store sp1.toParams (Header sp1.n)).onBlock B = some st ∧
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
  obtain ⟨σ', ht, hJ, hF, hhj⟩ : ∃ σ', sp1.toParams.fg.stateTransition (st0.σ 0) B.fgView =
      some σ' ∧ σ'.J = 0 ∧ σ'.F = 0 ∧ σ'.hj = 0 := by
    have hc : (st0.σ 0).s < (Block.fgView B).slot ∧ ∀ a ∈ (Block.fgView B).atts,
        a.WellFormed ∧ (st0.σ 0).validAtt a := by
      simp [Block.fgView, hs, hf, st0, Store.init, FG.ChainState.init]
    have hq : ¬ (2 * sp1.toParams.n + 2) / 3 ≤ 0 := by decide
    have hg : sp1.toParams.genesisRoot = 0 := rfl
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
  have hg : sp1.toParams.genesisRoot = 0 := rfl
  have hr' : (0 : Nat) ≠ B.root := Ne.symm hr
  simp [st0, Store.init, Store1, blocks1, hr', hg]

end Block

end Consensus.EpbsGoldilocks.MultiNode.LongRun
