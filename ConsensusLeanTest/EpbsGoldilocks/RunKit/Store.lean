module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Handlers

@[expose] public section

/-! # Run kit: FG store steps

A child block with no attestations at a later slot than its parent's chain state passes the
state transition, and the store records it under its root (`onBlock_fields`). -/

namespace Consensus.EpbsGoldilocks.Kit

open Consensus.Goldilocks

section Store

variable {P : Goldilocks.Params} {ACP : Type}

/-- A transition at a later slot with no attestations succeeds and records the block's slot. -/
theorem transition_empty (gp : FG.FGParams) {σ : FG.ChainState gp.n} {B : FG.FGBlock gp.n}
    (hs : σ.s < B.slot) (ha : B.atts = []) :
    ∃ σ', gp.stateTransition σ B = some σ' ∧ σ'.s = B.slot := by
  classical
  unfold FG.FGParams.stateTransition
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hs, fun a h => by rw [ha] at h; cases h⟩)]
  refine ⟨_, rfl, ?_⟩
  simp only [ha, FG.FGParams.heightEvents, FG.FGParams.finalizePrune]
  split <;> split_ifs <;> rfl

/-- `update_finality` keeps the blocks and the chain states. -/
theorem updateFinality_fields (st : Goldilocks.Store P ACP) (σ : FG.ChainState P.n) :
    (Goldilocks.Store.updateFinality st σ).blocks = st.blocks ∧
      (Goldilocks.Store.updateFinality st σ).σ = st.σ := by
  classical
  unfold Goldilocks.Store.updateFinality
  dsimp only
  split <;> (try split_ifs) <;> split <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩

/-- An accepted block with no FG payload is the parent's transition, stored under its root. -/
theorem onBlock_fields {st st' : Goldilocks.Store P ACP} {B : Goldilocks.NodeBlock P ACP}
    (h : st.onBlock B = some st') (hf : B.fgPayload = []) :
    ∃ pr σ', B.parent = some pr ∧ P.fg.stateTransition (st.σ pr) B.fgView = some σ' ∧
      st'.blocks = Function.update st.blocks B.root (some B) ∧ st'.σ B.root = σ' := by
  classical
  unfold Goldilocks.Store.onBlock at h
  split at h
  · cases h
  rename_i pr hp
  split_ifs at h
  split at h
  · cases h
  rename_i σ' ht
  obtain rfl := Option.some.inj h
  rw [hf]
  refine ⟨pr, σ', hp, ht, (updateFinality_fields _ _).1, ?_⟩
  erw [(updateFinality_fields _ _).2]
  exact Function.update_self _ _ _

end Store

end Consensus.EpbsGoldilocks.Kit

end
