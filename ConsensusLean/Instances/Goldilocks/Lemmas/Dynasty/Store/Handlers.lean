module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Store
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers

public section

namespace Consensus.Goldilocks.Dynasty.Store

variable {P : Params} {ACP : Type} {R : Registry P.n}

/-- Admission exposes the exact parent state and the four fork-local writes. -/
theorem onBlock_eq_some {encode : ACP → Nat} {st st' : Store P ACP R}
    {B : NodeBlock P ACP} (h : onBlock encode st B = some st') :
    ∃ pr, ∃ next : ChainState P.n R.App,
      B.parent = some pr ∧ st.blocks B.root = none ∧ (st.blocks pr).isSome ∧
      Goldilocks.Anc (insert B st.toStore.tree) st.F B ∧
      stateTransition { P.fg with registry := R } (st.chainState pr)
        (blockView encode B) = some next ∧
      st' = { (Goldilocks.Store.updateFinality
          { st.toStore with
            blocks := Function.update st.blocks B.root (some B)
            σ := Function.update st.σ B.root next.toChainState } next.toChainState).addAtts
          B.fgPayload with
        cfg := Function.update st.cfg B.root next.cfg
        slots := Function.update st.slots B.root next.slots
        chains := Function.update st.chains B.root (st.chains pr ++ [B])
        tests := Function.update st.tests B.root
          (transitionTests { P.fg with registry := R } (st.chainState pr)
            (blockView encode B)) } := by
  classical
  unfold onBlock at h
  split at h
  · cases h
  rename_i pr hp
  split_ifs at h with hc
  dsimp only at h
  split at h
  · cases h
  rename_i next ht
  simp only [not_or, not_not, Bool.not_eq_true, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at hc
  exact ⟨pr, next, hp, hc.1, Option.isSome_iff_ne_none.2 hc.2.1, hc.2.2, ht,
    (Option.some.inj h).symm⟩

/-- Successful admission adds exactly the candidate to the held tree. -/
theorem onBlock_tree {encode : ACP → Nat} {st st' : Store P ACP R}
    {B : NodeBlock P ACP} (h : onBlock encode st B = some st') :
    st'.toStore.tree = insert B st.toStore.tree := by
  obtain ⟨pr, next, _, hnew, _, _, _, rfl⟩ := onBlock_eq_some h
  obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq
    (Goldilocks.Store.updateFinality
      { st.toStore with
        blocks := Function.update st.blocks B.root (some B)
        σ := Function.update st.σ B.root next.toChainState } next.toChainState) B.fgPayload
  rw [he]
  have hb := (Goldilocks.Store.updateFinality_spec
    { st.toStore with
      blocks := Function.update st.blocks B.root (some B)
      σ := Function.update st.σ B.root next.toChainState } next.toChainState).1
  ext Y
  change (Goldilocks.Store.updateFinality _ _).blocks Y.root = some Y ↔
    Y = B ∨ st.blocks Y.root = some Y
  rw [hb]
  dsimp only
  rw [Function.update_apply]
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

end Consensus.Goldilocks.Dynasty.Store

end
