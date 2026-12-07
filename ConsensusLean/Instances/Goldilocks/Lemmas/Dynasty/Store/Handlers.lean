module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Store
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Trace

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

namespace Consensus.Goldilocks

/-- Native dynasty acceptance on the shared store projection. Hidden configurations,
slot tables and chains remain witnesses of the actual native handler, not reconstructed
from the projected FG state. -/
noncomputable def OnBlockLaw.dynasty {P : Params} {ACP : Type}
    (R : Dynasty.Registry P.n) (encode : ACP → Nat) : OnBlockLaw P ACP where
  transition st pr B σ' := ∃ full : Dynasty.Store P ACP R, full.toStore = st ∧
    ∃ next, Dynasty.stateTransition { P.fg with registry := R } (full.chainState pr)
      (Dynasty.Store.blockView encode B) = some next ∧ next.toChainState = σ'
  accept st B st' := ∃ full next : Dynasty.Store P ACP R,
    full.toStore = st ∧ Dynasty.Store.onBlock encode full B = some next ∧ next.toStore = st'
  refuse st B := ∃ full : Dynasty.Store P ACP R,
    full.toStore = st ∧ Dynasty.Store.onBlock encode full B = none
  preAttest y t ℓ :=
    (∃ B acc, ℓ = .block B acc ∧ B.proposer = y ∧ P.slotTime B.slot = t) ∨
      ∃ a, ℓ = .attestation a
  reachable a := Relation.ReflTransGen (fun st st' =>
    (∃ full next : Dynasty.Store P ACP R, ∃ B,
      full.toStore = st ∧ Dynasty.Store.onBlock encode full B = some next ∧
        next.toStore = st') ∨ ∃ att, st' = st.onAttestation att) (Store.init a)
  initial _ := .refl
  accept_reachable _ _ B _ hr hb := by
    obtain ⟨full, next, hs, hb, hs'⟩ := hb
    exact hr.tail (Or.inl ⟨full, next, B, hs, hb, hs'⟩)
  attestation_reachable _ _ att hr := hr.tail (Or.inr ⟨att, rfl⟩)
  accept_shape st B st' h := by
    obtain ⟨full, next, rfl, hb, rfl⟩ := h
    obtain ⟨pr, σ', hp, hn, hs, ha, ht, rfl⟩ := Dynasty.Store.onBlock_eq_some hb
    exact ⟨pr, σ'.toChainState, hp, hn, hs, ha, ⟨full, rfl, σ', ht, rfl⟩, rfl⟩

/-- A successful native block call supplies the projected abstract block arm. -/
theorem OnBlockLaw.dynasty_accept {P : Params} {ACP : Type} {R : Dynasty.Registry P.n}
    {encode : ACP → Nat} {st next : Dynasty.Store P ACP R} {B : NodeBlock P ACP}
    (h : Dynasty.Store.onBlock encode st B = some next) :
    (OnBlockLaw.dynasty R encode).accept st.toStore B next.toStore := by
  exact ⟨st, next, rfl, h, rfl⟩

/-- A refused native block call supplies the unchanged abstract block arm. -/
theorem OnBlockLaw.dynasty_refuse {P : Params} {ACP : Type} {R : Dynasty.Registry P.n}
    {encode : ACP → Nat} {st : Dynasty.Store P ACP R} {B : NodeBlock P ACP}
    (h : Dynasty.Store.onBlock encode st B = none) :
    (OnBlockLaw.dynasty R encode).refuse st.toStore B := by
  exact ⟨st, rfl, h⟩

end Consensus.Goldilocks

end
