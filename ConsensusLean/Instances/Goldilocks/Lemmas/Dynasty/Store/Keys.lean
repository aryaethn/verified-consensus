module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Store

public section

namespace Consensus.Goldilocks.Dynasty.Store

variable {P : Params} {ACP : Type} {R : Registry P.n}

private theorem attestation_blocks (st : Goldilocks.Store P ACP) (a : FG.Att P.n) :
    (st.onAttestation a).blocks = st.blocks := by
  unfold Goldilocks.Store.onAttestation
  split <;> rfl

private theorem addAtts_blocks (st : Goldilocks.Store P ACP) (l : List (FG.Att P.n)) :
    (st.addAtts l).blocks = st.blocks := by
  induction l generalizing st with
  | nil => rfl
  | cons a l ih =>
      change ((st.onAttestation a).addAtts l).blocks = st.blocks
      rw [ih, attestation_blocks]

private theorem finality_blocks (st : Goldilocks.Store P ACP) (s : FG.ChainState P.n) :
    (st.updateFinality s).blocks = st.blocks := by
  unfold Goldilocks.Store.updateFinality
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> rfl

/-- Every successful lookup in a reachable store returns a block with that key as its root,
including lookups not initially known to be members of the store's tree. -/
theorem root_eq_key {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) {r : Nat} {B : NodeBlock P ACP}
    (hb : st.blocks r = some B) : B.root = r := by
  classical
  have keys : ∀ r B, st.blocks r = some B → B.root = r := by
    clear hb r B
    induction hs with
    | refl =>
        intro r B hb
        change (if r = P.genesisRoot then some (P.genesisBlock acp₀) else none) =
          some B at hb
        split_ifs at hb with hr
        · cases hb
          exact hr.symm
    | @tail pre post _ step ih =>
        rcases step with ⟨X, hx⟩ | ⟨a, rfl⟩
        · unfold onBlock at hx
          split at hx
          · cases hx
          split_ifs at hx
          dsimp only at hx
          split at hx
          · cases hx
          rename_i next ht
          cases Option.some.inj hx
          intro r B hb
          change ((Goldilocks.Store.updateFinality _ next.toChainState).addAtts
            X.fgPayload).blocks r = some B at hb
          rw [addAtts_blocks] at hb
          rw [finality_blocks
            { pre.toStore with
              blocks := Function.update pre.blocks X.root (some X)
              σ := Function.update pre.σ X.root next.toChainState } next.toChainState] at hb
          change Function.update pre.blocks X.root (some X) r = some B at hb
          rw [Function.update_apply] at hb
          split_ifs at hb with hr
          · cases hb
            exact hr.symm
          · exact ih r B hb
        · intro r B hb
          change (Goldilocks.Store.onAttestation _ a).blocks r = some B at hb
          rw [attestation_blocks] at hb
          exact ih r B hb
  exact keys r B hb

end Consensus.Goldilocks.Dynasty.Store

end
