module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.Store.Sigma

/-! # Dynasty extension -/

@[expose] public section
namespace Consensus.Goldilocks.Dynasty.Store

variable {P : Params} {ACP : Type} {R : Registry P.n}

/-- Full FG input of a wire block, using the same AC encoding as the outer digest. -/
def blockView (encode : ACP → Nat) (B : NodeBlock P ACP) : FGBlock P.n :=
  ⟨B.fgView, B.parent.getD P.genesisRoot, B.input, encode B.acPayload⟩

open Classical in
/-- The dynasty block handler keeps the stock admission, cache and pool rules, but
replays the parent's own installed configuration. A refusal makes no state write. -/
noncomputable def onBlock (encode : ACP → Nat) (st : Store P ACP R)
    (B : NodeBlock P ACP) : Option (Store P ACP R) :=
  match B.parent with
  | none => none
  | some pr =>
      if (st.blocks B.root).isSome ∨ (st.blocks pr).isNone ∨
          ¬ Goldilocks.Anc (insert B st.toStore.tree) st.F B then none
      else
        let gp : FGParams := { P.fg with registry := R }
        match stateTransition gp (st.chainState pr) (blockView encode B) with
        | none => none
        | some next =>
            let stock : Goldilocks.Store P ACP :=
              { st.toStore with
                blocks := Function.update st.blocks B.root (some B)
                σ := Function.update st.σ B.root next.toChainState }
            { (stock.updateFinality next.toChainState).addAtts B.fgPayload with
              cfg := Function.update st.cfg B.root next.cfg
              slots := Function.update st.slots B.root next.slots
              chains := Function.update st.chains B.root (st.chains pr ++ [B])
              tests := Function.update st.tests B.root
                (transitionTests gp (st.chainState pr) (blockView encode B)) } |> some

open Classical in
/-- Tests consumed after outer-store authentication but before the FG quorum result.
In particular, failed honest quorum checks are not dropped. -/
noncomputable def blockTests (encode : ACP → Nat) (st : Store P ACP R)
    (B : NodeBlock P ACP) : List (QuorumTest P.n) :=
  match B.parent with
  | none => []
  | some pr =>
      if (st.blocks B.root).isSome ∨ (st.blocks pr).isNone ∨
          ¬ Goldilocks.Anc (insert B st.toStore.tree) st.F B then []
      else transitionTests { P.fg with registry := R } (st.chainState pr) (blockView encode B)

end Consensus.Goldilocks.Dynasty.Store

end
