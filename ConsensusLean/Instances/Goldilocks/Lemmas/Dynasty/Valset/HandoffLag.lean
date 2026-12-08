module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Statements

/-! # On-chain finality lag at final height entries

`FinalEntryLag lam mu` says that on the healthy, budgeted runs of `FinalProgress`, at every
height-advancing block `E` of a ready reader's final read chain whose slot time is at least
`mu` delays after heal, the chain's on-chain finalized block at `E` is at most `lam` delays
older than `E`. The handoff assembly consumes it at the reader's finalized block and at that
block's on-chain finalized block. -/

public section

namespace Consensus.Goldilocks.Dynasty

noncomputable section

open Shape

variable (S : Goldilocks.AsChainShape.Setup) (A : ContractAssumptions S) (V : Type) [Fintype V]
  [DecidableEq V] (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
  (K : DynamicContract S A)

/-- On-chain finality lag `lam` at height entries of final reads, from `mu` delays after
heal, on the runs of `FinalProgress`. -/
def FinalEntryLag (lam mu : {X : ℕ+ // DeepAdmits S A X} → Nat) : Prop :=
  DynamicPremises S A V cfg C K → ∀ M ∈ C.supports,
    ∀ gst idx, (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).Holds
      (fun r =>
        (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).Healthy
            (shapeProgress (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M))
              V).toExternal K.toCapabilityContract.base gst r ∧
          Valset.FGObservationBudget _ ((AsChainShape.dynamicAdapter S cfg C).interface M) r ∧
          (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).prog
            (shapeProgress (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M)) V)
            K.toCapabilityContract.base .final idx
            ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).ready
              K.toCapabilityContract.base gst r)
            ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).pt r).horizon r)
      (fun r => ∀ (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat)
          (pre suf : List (FGBlock (Fintype.card V))) (E : FGBlock (Fintype.card V))
          (u w : ChainState (Fintype.card V) (PolicyApp (cfg.policies M _).toFGPolicy)),
        i ≤ ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).trace r).cuts →
        ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).pt r).Ready
          ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).cDur
            K.toCapabilityContract.base r) v
          (((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).trace r).cutTime i) →
        (pre ++ [E] ++ suf).map (·.root) =
          ((AsChainShape.dynamicAdapter S cfg C).interface M).readChain r .finalized v i →
        (∀ x ∈ pre ++ [E] ++ suf, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
          Store.blockView AsChainShape.encodeAC B = x) →
        replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
          registry := policyRegistry (cfg.policies M _).toFGPolicy } pre = some u →
        stateTransition { (S.params (Model.pubOf r.1) hn).toParams.fg with
          registry := policyRegistry (cfg.policies M _).toFGPolicy } u E = some w →
        u.h < w.h →
        (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).heal
            K.toCapabilityContract.base .final idx gst r +
            (mu idx : Time) *
              ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).pt r).env.ΔAC ≤
          (S.params (Model.pubOf r.1) hn).toParams.slotTime E.slot →
        (S.params (Model.pubOf r.1) hn).toParams.slotTime E.slot ≤
          (S.params (Model.pubOf r.1) hn).toParams.slotTime (w.slots w.F) +
            (lam idx : Time) *
              ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).pt r).env.ΔAC)

theorem finalEntryLag_iff (lam mu : {X : ℕ+ // DeepAdmits S A X} → Nat) :
    FinalEntryLag S A V cfg C K lam mu ↔
      (DynamicPremises S A V cfg C K → ∀ M ∈ C.supports,
        ∀ gst idx, (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).Holds
          (fun r =>
            (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).Healthy
                (shapeProgress (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M))
                  V).toExternal K.toCapabilityContract.base gst r ∧
              Valset.FGObservationBudget _ ((AsChainShape.dynamicAdapter S cfg C).interface M) r ∧
              (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).prog
                (shapeProgress (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg C).shape M))
                  V)
                K.toCapabilityContract.base .final idx
                ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).ready
                  K.toCapabilityContract.base gst r)
                ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).pt r).horizon r)
          (fun r => ∀ (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat)
              (pre suf : List (FGBlock (Fintype.card V))) (E : FGBlock (Fintype.card V))
              (u w : ChainState (Fintype.card V) (PolicyApp (cfg.policies M _).toFGPolicy)),
            i ≤ ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).trace r).cuts →
            ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).pt r).Ready
              ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).cDur
                K.toCapabilityContract.base r) v
              (((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).trace r).cutTime i) →
            (pre ++ [E] ++ suf).map (·.root) =
              ((AsChainShape.dynamicAdapter S cfg C).interface M).readChain r .finalized v i →
            (∀ x ∈ pre ++ [E] ++ suf, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
              Store.blockView AsChainShape.encodeAC B = x) →
            replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
              registry := policyRegistry (cfg.policies M _).toFGPolicy } pre = some u →
            stateTransition { (S.params (Model.pubOf r.1) hn).toParams.fg with
              registry := policyRegistry (cfg.policies M _).toFGPolicy } u E = some w →
            u.h < w.h →
            (WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).heal
                K.toCapabilityContract.base .final idx gst r +
                (mu idx : Time) *
                  ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).pt r).env.ΔAC ≤
              (S.params (Model.pubOf r.1) hn).toParams.slotTime E.slot →
            (S.params (Model.pubOf r.1) hn).toParams.slotTime E.slot ≤
              (S.params (Model.pubOf r.1) hn).toParams.slotTime (w.slots w.F) +
                (lam idx : Time) *
                  ((WSys ((AsChainShape.dynamicAdapter S cfg C).shape M) V).pt r).env.ΔAC)) :=
  Iff.rfl

end

end Consensus.Goldilocks.Dynasty

end
