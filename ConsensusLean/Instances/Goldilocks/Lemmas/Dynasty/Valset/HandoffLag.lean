module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Statements

/-! # On-chain fresh finality on final reads

`OnChainFreshFinal D R` says that on the healthy, budgeted runs of `FinalProgress`, for every
query time `t` after heal and every reader ready at a cut at least `R` delays after `t`, the
reader's final read chain has a height-advancing block `Z`, at most `D` delays after `t`, at
which the chain's replayed finalized block has slot time at least `t`. Two queries and the
replay half give the handoff markers of `HandoffWindow` and `HandoffLive`. -/

public section

namespace Consensus.Goldilocks.Dynasty

noncomputable section

open Shape

variable (S : Goldilocks.AsChainShape.Setup) (A : ContractAssumptions S) (V : Type) [Fintype V]
  [DecidableEq V] (cfg : AsChainShape.AdapterConfig V)
  (K : DynamicContract S A)

/-- On-chain fresh finality on final reads: a height-advancing block at most `D` delays after a
query time `t ≥ heal`, on the final read of every reader ready `R` delays after `t`, at which
the replayed finalized block has slot time at least `t`. -/
def OnChainFreshFinal (D R : {X : ℕ+ // DeepAdmits S A X} → Nat) : Prop :=
  DynamicPremises S A V cfg K → ∀ gst idx, (WSys ((AsChainShape.dynamicAdapter S cfg).shape)
      V).Holds
      (fun r =>
        (WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).Healthy
            (shapeProgress (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg).shape))
              V).toExternal K.toCapabilityContract.base gst r ∧
          Valset.FGObservationBudget _ ((AsChainShape.dynamicAdapter S cfg).interface) r ∧
          (WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).prog
            (shapeProgress (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg).shape)) V)
            K.toCapabilityContract.base .final idx
            ((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).ready
              K.toCapabilityContract.base gst r)
            ((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).pt r).horizon r)
      (fun r => ∀ (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat) (t : Time),
        (WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).heal
          K.toCapabilityContract.base .final idx gst r ≤ t →
        i ≤ ((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).trace r).cuts →
        t + (R idx : Time) *
          ((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).pt r).env.ΔAC ≤
          ((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).trace r).cutTime i →
        ((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).pt r).Ready
          ((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).cDur
            K.toCapabilityContract.base r) v
          (((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).trace r).cutTime i) →
        ∃ (pre suf : List (FGBlock (Fintype.card V))) (Z : FGBlock (Fintype.card V))
          (u w : ChainState (Fintype.card V) CanonApp),
          (pre ++ [Z] ++ suf).map (·.root) =
            ((AsChainShape.dynamicAdapter S cfg).interface).readChain r .finalized v i ∧
          (∀ x ∈ pre ++ [Z] ++ suf, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
            Store.blockView AsChainShape.encodeAC B = x) ∧
          replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
            registry := canonicalRegistry _ cfg.epochOf } pre = some u ∧
          stateTransition { (S.params (Model.pubOf r.1) hn).toParams.fg with
            registry := canonicalRegistry _ cfg.epochOf } u Z = some w ∧
          u.h < w.h ∧
          t ≤ (S.params (Model.pubOf r.1) hn).toParams.slotTime (w.slots w.F) ∧
          (S.params (Model.pubOf r.1) hn).toParams.slotTime Z.slot ≤
            t + (D idx : Time) *
              ((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).pt r).env.ΔAC)

theorem onChainFreshFinal_iff (D R : {X : ℕ+ // DeepAdmits S A X} → Nat) :
    OnChainFreshFinal S A V cfg K D R ↔
      (DynamicPremises S A V cfg K → ∀ gst idx,
          (WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).Holds
          (fun r =>
            (WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).Healthy
                (shapeProgress (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg).shape))
                  V).toExternal K.toCapabilityContract.base gst r ∧
              Valset.FGObservationBudget _ ((AsChainShape.dynamicAdapter S cfg).interface) r ∧
              (WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).prog
                (shapeProgress (Shape.unweighted ((AsChainShape.dynamicAdapter S cfg).shape)) V)
                K.toCapabilityContract.base .final idx
                ((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).ready
                  K.toCapabilityContract.base gst r)
                ((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).pt r).horizon r)
          (fun r => ∀ (hn : 1 ≤ Fintype.card V) (v : V) (i : Nat) (t : Time),
            (WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).heal
              K.toCapabilityContract.base .final idx gst r ≤ t →
            i ≤ ((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).trace r).cuts →
            t + (R idx : Time) *
              ((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).pt r).env.ΔAC ≤
              ((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).trace r).cutTime i →
            ((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).pt r).Ready
              ((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).cDur
                K.toCapabilityContract.base r) v
              (((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).trace r).cutTime i) →
            ∃ (pre suf : List (FGBlock (Fintype.card V))) (Z : FGBlock (Fintype.card V))
              (u w : ChainState (Fintype.card V) CanonApp),
              (pre ++ [Z] ++ suf).map (·.root) =
                ((AsChainShape.dynamicAdapter S cfg).interface).readChain r .finalized v i ∧
              (∀ x ∈ pre ++ [Z] ++ suf, ∃ B ∈ ((r.2.stateBefore i v).st.1 hn).fg.toStore.tree,
                Store.blockView AsChainShape.encodeAC B = x) ∧
              replay { (S.params (Model.pubOf r.1) hn).toParams.fg with
                registry := canonicalRegistry _ cfg.epochOf } pre = some u ∧
              stateTransition { (S.params (Model.pubOf r.1) hn).toParams.fg with
                registry := canonicalRegistry _ cfg.epochOf } u Z = some w ∧
              u.h < w.h ∧
              t ≤ (S.params (Model.pubOf r.1) hn).toParams.slotTime (w.slots w.F) ∧
              (S.params (Model.pubOf r.1) hn).toParams.slotTime Z.slot ≤
                t + (D idx : Time) *
                  ((WSys ((AsChainShape.dynamicAdapter S cfg).shape) V).pt r).env.ΔAC)) :=
  Iff.rfl

end

end Consensus.Goldilocks.Dynasty

end
