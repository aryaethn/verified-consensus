module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Statements

@[expose] public section

namespace Consensus.Goldilocks.Dynasty
noncomputable section
open Shape
open Goldilocks.AsChainShape (Setup schema)

variable (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
  (cfg : AsChainShape.AdapterConfig V) (K : DynamicContract S A)

/-- Full chain-claim assembly, including weighted accountability, belongs to the endpoint. -/
def ChainClaims : Prop :=
  let F := AsChainShape.dynamicAdapter S cfg
  let base := K.toCapabilityContract.base
  DynamicPremises S A V cfg K →
    Valset.DynamicChainClaims F.shape F.interface base

def OutputValid : Prop :=
  let F := AsChainShape.dynamicAdapter S cfg
  (WSys F.shape V).HoldsAlways fun r =>
    ∀ cap g, schema.output cap = some g → Shape.OutputValid r.2 g

def Nested : Prop :=
  let F := AsChainShape.dynamicAdapter S cfg
  ∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → schema.output c₁ = some g₁ →
    schema.output c₂ = some g₂ → (WSys F.shape V).HoldsAlways fun r =>
      (chainTrace r.2).Nested g₁ g₂

def FinalMonotone : Prop :=
  let F := AsChainShape.dynamicAdapter S cfg
  ∀ g, schema.output .final = some g → (WSys F.shape V).HoldsAlways fun r =>
    (chainTrace r.2).Monotone g 0

/-- Common-source weighted accountability, with the original unconditional Holds excuse. -/
def Accountable : Prop :=
  let F := AsChainShape.dynamicAdapter S cfg
  let base := K.toCapabilityContract.base
  ∀ g, schema.output .final = some g → (WSys F.shape V).Holds (fun _ => True)
    (fun r => Valset.AccountablySafe _ F.interface r base.params.α g)

def HealthyLive : Prop :=
  let F := AsChainShape.dynamicAdapter S cfg
  let base := K.toCapabilityContract.base
  DynamicPremises S A V cfg K →
    let sys := WSys F.shape V
    ∀ cap g, schema.output cap = some g → ∀ idx gst, sys.Holds
      (fun r => sys.Healthy (shapeProgress (Shape.unweighted F.shape) V).toExternal base gst r ∧
        Valset.FGObservationBudget _ F.interface r ∧
        sys.prog (shapeProgress (Shape.unweighted F.shape) V) base cap idx
            (sys.ready base gst r)
          (sys.pt r).horizon r)
      (fun r => ProposalLiveReady r.2 (sys.cDur base r) g (sys.heal base cap idx gst r)
        (base.params.latency cap idx))

def SleepySafe : Prop :=
  let F := AsChainShape.dynamicAdapter S cfg
  let base := K.toCapabilityContract.base
  let sys := WSys F.shape V
  ∀ cap g, (cap = .available ∨ cap = .stable) → schema.output cap = some g → sys.Holds
    (fun r => sys.Sleepy (shapeProgress (Shape.unweighted F.shape) V).toExternal base r ∧
      Valset.PairBudget _ F.interface (sys.aheadDur base r) r)
    (fun r => (chainTrace r.2).ReadySafe (sys.cDur base r) g 0)

def SleepyLive : Prop :=
  let F := AsChainShape.dynamicAdapter S cfg
  let base := K.toCapabilityContract.base
  let sys := WSys F.shape V
  ∀ cap g, (cap = .available ∨ cap = .stable) → schema.output cap = some g →
    ∀ idx, sys.Holds
      (fun r => sys.Sleepy (shapeProgress (Shape.unweighted F.shape) V).toExternal base r ∧
        Valset.PairBudget _ F.interface (sys.aheadDur base r) r ∧
        sys.prog (shapeProgress (Shape.unweighted F.shape) V) base cap idx 0
            (sys.pt r).horizon r)
      (fun r => ProposalLiveReady r.2 (sys.cDur base r) g 0 (base.params.latency cap idx))

def HealedSafe : Prop :=
  let F := AsChainShape.dynamicAdapter S cfg
  let base := K.toCapabilityContract.base
  DynamicPremises S A V cfg K →
    let sys := WSys F.shape V
    ∀ cap g, (cap = .available ∨ cap = .stable) → schema.output cap = some g →
      ∀ idx gst, sys.Holds
        (fun r => sys.Healthy (shapeProgress (Shape.unweighted F.shape) V).toExternal base gst r
            ∧
          Valset.FGObservationBudget _ F.interface r ∧
          sys.prog (shapeProgress (Shape.unweighted F.shape) V) base cap idx
              (sys.ready base gst r)
            (sys.heal base cap idx gst r) r)
        (fun r => (chainTrace r.2).ReadySafe (sys.cDur base r) g (sys.heal base cap idx gst r))

def Persists : Prop :=
  let F := AsChainShape.dynamicAdapter S cfg
  let base := K.toCapabilityContract.base
  let sys := WSys F.shape V
  ∀ g, schema.output .stable = some g → ∀ T b₀ b₁, sys.Holds
    (fun r => sys.Outage (shapeProgress (Shape.unweighted F.shape) V).toExternal base T b₀ b₁
        r ∧
      Valset.PairBudget _ F.interface (sys.aheadDur base r) r)
    (fun r => (chainTrace r.2).ProtectedReadyFrom (sys.cDur base r) g
      (resilienceTarget schema g) T (sys.recoveryAt base b₁ r))

/-- A final read at least as fresh as the query, by one reserved final-latency
interval. The reader, cut, slot time, horizon and readiness are all actual run data. -/
def FinalProgress : Prop :=
  let F := AsChainShape.dynamicAdapter S cfg
  let base := K.toCapabilityContract.base
  DynamicPremises S A V cfg K →
    let sys := WSys F.shape V
    ∀ gst idx, sys.Holds
      (fun r => sys.Healthy (shapeProgress (Shape.unweighted F.shape) V).toExternal base gst r ∧
        Valset.FGObservationBudget _ F.interface r ∧
        sys.prog (shapeProgress (Shape.unweighted F.shape) V) base .final idx
            (sys.ready base gst r)
          (sys.pt r).horizon r)
      (fun r => ∀ t v i, sys.heal base .final idx gst r ≤ t →
        i ≤ (sys.trace r).cuts →
        t + (base.params.latency .final idx + 1 : Nat) * (sys.pt r).env.ΔAC ≤
          (sys.trace r).cutTime i →
        (sys.pt r).Ready (sys.cDur base r) v ((sys.trace r).cutTime i) →
        ∃ root ∈ F.interface.readChain r .finalized v i,
          t ≤ AsChainShape.blockTime S cfg.epochOf r root)

end
end Consensus.Goldilocks.Dynasty
end
