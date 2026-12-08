module
public import ConsensusLean.Dynamic.Spec.Binding

/-! # Optional validator-set correctness

Change liveness, applied-set safety and same-run witnesses supplement stock correctness. -/

@[expose] public section
namespace Consensus.Valset
noncomputable section
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V]
variable {S : WSystem V}

/-- The change deadline: `start` plus the advertised change latency and the catch-up time.
The latency is the public per-mechanism number of `Service.changeLatency`. -/
def deadline (S : WSystem V) {Prog : Type} (K : Contract Prog) (D : Service K.Idx)
    (idx : K.Idx) (r : S.Run) (start : Time) : Time :=
  start + (D.changeLatency idx : Time) * (S.pt r).env.ΔAC + S.cDur K r

/-- Change liveness. In healthy, FG-budgeted runs with final progress, take the request at
index `j` of an honest reader's finalized log at cut `k`. From `max(cutTime k, heal)` plus
the advertised latency on, every governing table of every ready reader extends that log
prefix and applies occurrence `j`. Index `j` names the same occurrence on every reader,
since finalized logs extend each other. -/
def ChangeLiveness (S : WSystem V) (I : Interface S) {Prog : Type}
    (X : Progress S.toSystem Prog) (K : Contract Prog) (D : Service K.Idx) : Prop :=
  ∀ g, S.schema.output .final = some g → ∀ idx gst,
    S.Holds (fun r => S.Healthy X.toExternal K gst r ∧ FGObservationBudget S I r ∧
      OwnerSubmitted S I r ∧ S.prog X K .final idx (S.ready K gst r) (S.pt r).horizon r)
    (fun r => ∀ u k j, k ≤ (S.trace r).cuts →
      (S.pt r).HonestAt u ((S.trace r).cutTime k) →
      IsRequestAt (Fintype.card V) (I.finalLog r g u k) j →
      ∀ v i, i ≤ (S.trace r).cuts → (S.pt r).Ready (S.cDur K r) v ((S.trace r).cutTime i) →
      deadline S K D idx r (max ((S.trace r).cutTime k) (S.heal K .final idx gst r)) ≤
        (S.trace r).cutTime i →
      ∀ s ∈ I.governing r v i, (I.finalLog r g u k).take (j + 1) <+: s.log ∧ j ∈ s.applied)

/-- Non-vacuity on one run: healthy, FG-budgeted, owner-submitted and progressing, with a
fresh deposit of positive amount finalized by an honest reader, whose occurrence a ready
reader's governing table extends and applies at a cut after its deadline. -/
def DepositRealized (S : WSystem V) (I : Interface S) {Prog : Type}
    (X : Progress S.toSystem Prog) (K : Contract Prog) (D : Service K.Idx) (r : S.Run) : Prop :=
  ∃ g idx gst u k j x t q v i s,
    S.schema.output .final = some g ∧ S.Healthy X.toExternal K gst r ∧
    FGObservationBudget S I r ∧ OwnerSubmitted S I r ∧
    S.prog X K .final idx (S.ready K gst r) (S.pt r).horizon r ∧
    k ≤ (S.trace r).cuts ∧ (S.pt r).HonestAt u ((S.trace r).cutTime k) ∧
    (I.finalLog r g u k)[j]? = some (.request x t) ∧
    Request.decode (Fintype.card V) x = some q ∧ (∃ a, 0 < a ∧ q.kind = .deposit a) ∧
    (∀ j' < j, ∀ x' t' q', (I.finalLog r g u k)[j']? = some (.request x' t') →
      Request.decode (Fintype.card V) x' = some q' → (q'.owner, q'.nonce) ≠ (q.owner, q.nonce)) ∧
    i ≤ (S.trace r).cuts ∧ (S.pt r).Ready (S.cDur K r) v ((S.trace r).cutTime i) ∧
    deadline S K D idx r (max ((S.trace r).cutTime k) (S.heal K .final idx gst r)) ≤
      (S.trace r).cutTime i ∧
    s ∈ I.governing r v i ∧ (I.finalLog r g u k).take (j + 1) <+: s.log ∧ j ∈ s.applied

/-- Parameterize precisely the three changed regimes and accountability row.
All other Behaviour fields and timing/output quantifiers remain stock. -/
structure Rows (S : WSystem V) {Prog : Type} (X : Progress S.toSystem Prog) (K : Contract Prog)
    (accountable : S.Run → S.schema.Id → Prop)
    (healthy : Time → S.Run → Prop) (sleepy : S.Run → Prop)
    (outage : Time → Time → Time → S.Run → Prop) : Prop where
  laws : S.Laws
  admissible : K.params.Admissible
  serves : S.schema.Serves
  nonFraming : S.HoldsAlways S.NonFraming
  nested : ∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → S.schema.output c₁ = some g₁ →
    S.schema.output c₂ = some g₂ → S.HoldsAlways (fun r => (S.trace r).Nested g₁ g₂)
  finalMonotone : ∀ g, S.schema.output .final = some g →
    S.HoldsAlways (fun r => (S.trace r).Monotone g 0)
  finalAccountable : ∀ g, S.schema.output .final = some g →
    S.Holds (fun _ => True) (fun r => accountable r g)
  healthyLive : ∀ cap g, S.schema.output cap = some g → ∀ i gst, S.Holds
    (fun r => healthy gst r ∧ S.prog X K cap i (S.ready K gst r) (S.pt r).horizon r)
    (fun r => (S.trace r).TxLive (S.cDur K r) g (S.heal K cap i gst r) (S.lat K cap i r))
  sleepySafe : ∀ cap g, (cap = .available ∨ cap = .stable) → S.schema.output cap = some g →
    S.Holds sleepy (fun r => (S.trace r).ReadySafe (S.cDur K r) g 0)
  sleepyLive : ∀ cap g, (cap = .available ∨ cap = .stable) → S.schema.output cap = some g →
    ∀ i, S.Holds (fun r => sleepy r ∧ S.prog X K cap i 0 (S.pt r).horizon r)
      (fun r => (S.trace r).TxLive (S.cDur K r) g 0 (S.lat K cap i r))
  healedSafe : ∀ cap g, (cap = .available ∨ cap = .stable) → S.schema.output cap = some g →
    ∀ i gst, S.Holds
      (fun r => healthy gst r ∧ S.prog X K cap i (S.ready K gst r) (S.heal K cap i gst r) r)
      (fun r => (S.trace r).ReadySafe (S.cDur K r) g (S.heal K cap i gst r))
  persists : ∀ g, S.schema.output .stable = some g → ∀ T b₀ b₁,
    S.Holds (outage T b₀ b₁) (fun r => (S.trace r).ProtectedReadyFrom (S.cDur K r) g
      (resilienceTarget S.schema g) T (S.recoveryAt K b₁ r))

/-- The seven existing witness clauses, adding the budget on the very same run.
`activity` is the L2 ProgressActive predicate (True at L0), not another witness.
No no-whale hypothesis is added to correctness. -/
structure WitnessRows (S : WSystem V) {Prog : Type} (X : Progress S.toSystem Prog)
    (K : Contract Prog)
    (HB PB : S.Run → Prop)
    (activity : Capability → K.Idx → Time → S.Run → Prop := fun _ _ _ _ => True) : Prop where
  sleepy : ∀ cap i (a b : Time), 1 < a → 1 < b →
    ∃ r, S.WitnessAt a b r ∧ S.SleepyLive X K cap i r ∧ PB r ∧ activity cap i 0 r
  healthy : ∀ cap i (a b gst : Time), 1 < a → 1 < b →
    b ≤ (K.params.fgDelay : Time) * a → 0 ≤ gst →
    ∃ r, S.WitnessAt a b r ∧ S.HealthyLive X K cap i gst r ∧ HB r ∧
      activity cap i (S.ready K gst r) r ∧
      SafeActive (S.cDur K r) (S.heal K cap i gst r) (S.pt r)
  sleepyStress : ∀ cap, (cap = .available ∨ cap = .stable) → (S.schema.output cap).isSome →
    ∀ k : Nat, 2 ≤ k → K.params.θ * ((k : ℚ) + 1) < (k : ℚ) →
    ∃ i, ∀ a b : Time, 1 < a → 1 < b →
      ∃ r, S.WitnessAt a b r ∧ S.SleepyLive X K cap i r ∧ PB r ∧
        activity cap i 0 r ∧ (S.pt r).AwakeAtMost k
  outage : ∀ (a b : Time) (k : Nat), 1 < a → 1 < b →
    ∃ r T b₀ b₁, S.WitnessAt a b r ∧ S.Outage X.toExternal K T b₀ b₁ r ∧ PB r ∧
      OutageActive (S.cDur K r) ((K.params.recovery : Time) * a) T b₀ b₁ (S.pt r) ∧
      (k : Time) * a ≤ T
  sleepyGrowth : ∀ cap i (a b : Time), 1 < a → 1 < b →
    ∃ r, S.Valid r ∧ ¬ S.Excuse r ∧ (S.pt r).env.ΔAC = a ∧ (S.pt r).env.ΔFG = b ∧
      S.SleepyLive X K cap i r ∧ PB r ∧ activity cap i 0 r ∧
      GrowthActive (S.cDur K r) 0 (S.lat K cap i r) (S.pt r)
  healthyGrowth : ∀ cap i (a b gst : Time), 1 < a → 1 < b →
    b ≤ (K.params.fgDelay : Time) * a → 0 ≤ gst →
    ∃ r, S.Valid r ∧ ¬ S.Excuse r ∧ (S.pt r).env.ΔAC = a ∧ (S.pt r).env.ΔFG = b ∧
      S.HealthyLive X K cap i gst r ∧ HB r ∧ activity cap i (S.ready K gst r) r ∧
      GrowthActive (S.cDur K r) (S.heal K cap i gst r) (S.lat K cap i r) (S.pt r)
  outageGrowth : ∀ (a b : Time) (k : Nat), 1 < a → 1 < b →
    ∃ r T b₀ b₁ u κ, S.Valid r ∧ ¬ S.Excuse r ∧ (S.pt r).env.ΔAC = a ∧
      (S.pt r).env.ΔFG = b ∧ S.Outage X.toExternal K T b₀ b₁ r ∧ PB r ∧
      OutageActive (S.cDur K r) ((K.params.recovery : Time) * a) T b₀ b₁ (S.pt r) ∧
      (k : Time) * a ≤ T ∧ (S.pt r).Ready (S.cDur K r) u T ∧ T < κ ∧
      u ∈ (S.pt r).faultyAt κ ∧ ∃ w t, S.recoveryAt K b₁ r ≤ t ∧ t ≤ (S.pt r).horizon ∧
        κ ≤ t ∧ (S.pt r).Ready (S.cDur K r) w t

/-- Preservation on the SAME prefix witness as reads, log, evidence and selection.
Dynamic adequacy needs this stronger prefix interface; a detached second witness
is insufficient. Stock adequacy is used verbatim when the capability is absent. -/
structure Adequate (S : WSystem V) {Prog : Type} (X : Progress S.toSystem Prog) (I : Interface S)
    extends S.Adequate X where
  prefixClosedObserved : ∀ r, S.Valid r → ∀ b : Time, 0 ≤ b → b ≤ (S.pt r).horizon →
    ∃ r', S.Valid r' ∧ (S.trace r').PrefixOf (S.trace r) b ∧
      I.runKey r' = I.runKey r ∧
      (∀ v i, i ≤ (S.trace r').cuts → S.view r' v i = S.view r v i ∧
        S.weights r' v i = S.weights r v i ∧ I.governing r' v i = I.governing r v i ∧
        I.tests r' v i = I.tests r v i ∧
        (∀ g, I.finalLog r' g v i = I.finalLog r g v i ∧
          I.readChain r' g v i = I.readChain r g v i ∧
          ∀ j, j < (I.finalLog r g v i).length →
            I.entryTime r' (I.readChain r g v i) j =
              I.entryTime r (I.readChain r g v i) j) ∧
        (∀ g s, I.onReadPath r' g v i s ↔ I.onReadPath r g v i s) ∧
        (∀ s, s ∈ I.governing r v i ∨ (∃ g, I.onReadPath r g v i s) ∨
          (∃ a b, (a, b) ∈ I.tests r v i ∧ (s = a ∨ s = b)) →
          (I.authentic r' s ↔ I.authentic r s))) ∧
      (∀ L, (∃ g v i, i ≤ (S.trace r').cuts ∧ L <+: I.readChain r g v i) ∨
        (∃ v i a c, i ≤ (S.trace r').cuts ∧ (a, c) ∈ I.tests r v i ∧
          (L <+: a.chain ∨ L <+: c.chain)) →
        I.commitLog r' L = I.commitLog r L ∧ I.transactions r' L = I.transactions r L) ∧
      (S.log r').AgreesUpTo (S.log r) b ∧ (S.Excuse r' → S.Excuse r) ∧
      (∀ π c s t, t ≤ b → X.holds π c s t (S.pt r) (X.ext r) →
        X.holds π c s t (S.pt r') (X.ext r')) ∧
      ∀ t, X.selected (S.pt r').env (X.ext r') t = X.selected (S.pt r).env (X.ext r) t

/-- Dynamic correctness of one implementation. Bind, read and path bindings
use the standard collision excuse, as does integrity.
Accountability is unconditional on regimes, with the original Holds excuse.
Source authentication and test extraction remain instance obligations;
request authentication is not modelled. A static protocol claims the stock contract
instead, with no change liveness. -/
structure DynamicBehaviour (S : WSystem V) {Prog : Type} (X : Progress S.toSystem Prog)
    (K : Contract Prog) (I : Interface S) (D : Service K.Idx)
    (E : ExecutionData S) : Prop where
  final : (S.schema.output .final).isSome
  execution : ∃ B : ExecutionBinding S I, B.toExecutionData = E
  /-- ConsentedSubmitted is an environment convention no safety row consumes; budgets
  charge actual sets without assuming unforgeable requests. Tx is opaque, there is no
  engine request verifier, and signed is not Pinned. -/
  integrity : S.Holds (ConsentedSubmitted S I) (fun _ => RequestIntegrity E)
  reads : S.Holds (fun _ => True) (ReadBinding S I)
  paths : S.Holds (fun _ => True) (PathBinding S I)
  stamps : ∀ gst, S.Holds
    (fun r => S.Healthy X.toExternal K gst r ∧ FGObservationBudget S I r)
    (FaithfulStamps S I D)
  bind : S.Holds (fun _ => True) (Bind S I)
  rows : Rows S X K (fun r g => AccountablySafe S I r K.params.α g)
    (fun gst r => S.Healthy X.toExternal K gst r ∧ FGObservationBudget S I r ∧
      OwnerSubmitted S I r)
    (fun r => S.Sleepy X.toExternal K r ∧ PairBudget S I (S.aheadDur K r) r ∧
      OwnerSubmitted S I r)
    (fun T b₀ b₁ r => S.Outage X.toExternal K T b₀ b₁ r ∧ PairBudget S I (S.aheadDur K r) r ∧
      OwnerSubmitted S I r)
  changeLiveness : ChangeLiveness S I X K D

structure DynamicCorrect (S : WSystem V) {Prog : Type} (X : Progress S.toSystem Prog)
    (K : Contract Prog) (I : Interface S) (D : Service K.Idx)
    (E : ExecutionData S) : Prop
    extends DynamicBehaviour S X K I D E where
  adequate : Adequate S X I
  realizable : K.params.Room (Fintype.card V) →
    WitnessRows S X K (fun r => FGObservationBudget S I r ∧ OwnerSubmitted S I r)
      (fun r => PairBudget S I (S.aheadDur K r) r ∧ OwnerSubmitted S I r)
  nonVacuous : K.params.Room (Fintype.card V) →
    ∃ r, S.Valid r ∧ ¬ S.Excuse r ∧ DepositRealized S I X K D r

/-- One fixed implementation. Reindexing/equivariance is an L1 obligation when this
per-population contract is lifted to a family. -/
structure Implementation (V : Type) [Fintype V] [DecidableEq V] (Prog : Type) where
  system : WSystem V
  progress : Progress system.toSystem Prog
  interface : Interface system
  execution : ExecutionData system

/-- The dynamic claim has no static capability branch. -/
inductive Claim (V : Type) [Fintype V] [DecidableEq V] (Prog : Type) where
  | dynamic (implementation : Implementation V Prog)

def CorrectProtocol {Prog : Type} (K : CapabilityContract Prog) : Claim V Prog → Prop
  | .dynamic F => DynamicCorrect F.system F.progress K.base F.interface K.service F.execution

/-- Restriction applies to behaviour, not to the witnesses or adequacy. -/
def DynamicCorrectOn (S : WSystem V) {Prog : Type} (X : Progress S.toSystem Prog)
    (K : CapabilityContract Prog) (I : Interface S) (E : ExecutionData S)
    (R : EnvPoint V → Prop) : Prop :=
  DynamicBehaviour (S.restrict fun r => R (S.pt r))
    (X.restrict fun r => R (S.pt r)) K.base
    (I.restrict fun r => R (S.pt r)) K.service (E.restrict fun r => R (S.pt r)) ∧
  Adequate S X I ∧ (K.base.params.Room (Fintype.card V) →
    WitnessRows S X K.base (fun r => FGObservationBudget S I r ∧ OwnerSubmitted S I r)
      (fun r => PairBudget S I (S.aheadDur K.base r) r ∧ OwnerSubmitted S I r) ∧
    ∃ r, S.Valid r ∧ ¬ S.Excuse r ∧ DepositRealized S I X K.base K.service r)

def CorrectProtocolOn {Prog : Type} (K : CapabilityContract Prog)
    (R : EnvPoint V → Prop) : Claim V Prog → Prop
  | .dynamic F => DynamicCorrectOn F.system F.progress K F.interface F.execution R

end
end Consensus.Valset
end
