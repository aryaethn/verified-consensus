module
public import ConsensusLean.Spec.Problem.Valset.Binding

/-! # Optional validator-set correctness

Dynamic adoption, safety and same-run witnesses supplement stock correctness. -/

@[expose] public section
namespace Consensus.Valset
noncomputable section
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V]
variable {S : System V}

/-- One honest finalized inclusion starts the clock; it does not wait for all
readers to catch up. The instance proves finalLog is extracted from that read. -/
def Due (S : System V) (P : Policy (Slot V)) (I : Interface S) (g : S.schema.Id)
    (r : S.Run) (pre : CommittedLog) (x : Tx) (t k : Nat) : Prop :=
  k ≤ (S.trace r).cuts ∧ Fresh P pre x ∧
    ∃ v, (S.pt r).HonestAt v ((S.trace r).cutTime k) ∧
      pre ++ [.request x t] <+: I.finalLog r g v k

def deadline (S : System V) {Prog : Type} (K : Contract Prog) (P : Policy (Slot V))
    (Q : P.Serves) (D : Service K.Idx) (idx : K.Idx) (r : S.Run) (pre : CommittedLog) (x : Tx)
    (_t : Nat) (stable : Time) : Time :=
  stable + ((Q.baseDelay + (Q.backlog pre x + 1) * D.epochsPerChurnUnit idx) *
    D.epochDuration + D.epochDuration + D.adoptionHandoffs * D.handoffInterval idx : Nat) *
    (S.pt r).env.ΔAC + S.cDur K r
/-- Marker recurrence and faithful canonical stamps are NEW protocol obligations,
not assumed consequences of final transaction inclusion. A marker must be in
every ready reader's finalized log by H, even if no quorum test was performed.
The event time of each canonical entry is authenticated by the instance. -/
def HandoffLive (S : System V) (I : Interface S) {Prog : Type}
    (X : Progress S Prog) (K : Contract Prog) (D : Service K.Idx) : Prop :=
  ∀ g, S.schema.output .final = some g → ∀ idx gst,
    S.Holds (fun r => S.Healthy X.toExternal K gst r ∧ FGObservationBudget S I r ∧
      S.prog X K .final idx (S.ready K gst r) (S.pt r).horizon r)
    (fun r => ∀ k v i, k ≤ (S.trace r).cuts → i ≤ (S.trace r).cuts →
      S.heal K .final idx gst r ≤ (S.trace r).cutTime k →
      (S.trace r).cutTime k + (D.handoffInterval idx : Time) * (S.pt r).env.ΔAC ≤
        (S.trace r).cutTime i →
      (S.pt r).Ready (S.cDur K r) v ((S.trace r).cutTime i) →
      ∃ pre h f post, I.finalLog r g v i = pre ++ .handoff h f :: post ∧
        (S.trace r).cutTime k ≤ I.entryTime r (I.readChain r g v i) pre.length ∧
        f = I.entryFinalizedEpoch r (I.readChain r g v i) pre.length ∧
        (S.trace r).cutTime k ≤ I.entryFinalizedTime r (I.readChain r g v i) pre.length)

/-- A request has reached a qualifying, committed handoff on this source.
Unlike a free reflection predicate, this cannot be satisfied by cosmetic weights. -/
def Captured (P : Policy V) (Q : P.Serves) (pre : CommittedLog)
    (x : Tx) (t : Nat) (L : CommittedLog) : Prop :=
  ∃ mid h f suffix, pre ++ [.request x t] ++ mid ++ [.handoff h f] ++ suffix = L ∧
    Q.due pre x t ≤ h ∧ Q.finalizedGate x t ≤ f ∧
    Q.assigned (pre ++ [.request x t] ++ mid) x h f ∧
    (∀ before h' f' after, mid = before ++ .handoff h' f' :: after →
      ¬ Q.assigned (pre ++ [.request x t] ++ before) x h' f')

/-- Departures are effective at capture. An entrant needs a strictly later
handoff installing that exact capture; the current pop cannot activate itself. -/
def ExactCapture (P : Policy V) (Q : P.Serves) (pre : CommittedLog)
    (x : Tx) (t : Nat) (C : CommittedLog) : Prop :=
  ∃ pending h f, C = pre ++ [.request x t] ++ pending ++ [.handoff h f] ∧
    Q.due pre x t ≤ h ∧ Q.finalizedGate x t ≤ f ∧
    Q.assigned (pre ++ [.request x t] ++ pending) x h f ∧
    (∀ before h' f' after, pending = before ++ .handoff h' f' :: after →
      ¬ Q.assigned (pre ++ [.request x t] ++ before) x h' f')

def InstalledLater {P : Policy V} (Q : P.Serves) (C G : CommittedLog) : Prop :=
  ∃ mid h f suffix, C ++ mid ++ [.handoff h f] ++ suffix = G ∧
    Q.installation C (C ++ mid) h f

def Processed (P : Policy V) (Q : P.Serves) (pre : CommittedLog)
    (x : Tx) (t : Nat) (L : CommittedLog) (governing : CommittedLog := L) : Prop :=
  if P.departure x then Captured P Q pre x t L else
    ∃ C tail, ExactCapture P Q pre x t C ∧ C ++ tail = L ∧
      InstalledLater Q C governing ∧
      (¬ Q.superseded (pre ++ [.request x t]) x (L.drop (pre.length + 1)) →
        Q.reflects x (P.snapshot L).2)
/-- Adoption has no antecedent saying a quorum was tested. It constrains every
current governing table of each ready reader after max(stability, catch-up, heal)
plus the public rank-indexed delay. Historical tables need never change. -/
def Adoption (S : System V) (M : Policy (Slot V)) (Q : M.Serves) (I : Interface S)
    {Prog : Type} (X : Progress S Prog) (K : Contract Prog) (D : Service K.Idx) : Prop :=
  ∀ g, S.schema.output .final = some g → ∀ idx gst,
    S.Holds (fun r => S.Healthy X.toExternal K gst r ∧ FGObservationBudget S I r ∧
      S.prog X K .final idx (S.ready K gst r) (S.pt r).horizon r)
    (fun r => ∀ pre x t k, Due S M I g r pre x t k → ∀ v i,
      i ≤ (S.trace r).cuts → (S.pt r).Ready (S.cDur K r) v ((S.trace r).cutTime i) →
      deadline S K M Q D idx r pre x t
        (max ((S.trace r).cutTime k) (S.heal K .final idx gst r)) ≤ (S.trace r).cutTime i →
      ∀ s ∈ I.governing r v i,
        pre ++ [.request x t] <+: s.log ∧
        (Q.superseded (pre ++ [.request x t]) x (s.log.drop (pre.length + 1)) ∨
          Processed M Q pre x t s.log (I.commitLog r s.chain)))

/-- Same run witnesses actual authorized-request adoption, changed weights, and
the healthy regime with final progress. Nonconstancy of M alone is insufficient. -/
def Changes (S : System V) (M : Policy (Slot V)) (Q : M.Serves) (I : Interface S)
    {Prog : Type} (X : Progress S Prog) (K : Contract Prog) (r : S.Run) : Prop :=
  ∃ g idx gst v i j a b pre x t k,
    S.schema.output .final = some g ∧ S.Healthy X.toExternal K gst r ∧ FGObservationBudget S I r ∧
    S.prog X K .final idx (S.ready K gst r) (S.pt r).horizon r ∧
    Due S M I g r pre x t k ∧ i < k ∧ k ≤ j ∧ j ≤ (S.trace r).cuts ∧
    (S.pt r).Ready (S.cDur K r) v ((S.trace r).cutTime j) ∧
    a ∈ I.governing r v i ∧ b ∈ I.governing r v j ∧
    ¬ Processed M Q pre x t a.log (I.commitLog r a.chain) ∧
    Processed M Q pre x t b.log (I.commitLog r b.chain) ∧
    pre ++ [.request x t] <+: b.log ∧
    a.snapshot.weights ≠ b.snapshot.weights ∧
    ∃ suffix, b.log = pre ++ [.request x t] ++ suffix ∧
      (M.snapshot b.log).2 ≠ (M.snapshot (pre ++ suffix)).2

/-- Parameterize precisely the three changed regimes and accountability row.
All other Behaviour fields and timing/output quantifiers remain stock. -/
structure Rows (S : System V) {Prog : Type} (X : Progress S Prog) (K : Contract Prog)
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
structure WitnessRows (S : System V) {Prog : Type} (X : Progress S Prog) (K : Contract Prog)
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
structure Adequate (S : System V) {Prog : Type} (X : Progress S Prog) (I : Interface S)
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

/-- Dynamic correctness at one problem policy. Bind and integrity have no collision
escape. Accountability is unconditional on regimes, with the original Holds excuse.
Source authentication and test extraction remain instance obligations;
request authentication is not modelled. -/
structure DynamicBehaviour (S : System V) {Prog : Type} (X : Progress S Prog) (K : Contract Prog)
    (M : Policy (Slot V)) (Q : M.Serves) (I : Interface S) (D : Service K.Idx)
    (E : ExecutionData S) : Prop where
  final : (S.schema.output .final).isSome
  execution : ∃ B : ExecutionBinding S M I, B.toExecutionData = E
  /-- RequestIntegrity is a run-independent policy classification, not request
  authentication. ConsentedSubmitted is an environment convention no safety row
  consumes; budgets charge actual sets without assuming unforgeable requests.
  Tx is opaque, there is no engine request verifier, and signed is not Pinned. -/
  integrity : S.Holds (ConsentedSubmitted S M I) (fun _ => RequestIntegrity M E)
  reads : S.HoldsAlways (ReadBinding S I)
  paths : S.HoldsAlways (PathBinding S I)
  stamps : ∀ gst, S.Holds
    (fun r => S.Healthy X.toExternal K gst r ∧ FGObservationBudget S I r)
    (FaithfulStamps S I D)
  bind : S.HoldsAlways (Bind S M I)
  rows : Rows S X K (fun r g => AccountablySafe S M I r K.params.α g)
    (fun gst r => S.Healthy X.toExternal K gst r ∧ FGObservationBudget S I r)
    (fun r => S.Sleepy X.toExternal K r ∧ PairBudget S I (S.aheadDur K r) r)
    (fun T b₀ b₁ r => S.Outage X.toExternal K T b₀ b₁ r ∧ PairBudget S I (S.aheadDur K r) r)
  handoffLive : HandoffLive S I X K D
  adoption : Adoption S M Q I X K D

structure DynamicCorrect (S : System V) {Prog : Type} (X : Progress S Prog) (K : Contract Prog)
    (M : Policy (Slot V)) (Q : M.Serves) (I : Interface S) (D : Service K.Idx)
    (E : ExecutionData S) : Prop
    extends DynamicBehaviour S X K M Q I D E where
  adequate : Adequate S X I
  realizable : K.params.Room (Fintype.card V) →
    WitnessRows S X K (FGObservationBudget S I) (fun r => PairBudget S I (S.aheadDur K r) r)
  changes : K.params.Room (Fintype.card V) →
    ∃ r, S.Valid r ∧ ¬ S.Excuse r ∧ Changes S M Q I X K r

/-- A fixed implementation for each policy in the advertised class. M is an
argument of the headline, never selected by a run. Reindexing/equivariance is an
L1 obligation when this per-population contract is lifted to a family. -/
structure Implementation (V : Type) [Fintype V] [DecidableEq V] (Prog : Type) where
  system : Policy (Slot V) → System V
  progress : (M : Policy (Slot V)) → Progress (system M) Prog
  interface : (M : Policy (Slot V)) → Interface (system M)
  execution : (M : Policy (Slot V)) → ExecutionData (system M)
  /-- Historical PackagingExperiment only; current headlines use CapabilityContract.service. -/
  service : Service ℕ+
/-- No ignored branch arguments: static and dynamic are distinct claims. -/
inductive Claim (V : Type) [Fintype V] [DecidableEq V] (Prog : Type) where
  | static (system : System V) (progress : Progress system Prog)
  | dynamic (supported : Advertisement V) (implementation : Implementation V Prog)

def CorrectProtocol {Prog : Type} (K : CapabilityContract Prog) : Claim V Prog → Prop
  | .static S X => K.advertisement V = none ∧
      UnitWeights S ∧ Consensus.CorrectProtocol S X K.base
  | .dynamic C F => K.advertisement V = some C ∧ ∀ M, ∀ h : M ∈ C.supports,
      DynamicCorrect (F.system M) (F.progress M) K.base M (C.serves M h)
        (F.interface M) K.service (F.execution M)

/-- Restriction applies to behaviour, not to the witnesses or adequacy. -/
def DynamicCorrectOn (S : System V) {Prog : Type} (X : Progress S Prog)
    (K : CapabilityContract Prog) (M : Policy (Slot V)) (Q : M.Serves)
    (I : Interface S) (E : ExecutionData S) (R : EnvPoint V → Prop) : Prop :=
  DynamicBehaviour (S.restrict fun r => R (S.pt r))
    (X.restrict fun r => R (S.pt r)) K.base M Q
    (I.restrict fun r => R (S.pt r)) K.service (E.restrict fun r => R (S.pt r)) ∧
  Adequate S X I ∧ (K.base.params.Room (Fintype.card V) →
    WitnessRows S X K.base (FGObservationBudget S I)
      (fun r => PairBudget S I (S.aheadDur K.base r) r) ∧
    ∃ r, S.Valid r ∧ ¬ S.Excuse r ∧ Changes S M Q I X K.base r)

def CorrectProtocolOn {Prog : Type} (K : CapabilityContract Prog)
    (R : EnvPoint V → Prop) : Claim V Prog → Prop
  | .static S X => K.advertisement V = none ∧
      UnitWeights S ∧ Consensus.CorrectProtocolOn S X K.base R
  | .dynamic C F => K.advertisement V = some C ∧ ∀ M, ∀ h : M ∈ C.supports,
      DynamicCorrectOn (F.system M) (F.progress M) K M (C.serves M h) (F.interface M)
        (F.execution M) R

end
end Consensus.Valset
end
