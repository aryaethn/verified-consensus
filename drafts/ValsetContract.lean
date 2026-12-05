module
public import ConsensusLean.Spec.Problem.CorrectProtocol
public import ConsensusLean.Statements.Review
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity

/-! READY FOR DELTA REVIEW: isolated draft, not a certified statement.
The abstract authentication and certificate predicates are instance proof obligations,
not evidence that any current implementation satisfies them. -/

-- Keep the isolated contract and its review controls together outside all libraries.
set_option linter.style.longFile 2700

@[expose] public section

namespace Consensus.Draft.Valset

noncomputable section
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V]
variable {S : System V}

structure Service where
  epochDuration : Nat
  epochDuration_pos : 0 < epochDuration
  handoffInterval : Nat
  handoffInterval_pos : 0 < handoffInterval
  /-- Capture, install, then retire the previous governor. -/
  adoptionHandoffs : Nat
  adoptionHandoffs_ge_three : 3 ≤ adoptionHandoffs
  adoptionHandoffs_le_three : adoptionHandoffs ≤ 3
  /-- Public per-unit allowance covers gate waiting AND FIFO service. -/
  epochsPerChurnUnit : Nat
  epochsPerChurnUnit_pos : 0 < epochsPerChurnUnit

/-- Requests precede the marker of the same block. Epoch stamps and finality
markers are committed inputs, not inferred from the plain request ledger. -/
inductive Entry where
  | request (tx : Tx) (epoch : Nat)
  | handoff (epoch finalizedEpoch : Nat)
  deriving DecidableEq

abbrev CommittedLog := List Entry

def Entry.epoch : Entry → Nat
  | .request _ t => t
  | .handoff t _ => t

def EpochsThrough (L : CommittedLog) (t : Nat) : Prop := ∀ e ∈ L, e.epoch ≤ t

def LogOrdered (L : CommittedLog) : Prop := L.Pairwise (fun a b => a.epoch ≤ b.epoch)

theorem ordered_through (pre : CommittedLog) (x t : Nat)
    (h : LogOrdered (pre ++ [.request x t])) : EpochsThrough pre t := by
  have hp := List.pairwise_append.mp h
  intro e he
  exact hp.2.2 e he (.request x t) (by simp)

theorem ordered_request_prefix (before rest : CommittedLog) (y ty : Nat)
    (h : LogOrdered (before ++ .request y ty :: rest)) :
    LogOrdered (before ++ [.request y ty]) := by
  have hp : before ++ [.request y ty] <+: before ++ .request y ty :: rest :=
    ⟨rest, by simp⟩
  exact h.sublist hp.sublist

structure InstalledPair where
  previous : CommittedLog
  current : CommittedLog

def InstalledPair.logs (p : InstalledPair) : List CommittedLog := [p.previous, p.current]

def requestTx : Entry → Option Tx
  | .request x _ => some x
  | .handoff _ _ => none

/-- Problem-fixed policy. Authorization means verifiable owner consent for
debits/exits (a relay is allowed), and backing/authorization for deposits.
Replay keys contain the owner, so another owner's nonce cannot burn this
owner's authorization. Invalid inclusions do not burn a nonce. -/
structure Policy (V : Type) where
  State : Type
  init : State
  request : State → Tx → Nat → State
  handoff : State → Nat → Nat → State
  /-- `handoff` pops and captures; `activate` then activates the rotated entrants. -/
  departure : Tx → Prop := fun _ => True
  rotate : State → Nat → Nat → State := fun s _ _ => s
  activate : State → Nat → Nat → State := fun s _ _ => s
  captured : State → Weight V
  authorized : Tx → Prop
  owner : Tx → Option V
  nonce : Tx → Nat
  ownerConsent : Tx → Prop := fun _ => False
  depositBacked : Tx → Prop := fun _ => False
  debit : Tx → Prop := fun _ => False
  deposit : Tx → Prop := fun _ => False
  inert : Tx → Prop := fun _ => True
  domain : Tx → Nat := fun _ => 0
  conflicts : Tx → Tx → Prop := fun _ _ => False
  /-- Capture-source logs currently installed for a candidate, in policy order.
  This excludes staged-next and retired tables; it is not chosen by the node. -/
  installedPair : CommittedLog → InstalledPair

def Policy.installed (P : Policy V) (L : CommittedLog) : List CommittedLog :=
  (P.installedPair L).logs

def Policy.replayKey (P : Policy V) (x : Tx) : Option V × Nat :=
  (P.owner x, if (P.owner x).isSome then P.nonce x else x)

omit [Fintype V] [DecidableEq V] in
/-- The replay wrapper enforces authorization and exactly-once processing before
calling the policy. Tables therefore cannot be changed by forged requests. -/
def Policy.step (P : Policy V) (s : P.State × List (Option V × Nat)) :
    Entry → P.State × List (Option V × Nat) := by
  classical
  exact fun
  | .request x t => if P.authorized x ∧ P.replayKey x ∉ s.2 then
      (P.request s.1 x t, s.2 ++ [P.replayKey x]) else s
  | .handoff t f => (P.activate (P.rotate (P.handoff s.1 t f) t f) t f, s.2)

def Policy.replay (P : Policy V) (L : CommittedLog) : P.State × List (Option V × Nat) :=
  L.foldl P.step (P.init, [])

def markers (L : CommittedLog) : Nat :=
  (L.filter fun e => match e with | .handoff _ _ => true | _ => false).length

def Policy.snapshot (P : Policy V) (L : CommittedLog) : Nat × Weight V :=
  (markers L + 1, P.captured (P.replay L).1)

structure Policy.Admissible (P : Policy V) : Prop where
  positive : ∀ L, 0 < Fintype.card V → 0 < total (P.snapshot L).2
  frozen : ∀ s x t, P.captured (P.request s x t) = P.captured s

structure Policy.Integrity (M : Policy V) : Prop where
  authorization : ∀ x, M.authorized x →
    (M.debit x → M.ownerConsent x) ∧ (M.deposit x → M.depositBacked x ∨ M.ownerConsent x)
  classification : ∀ x, (M.debit x ∧ ¬ M.deposit x ∧ ¬ M.inert x) ∨
    (M.deposit x ∧ ¬ M.debit x ∧ ¬ M.inert x) ∨ (M.inert x ∧ ¬ M.debit x ∧ ¬ M.deposit x)
  inertUnauthorized : ∀ x, M.inert x → ¬ M.authorized x
  requestKind : ∀ x, M.authorized x →
    (M.debit x → M.departure x) ∧ (M.deposit x → ¬ M.departure x)
  nonceScope : ∀ x y, (M.owner x).isSome → M.owner x = M.owner y → M.nonce x = M.nonce y →
    M.domain x = M.domain y
  invalidNoop : ∀ s x t, ¬ M.authorized x → M.step s (.request x t) = s

/-- An occurrence is fresh and authenticated. Later conflicting owner requests
may supersede its effect, but cannot erase its processing. -/
def Fresh (P : Policy V) (pre : CommittedLog) (x : Tx) : Prop :=
  P.authorized x ∧ P.replayKey x ∉ (P.replay pre).2

/-- Backlog and churn are fixed policy data. Ceil division includes the request
itself; no request-rate premise or uniform deadline is smuggled in. Reflects is
policy semantics over the resulting state, not a protocol-chosen predicate. -/
structure Policy.Serves (P : Policy V) where
  /-- Inclusion-indexed upper bound, not an assignment of accrued credits.
  The actual service epoch is assigned only by a handoff's pop below. -/
  due : CommittedLog → Tx → Nat → Nat
  backlog : CommittedLog → Tx → Nat
  churn : Nat
  churn_pos : 0 < churn
  baseDelay : Nat
  reflects : Tx → Weight V → Prop
  /-- Semantic conflict, not merely a second operation by the same owner. -/
  conflicts : Tx → Tx → Prop := P.conflicts
  conflictsFixed : conflicts = P.conflicts := by rfl
  backlog_bound : ∀ pre x, backlog pre x ≤ pre.length
  /-- Deposits need inclusion finalized; exits may use 0. -/
  finalizedGate : Tx → Nat → Nat
  /-- Assignment happens at a concrete handoff, not at inclusion. -/
  assigned : CommittedLog → Tx → Nat → Nat → Prop
  /-- Installation is certified against policy selection in ServiceBinding. -/
  installation : CommittedLog → CommittedLog → Nat → Nat → Prop := fun _ _ _ _ => False
  superseded : CommittedLog → Tx → CommittedLog → Prop
  superseded_sound : ∀ context x L, superseded context x L →
    ∃ before y t after, L = before ++ .request y t :: after ∧
      Fresh P (context ++ before) y ∧ conflicts x y ∧
      (∃ v, P.owner x = some v) ∧ P.owner y = P.owner x ∧ P.nonce y ≠ P.nonce x
  fair : ∀ pre x t, Fresh P pre x → LogOrdered (pre ++ [.request x t]) →
    t ≤ due pre x t ∧ due pre x t ≤ t + baseDelay
  gate_le_due : ∀ pre x t, Fresh P pre x → finalizedGate x t ≤ due pre x t
  /-- Entrants become effective only when a later handoff installs their capture. -/
  entrantEffect : ∀ pre x t pending hc fc mid h f, ¬ P.departure x → Fresh P pre x →
    due pre x t ≤ hc → finalizedGate x t ≤ fc →
    assigned (pre ++ [.request x t] ++ pending) x hc fc →
    (∀ before h' f' after, pending = before ++ .handoff h' f' :: after →
      ¬ assigned (pre ++ [.request x t] ++ before) x h' f') →
    ¬ superseded (pre ++ [.request x t]) x pending →
    let C := pre ++ [.request x t] ++ pending ++ [.handoff hc fc]
    ¬ superseded C x mid → installation C (C ++ mid) h f →
    reflects x (P.snapshot C).2
  effect : ∀ pre x t mid h f, P.departure x →
    Fresh P pre x → due pre x t ≤ h → finalizedGate x t ≤ f →
    assigned (pre ++ [.request x t] ++ mid) x h f →
    (∀ before h' f' after, mid = before ++ .handoff h' f' :: after →
      ¬ assigned (pre ++ [.request x t] ++ before) x h' f') →
    ¬ superseded (pre ++ [.request x t]) x mid →
    reflects x (P.snapshot (pre ++ [.request x t] ++ mid ++ [.handoff h f])).2
  persists : ∀ L x suffix, reflects x (P.snapshot L).2 → ¬ superseded L x suffix →
    reflects x (P.snapshot (L ++ suffix)).2
  nonconstant : ∃ pre x t mid h f, Fresh P pre x ∧ due pre x t ≤ h ∧
    (P.snapshot (pre ++ [.request x t] ++ mid ++ [.handoff h f])).2 ≠
      (P.snapshot (pre ++ mid ++ [.handoff h f])).2

/-- Separate unit-cost no-accrual service profile. A late handoff still has ONE
budget; assigned due epochs cannot be cashed out together. A future accrual
profile must instead state and prove a balance conservation equation. -/
structure ServiceBinding (P : Policy V) (Q : P.Serves) (D : Service) where
  operationEffect : Tx → Weight V → Prop
  operationConflict : Tx → Tx → Prop
  queue : P.State → List Tx
  eligible : P.State → Nat → Nat → Tx → Bool
  popped : P.State → Nat → Nat → Finset Tx
  /-- Rotate frozen vectors after pop/capture, then activate the installed entrants. -/
  installedCapture : CommittedLog → CommittedLog → Nat → Nat → Prop
  installationExact : ∀ capture pre h f,
    Q.installation capture pre h f ↔ installedCapture capture pre h f
  installationSource : ∀ capture pre h f, installedCapture capture pre h f →
    capture <+: pre ∧ (∃ before hc fc, capture = before ++ [.handoff hc fc]) ∧
    capture ∈ P.installed (pre ++ [.handoff h f])
  selectedAfterInstall : ∀ L capture, capture ∈ P.installed L → capture ≠ [] →
    ∃ mid h f suffix, L = capture ++ mid ++ [.handoff h f] ++ suffix ∧
      installedCapture capture (capture ++ mid) h f
  /-- The next committed handoff installs this capture, regardless of intervening
  requests. HandoffLive supplies the wall-clock bound between these markers. -/
  installNext : ∀ pre hc fc mid h f,
    let C := pre ++ [.handoff hc fc]
    markers mid = 0 → EpochsThrough C h → EpochsThrough mid h →
    installedCapture C (C ++ mid) h f
  /-- After three later handoffs the old capture has retired. This never mutates
  the archived capture itself; InstalledLater retains its historical installation. -/
  retire : ∀ pre hc fc suffix,
    let C := pre ++ [.handoff hc fc]
    3 ≤ markers suffix → C ∉ P.installed (C ++ suffix)
  noGenesisAfterThree : ∀ L, 3 ≤ markers L → [] ∉ P.installed L
  rotationCaptured : ∀ s h f, P.captured (P.rotate s h f) = P.captured s
  activationCaptured : ∀ s h f, P.captured (P.activate s h f) = P.captured s
  rotationQueue : ∀ s h f, queue (P.rotate s h f) = queue s
  activationQueue : ∀ s h f, queue (P.activate s h f) = queue s
  /-- Public backlog allowance includes all earlier pending requests' gates and
  FIFO drain. It is not inferred from queue length alone. -/
  gateWait : CommittedLog → Tx → Nat → Nat
  gateWaitCovers : ∀ pre x t, Fresh P pre x → LogOrdered (pre ++ [.request x t]) →
    Q.due pre x t ≤ t + gateWait pre x t ∧
    ∀ before y ty after, pre = before ++ .request y ty :: after →
      Fresh P before y → y ∈ queue (P.replay pre).1 →
      Q.due before y ty ≤ t + gateWait pre x t ∧
      Q.finalizedGate y ty ≤ t + gateWait pre x t
  gateAndDrainBound : ∀ pre x t, Fresh P pre x → LogOrdered (pre ++ [.request x t]) →
    gateWait pre x t * D.epochDuration +
      ((Q.backlog pre x + Q.churn) / Q.churn) * D.handoffInterval ≤
    (Q.baseDelay + (Q.backlog pre x + 1) * D.epochsPerChurnUnit) * D.epochDuration
  assignment : ∀ pre x h f, Q.assigned pre x h f ↔ x ∈ popped (P.replay pre).1 h f
  queueInit : queue P.init = []
  queueAfterRequest : ∀ pre x t, Fresh P pre x →
    queue (P.request (P.replay pre).1 x t) = queue (P.replay pre).1 ++ [x]
  reflection : ∀ x w, Q.reflects x w ↔ operationEffect x w
  conflict : ∀ x y, Q.conflicts x y ↔ operationConflict x y
  rank : ∀ pre x, Fresh P pre x →
    Q.backlog pre x = (queue (P.replay pre).1).length
  queuedFresh : ∀ pre, (queue (P.replay pre).1).Nodup ∧
    ∀ x ∈ queue (P.replay pre).1, P.authorized x ∧
      ∃ before t after, pre = before ++ .request x t :: after ∧ Fresh P before x
  actualCapacity : ∀ pre h f, (popped (P.replay pre).1 h f).card ≤ Q.churn
  assignedGate : ∀ pre x t mid h f, Fresh P pre x →
    Q.assigned (pre ++ [.request x t] ++ mid) x h f →
    Q.due pre x t ≤ h ∧ Q.finalizedGate x t ≤ f
  workConserving : ∀ pre h f, (popped (P.replay pre).1 h f).card =
    min Q.churn ((queue (P.replay pre).1).takeWhile (eligible (P.replay pre).1 h f)).length
  gateReady : ∀ pre x t mid h f, Fresh P pre x → Q.due pre x t ≤ h →
    Q.finalizedGate x t ≤ f → x ∈ queue (P.replay (pre ++ [.request x t] ++ mid)).1 →
    eligible (P.replay (pre ++ [.request x t] ++ mid)).1 h f x = true
  queueAfterPop : ∀ pre h f,
    queue (P.handoff (P.replay pre).1 h f) =
      (queue (P.replay pre).1).drop (popped (P.replay pre).1 h f).card
  newlyReflectedOnlyPopped : ∀ pre h f x, P.departure x →
    ¬ operationEffect x (P.captured (P.replay pre).1) →
    operationEffect x (P.captured (P.handoff (P.replay pre).1 h f)) →
    x ∈ popped (P.replay pre).1 h f
  batchUnopposed : CommittedLog → Nat → Nat → Tx → Prop
  batchUnopposedExact : ∀ pre h f x, batchUnopposed pre h f x ↔
    ∀ before tx rest y ty after,
      pre = before ++ .request x tx :: rest ++ .request y ty :: after →
      y ∈ popped (P.replay pre).1 h f → Fresh P (before ++ [.request x tx] ++ rest) y →
      P.owner y = P.owner x → ¬ Q.conflicts x y
  popEffect : ∀ pre h f x, P.departure x → x ∈ popped (P.replay pre).1 h f →
    batchUnopposed pre h f x →
    operationEffect x (P.captured (P.handoff (P.replay pre).1 h f))
  departureWeight : ∀ pre h f x v, P.departure x → P.owner x = some v →
    x ∈ popped (P.replay pre).1 h f →
    batchUnopposed pre h f x →
    P.captured (P.handoff (P.replay pre).1 h f) v ≤
      P.captured (P.replay pre).1 v
  popOrder : ∀ pre h f, (popped (P.replay pre).1 h f).toList.Perm
    ((queue (P.replay pre).1).take (popped (P.replay pre).1 h f).card)

/-- The supported class is fixed before execution; it cannot be empty or advertise
a constant policy. The final output is required separately for every admitted M. -/
structure Advertisement (V : Type) [Fintype V] [DecidableEq V] where
  supports : Set (Policy V)
  nonempty : supports.Nonempty
  admissible : ∀ P ∈ supports, P.Admissible
  integrity : ∀ P ∈ supports, P.Integrity
  serves : ∀ P ∈ supports, P.Serves

/-- Timing and policy service semantics are fixed by the problem, not selected
by the implementation or a correctness proof. None advertises static only. -/
structure CapabilityContract (Prog : Type) where
  base : Contract Prog
  service : Service
  advertisement : (V : Type) → [Fintype V] → [DecidableEq V] →
    Option (Advertisement V) := fun _ => none
  serviceBinding : ∀ (V : Type) [Fintype V] [DecidableEq V] (C : Advertisement V),
    advertisement V = some C → ∀ M (h : M ∈ C.supports),
      Nonempty (ServiceBinding M (C.serves M h) service)

/-- S-FG builds a registry from this narrower interface. No full-block/FG-state
callback is allowed to affect policy replay except through committed entries. -/
structure FGPolicy (n : Nat) where
  policy : Policy (Fin n)
  decode : Nat → List Tx
  epochOf : Nat → Nat
  admissible : policy.Admissible

/-- Snapshot identity is S-L0's full (index, captureRoot, weights), not vector equality.
The source is authenticated *on the candidate chain*, before the quorum is used.
The instance defines root authentication, capture index and certificate ancestry. -/
structure Source (V : Type) where
  snapshot : Snapshot V
  chain : Ledger
  ledger : Ledger
  log : CommittedLog

/-- Full event identity retains the pre-state, both role sources, signer set,
and the pass/fail bit. Failed candidates never need own-read ancestry. -/
structure TestEvent (V : Type) where
  candidate : Ledger
  preState : CommittedLog
  previous : Source V
  current : Source V
  signers : Finset V
  passed : Bool

/-- Data extracted from actual execution, not freely chosen probes. `tests` is
complete for safety-relevant quorum tests (including failed tests and catch-up).
`governing` is the current table(s), never the archived certificate history or next.
Path ties include the earlier trigger when it certifies the current read. -/
structure Interface (S : System V) where
  governing : S.Run → V → Nat → Set (Source V)
  tests : S.Run → V → Nat → Set (Source V × Source V)
  events : S.Run → V → Nat → Set (TestEvent V)
  adoptedChain : S.Run → V → Nat → Ledger
  authentic : S.Run → Source V → Prop
  genesisRoot : Nat
  commitLog : S.Run → Ledger → CommittedLog
  finalLog : S.Run → S.schema.Id → V → Nat → CommittedLog
  /-- Full block-root chain, not its request projection: siblings with identical
  requests remain distinct inputs to commitLog. -/
  readChain : S.Run → S.schema.Id → V → Nat → List Nat
  transactions : S.Run → List Nat → Ledger
  /-- Actual inclusion time of the indexed log entry on this authenticated chain. -/
  entryTime : S.Run → List Nat → Nat → Time
  entryFinalizedEpoch : S.Run → List Nat → Nat → Nat
  entryFinalizedTime : S.Run → List Nat → Nat → Time
  onReadPath : S.Run → S.schema.Id → V → Nat → Source V → Prop

def Interface.restrict (I : Interface S) (R : S.Run → Prop) : Interface (S.restrict R) :=
  ⟨I.governing, I.tests, I.events, I.adoptedChain, I.authentic, I.genesisRoot,
    I.commitLog, I.finalLog, I.readChain,
    I.transactions, I.entryTime, I.entryFinalizedEpoch, I.entryFinalizedTime, I.onReadPath⟩

def Interface.atRun (I : Interface S) (r : S.Run) : Interface (S.atRun r) :=
  ⟨I.governing, I.tests, I.events, I.adoptedChain, I.authentic, I.genesisRoot,
    I.commitLog, I.finalLog, I.readChain,
    I.transactions, I.entryTime, I.entryFinalizedEpoch, I.entryFinalizedTime, I.onReadPath⟩

/-- Committed log extraction is bound to the exact read chain. The concrete
instance must additionally prove commitLog decodes every block's requests and
exactly the actual handoffs, and authentic authenticates its source root/index.
Those operational meanings cannot be proved from opaque L0 observations alone. -/
def ReadBinding (S : System V) (I : Interface S) (r : S.Run) : Prop :=
  ∀ g v i, i ≤ (S.trace r).cuts →
    I.finalLog r g v i = I.commitLog r (I.readChain r g v i) ∧
    (S.trace r).read g v i = (I.transactions r (I.readChain r g v i)).eraseDups

/-- Accountability provenance reuses L0 read histories; governing tables are a
different projection and are deliberately not identified with these archives. -/
def PathBinding (S : System V) (I : Interface S) (r : S.Run) : Prop :=
  ∀ g v i, i ≤ (S.trace r).cuts →
    (S.weights r v i).readSnapshots g =
      (fun s => s.snapshot) '' {s | I.onReadPath r g v i s} ∧
    ∀ s, I.onReadPath r g v i s → s.chain = I.readChain r g v i

/-- Approved transaction decoding of actual parent-linked blocks. Requests
precede a handoff in the same block; every payload transaction is retained. -/
structure Decoder where
  input : Nat → Nat
  parent : Nat → Nat
  slot : Nat → Nat
  epochOf : Nat → Nat
  marker : Nat → Option (Nat × Nat)
  decode : Nat → List Tx
  approved : ∀ input, decode input = Blocks.decodeTxs input

def Decoder.entries (D : Decoder) (root : Nat) : CommittedLog :=
  ((D.decode (D.input root)).map fun x => Entry.request x (D.epochOf (D.slot root))) ++
    ((D.marker root).toList.map fun hf => Entry.handoff hf.1 hf.2)

/-- Concrete model readers, fixed before a fidelity theorem is stated. -/
structure ExecutionData (S : System V) where
  /-- Root lookup depends on the run's fixed hash; payload decoding stays approved. -/
  decoder : S.Run → Decoder
  actualBlock : S.Run → Nat → Prop
  blockTime : S.Run → Nat → Time
  finalizedPrefix : S.Run → Nat → Ledger
  finalizedSlot : S.Run → Nat → Nat
  eligibleTest : S.Run → V → Nat → TestEvent V → Prop
  /-- The checkpoint authenticated by this certificate/acceptance or import,
  not an arbitrary prefix of its candidate. Fixed concrete extraction. -/
  acceptedCheckpoint : S.Run → V → Nat → TestEvent V → Option Ledger
  /-- Verifies a signature over the full request, owner and replay domain. -/
  signed : Tx → Option V → Nat → Prop

def ExecutionData.restrict (E : ExecutionData S) (P : S.Run → Prop) :
    ExecutionData (S.restrict P) where
  decoder := E.decoder
  actualBlock := E.actualBlock
  blockTime := E.blockTime
  finalizedPrefix := E.finalizedPrefix
  finalizedSlot := E.finalizedSlot
  eligibleTest := E.eligibleTest
  acceptedCheckpoint := E.acceptedCheckpoint
  signed := E.signed

def ExecutionData.atRun (E : ExecutionData S) (r : S.Run) : ExecutionData (S.atRun r) where
  decoder := E.decoder
  actualBlock := E.actualBlock
  blockTime := E.blockTime
  finalizedPrefix := E.finalizedPrefix
  finalizedSlot := E.finalizedSlot
  eligibleTest := E.eligibleTest
  acceptedCheckpoint := E.acceptedCheckpoint
  signed := E.signed

/-- Explicit environment convention standing in for request-signature
unforgeability in the transaction-only model; not a protocol obligation. -/
def ConsentedSubmitted (S : System V) (M : Policy V) (r : S.Run) : Prop :=
  ∀ g v i x, i ≤ (S.trace r).cuts →
    (S.pt r).HonestAt v ((S.trace r).cutTime i) → x ∈ (S.trace r).read g v i →
    M.authorized x → M.ownerConsent x →
    (∃ w, M.owner x = some w ∧ (S.pt r).HonestAt w ((S.trace r).cutTime i)) →
    (S.pt r).SubmittedToSome x ((S.trace r).cutTime i)

def RequestIntegrity (M : Policy V) (E : ExecutionData S) : Prop :=
  (∀ x, M.authorized x → M.debit x → E.signed x (M.owner x) (M.domain x)) ∧
  (∀ x, M.authorized x → M.ownerConsent x → E.signed x (M.owner x) (M.domain x)) ∧
  (∀ x, E.signed x (M.owner x) (M.domain x) → M.ownerConsent x)

/-- Predicates in this record are *instance obligations*. Their implementation
is the trusted concrete extraction, not freely chosen L0 observations. Both
failed and successful authenticated quorum tests are included; malformed checks
that fail before authentication are not eligible quorum tests. -/
structure ExecutionBinding (S : System V) (M : Policy V) (I : Interface S)
    extends ExecutionData S where
  extraction : ∀ r L, I.commitLog r L = L.flatMap (decoder r).entries ∧
    I.transactions r L = L.flatMap (fun root => (decoder r).decode ((decoder r).input root))
  requestProjection : ∀ r L, (I.commitLog r L).filterMap requestTx = I.transactions r L
  readBlocks : ∀ r g v i, S.Valid r → i ≤ (S.trace r).cuts →
    (∀ root ∈ I.readChain r g v i, actualBlock r root) ∧
    (∀ pair ∈ (I.readChain r g v i).zip (I.readChain r g v i).tail,
      (decoder r).parent pair.2 = pair.1)
  parentSlot : ∀ r b, actualBlock r b →
    (decoder r).slot ((decoder r).parent b) < (decoder r).slot b
  finalizedPrefixExact : ∀ r root candidate, actualBlock r root →
    candidate.getLast? = some root → (∀ b ∈ candidate, actualBlock r b) →
    (∀ pair ∈ candidate.zip candidate.tail, (decoder r).parent pair.2 = pair.1) →
    (candidate.head?.map (decoder r).parent = some I.genesisRoot) →
    (finalizedPrefix r root <+: candidate) ∧
    finalizedSlot r root =
      (decoder r).slot ((finalizedPrefix r root).getLastD I.genesisRoot)
  stamp : ∀ r root, actualBlock r root →
    ∀ h f, (decoder r).marker root = some (h, f) →
      h = (decoder r).epochOf ((decoder r).slot root) ∧
      f = (decoder r).epochOf (finalizedSlot r root)
  entryTimeExact : ∀ r L before root after j,
    L = before ++ root :: after → j < ((decoder r).entries root).length →
    I.entryTime r L ((before.flatMap (decoder r).entries).length + j) = blockTime r root
  entryFinalityExact : ∀ r L before root after j,
    L = before ++ root :: after → j < ((decoder r).entries root).length →
    I.entryFinalizedEpoch r L ((before.flatMap (decoder r).entries).length + j) =
      (decoder r).epochOf (finalizedSlot r root)
  entryFinalizedTimeExact : ∀ r L before root after j,
    L = before ++ root :: after → j < ((decoder r).entries root).length →
    I.entryFinalizedTime r L ((before.flatMap (decoder r).entries).length + j) =
      blockTime r ((finalizedPrefix r root).getLastD I.genesisRoot)
  epochsMonotone : ∀ r g v i, S.Valid r → i ≤ (S.trace r).cuts →
    (I.finalLog r g v i).Pairwise (fun a b => a.epoch ≤ b.epoch)
  eventsExact : ∀ r v i e, e ∈ I.events r v i ↔ eligibleTest r v i e
  eventWellFormed : ∀ r v i e, eligibleTest r v i e →
    e.previous.chain = e.candidate ∧ e.current.chain = e.candidate ∧
    e.preState = I.commitLog r e.candidate.dropLast ∧
    e.previous.log = (M.installedPair e.preState).previous ∧
    e.current.log = (M.installedPair e.preState).current ∧
    (e.passed = true ↔
      (0 < total e.previous.snapshot.weights ∧
        2 * total e.previous.snapshot.weights ≤ 3 * mass e.previous.snapshot.weights e.signers) ∧
      (0 < total e.current.snapshot.weights ∧
        2 * total e.current.snapshot.weights ≤ 3 * mass e.current.snapshot.weights e.signers)) ∧
    (∀ root ∈ e.candidate, actualBlock r root) ∧
    (∀ pair ∈ e.candidate.zip e.candidate.tail, (decoder r).parent pair.2 = pair.1)
  testsExact : ∀ r v i, I.tests r v i =
    (fun e => (e.previous, e.current)) '' I.events r v i
  /-- A final read is genesis or exactly the checkpoint authenticated by a
  passed certificate/acceptance (including authenticated import), not merely
  a prefix of some failed or unrelated-height test. -/
  readTestCoverage : ∀ r g v i, S.Valid r → i ≤ (S.trace r).cuts →
    (S.pt r).HonestAt v ((S.trace r).cutTime i) →
    S.schema.output .final = some g →
    I.readChain r g v i = [] ∨
    ∃ j e, j ≤ i ∧ e ∈ I.events r v j ∧ e.passed = true ∧
      acceptedCheckpoint r v j e = some (I.readChain r g v i) ∧
      I.readChain r g v i <+: e.candidate
  governingExact : ∀ r v i,
    (fun s => s.log) '' I.governing r v i =
      {L | L ∈ M.installed (I.commitLog r (I.adoptedChain r v i))} ∧
    ∀ s ∈ I.governing r v i, s.chain = I.adoptedChain r v i
  rootExact : ∀ r s, I.authentic r s →
    s.ledger <+: s.chain ∧ s.snapshot.captureRoot = s.ledger.getLastD I.genesisRoot
  /-- Explicit boot provenance: P0 is not the first captured table P1. -/
  provenance : ∀ r s, I.authentic r s →
    (s.snapshot.index = 0 ∧ s.ledger = [] ∧ s.log = [] ∧
      s.snapshot.weights = M.captured M.init) ∨
    ((s.snapshot.index, s.snapshot.weights) = M.snapshot s.log)

theorem event_observed {M : Policy V} {I : Interface S}
    (B : ExecutionBinding S M I) (r : S.Run) (v : V) (i : Nat)
    (e : TestEvent V) (h : B.eligibleTest r v i e) : e ∈ I.events r v i :=
  (B.eventsExact r v i e).2 h

theorem observed_event {M : Policy V} {I : Interface S}
    (B : ExecutionBinding S M I) (r : S.Run) (v : V) (i : Nat)
    (e : TestEvent V) (h : e ∈ I.events r v i) : B.eligibleTest r v i e :=
  (B.eventsExact r v i e).1 h

/-- Canonical stamp faithfulness is asserted, not assumed in Bind. An epoch
stamp's time interval contains the actual block time; finalized epoch never
exceeds current epoch. This is required in Healthy, where deadlines are promised. -/
def FaithfulStamps (S : System V) (I : Interface S) (D : Service) (r : S.Run) : Prop :=
  ∀ g v i, i ≤ (S.trace r).cuts → (S.pt r).HonestAt v ((S.trace r).cutTime i) →
    ∀ pre e post, I.finalLog r g v i = pre ++ e :: post →
      let epoch := match e with | .request _ t => t | .handoff t _ => t
      let τ := I.entryTime r (I.readChain r g v i) pre.length
      (epoch * D.epochDuration : Nat) * (S.pt r).env.ΔAC ≤ τ ∧
      τ < ((epoch + 1) * D.epochDuration : Nat) * (S.pt r).env.ΔAC ∧
      τ ≤ (S.trace r).cutTime i ∧
      (match e with | .handoff t f => f ≤ t | _ => True) ∧ EpochsThrough pre epoch

def Bound (P : Policy V) (I : Interface S) (r : S.Run) (s : Source V) : Prop :=
  (I.authentic r s ∧ s.log = I.commitLog r s.ledger ∧
    s.snapshot.captureRoot = s.ledger.getLastD I.genesisRoot) ∧ s.ledger <+: s.chain ∧
    ((s.snapshot.index = 0 ∧ s.log = [] ∧ s.ledger = [] ∧
      s.snapshot.weights = P.captured P.init) ∨
      (s.snapshot.index, s.snapshot.weights) = P.snapshot s.log) ∧
    0 < total s.snapshot.weights

/-- Installed-source selection closes the stale-genesis escape. Archived tests
remain valid when their *certified candidate* actually installs the old source. -/
def Installed (P : Policy V) (I : Interface S) (r : S.Run) (s : Source V) : Prop :=
  s.log ∈ P.installed (I.commitLog r s.chain)

/-- Both projections are exact. Completeness must be proved from the actual node
transition, not established by supplying empty tests. No own-read ancestry for tests. -/
def Bind (S : System V) (M : Policy V) (I : Interface S) (r : S.Run) : Prop :=
  ∀ v i, i ≤ (S.trace r).cuts → (S.pt r).HonestAt v ((S.trace r).cutTime i) →
    (I.governing r v i).Nonempty ∧
    (∀ s ∈ I.governing r v i, Bound M I r s ∧ Installed M I r s ∧
      s.chain = I.adoptedChain r v i) ∧
    (∀ a b, (a, b) ∈ I.tests r v i →
      Bound M I r a ∧ Bound M I r b ∧ a.chain = b.chain ∧
      a.log = (M.installedPair (I.commitLog r a.chain.dropLast)).previous ∧
      b.log = (M.installedPair (I.commitLog r a.chain.dropLast)).current) ∧
    (S.weights r v i).uses =
      (fun ab => (ab.1.snapshot, ab.2.snapshot)) '' I.tests r v i

def Below (w : Weight V) (faulty : Finset V) (f : ℚ) : Prop :=
  0 < total w ∧ (mass w faulty : ℚ) < f * (total w : ℚ)

/-- Charge all tests, including pre-GST ones, against faults at the horizon.
This is strictly stronger than a pointwise fault premise. Counted AC rows remain. -/
def HorizonBudget (S : System V) (I : Interface S) (r : S.Run) : Prop :=
  ∀ v i, i ≤ (S.trace r).cuts → (S.pt r).HonestAt v ((S.trace r).cutTime i) →
    ∀ a b, (a, b) ∈ I.tests r v i →
      Below a.snapshot.weights ((S.pt r).faultyAt (S.pt r).horizon) (1 / 3) ∧
      Below b.snapshot.weights ((S.pt r).faultyAt (S.pt r).horizon) (1 / 3)

/-- This is specifically the fixed one-third FG threshold, not a generic β
parameter. Cover governing and read-path tables even at cuts with no tests. -/
def FGObservationBudget (S : System V) (I : Interface S) (r : S.Run) : Prop :=
  HorizonBudget S I r ∧
    ∀ v i, i ≤ (S.trace r).cuts → (S.pt r).HonestAt v ((S.trace r).cutTime i) →
      ∀ s, s ∈ I.governing r v i ∨ (∃ g, I.onReadPath r g v i s) →
        Below s.snapshot.weights ((S.pt r).faultyAt (S.pt r).horizon) (1 / 3)

/-- At least one member has an honest signer in any two-thirds quorum.
`ahead` is public proof-required look-ahead; zero charges at consumption. -/
def PairBudget (S : System V) (I : Interface S) (ahead : Time) (r : S.Run) : Prop :=
  ∀ v i, i ≤ (S.trace r).cuts → (S.pt r).HonestAt v ((S.trace r).cutTime i) →
    ∀ a b, (a, b) ∈ I.tests r v i →
      Below a.snapshot.weights
        ((S.pt r).faultyAt ((S.pt r).lookAhead ahead ((S.trace r).cutTime i))) (2 / 3) ∨
      Below b.snapshot.weights
        ((S.pt r).faultyAt ((S.pt r).lookAhead ahead ((S.trace r).cutTime i))) (2 / 3)

/-- One positive authenticated indexed snapshot actually certifies both reads.
Evidence is already in the union of the views at the two read cuts. No regime. -/
def AccountablySafe (S : System V) (M : Policy V) (I : Interface S)
    (r : S.Run) (α : ℚ) (g : S.schema.Id) : Prop :=
  ∀ u i v j, i ≤ (S.trace r).cuts → j ≤ (S.trace r).cuts →
    (S.pt r).HonestAt u ((S.trace r).cutTime i) →
    (S.pt r).HonestAt v ((S.trace r).cutTime j) →
    Compatible ((S.trace r).read g u i) ((S.trace r).read g v j) ∨
    ∃ a b, Bound M I r a ∧ Bound M I r b ∧ a.snapshot = b.snapshot ∧
      a.ledger = b.ledger ∧
      a.chain = I.readChain r g u i ∧ b.chain = I.readChain r g v j ∧
      I.onReadPath r g u i a ∧ I.onReadPath r g v j b ∧
      (∃ k, k < (I.readChain r g u i).length ∧
        ¬ (I.readChain r g u i).take (k + 1) <+: I.readChain r g v j ∧
        a.log ∈ M.installed (I.commitLog r ((I.readChain r g u i).take k)) ∧
        ∃ c e, c ≤ i ∧ e ∈ I.events r u c ∧ e.passed = true ∧
          e.candidate = (I.readChain r g u i).take (k + 1) ∧
          e.preState = I.commitLog r ((I.readChain r g u i).take k) ∧
          ((e.previous.snapshot = a.snapshot ∧ e.previous.log = a.log) ∨
           (e.current.snapshot = a.snapshot ∧ e.current.log = a.log))) ∧
      (∃ k, k < (I.readChain r g v j).length ∧
        ¬ (I.readChain r g v j).take (k + 1) <+: I.readChain r g u i ∧
        b.log ∈ M.installed (I.commitLog r ((I.readChain r g v j).take k)) ∧
        ∃ c e, c ≤ j ∧ e ∈ I.events r v c ∧ e.passed = true ∧
          e.candidate = (I.readChain r g v j).take (k + 1) ∧
          e.preState = I.commitLog r ((I.readChain r g v j).take k) ∧
          ((e.previous.snapshot = b.snapshot ∧ e.previous.log = b.log) ∨
           (e.current.snapshot = b.snapshot ∧ e.current.log = b.log))) ∧
      α * (total a.snapshot.weights : ℚ) ≤
        (mass a.snapshot.weights
          (Finset.univ.filter fun x => S.convicts r (S.view r u i ∪ S.view r v j) x) : ℚ)

omit [Fintype V] [DecidableEq V] in
/-- Saturated take cannot invent a counting candidate after the last block,
even when the full divergent path installs the proposed source. -/
theorem accountability_end_not_candidate (M : Policy V) (I : Interface S)
    (r : S.Run) (path other : Ledger) (source : CommittedLog) :
    ¬ ∃ k, k = path.length ∧ k < path.length ∧
      ¬ path.take (k + 1) <+: other ∧ source ∈ M.installed (I.commitLog r (path.take k)) := by
  rintro ⟨k, rfl, h, _⟩
  exact (Nat.lt_irrefl _ h)

/-- One honest finalized inclusion starts the clock; it does not wait for all
readers to catch up. The instance proves finalLog is extracted from that read. -/
def Due (S : System V) (P : Policy V) (I : Interface S) (g : S.schema.Id)
    (r : S.Run) (pre : CommittedLog) (x : Tx) (t k : Nat) : Prop :=
  k ≤ (S.trace r).cuts ∧ Fresh P pre x ∧
    ∃ v, (S.pt r).HonestAt v ((S.trace r).cutTime k) ∧
      pre ++ [.request x t] <+: I.finalLog r g v k

def deadline (S : System V) {Prog : Type} (K : Contract Prog) (P : Policy V)
    (Q : P.Serves) (D : Service) (r : S.Run) (pre : CommittedLog) (x : Tx)
    (_t : Nat) (stable : Time) : Time :=
  stable + ((Q.baseDelay + (Q.backlog pre x + 1) * D.epochsPerChurnUnit) *
    D.epochDuration + D.epochDuration + D.adoptionHandoffs * D.handoffInterval : Nat) *
    (S.pt r).env.ΔAC + S.cDur K r

/-- Full-epoch slack covers a request included anywhere in its stamped epoch.
This converts clocks only; finality recurrence is a separate obligation. -/
theorem epoch_clock (t due E : Nat) (Δ stable : Time) (ht : t ≤ due)
    (hs : (t * E : Nat) * Δ ≤ stable) :
    ((due + 1) * E : Nat) * Δ ≤ stable + ((due - t) * E + E : Nat) * Δ := by
  have hn : (due + 1) * E = t * E + ((due - t) * E + E) := by
    have he := congrArg (fun n => n * E) (Nat.sub_add_cancel ht)
    simp only [Nat.add_mul] at he ⊢
    omega
  rw [hn, Nat.cast_add, add_mul]
  exact add_le_add hs (le_refl _)

/-- Marker recurrence and faithful canonical stamps are NEW protocol obligations,
not assumed consequences of final transaction inclusion. A marker must be in
every ready reader's finalized log by H, even if no quorum test was performed.
The event time of each canonical entry is authenticated by the instance. -/
def HandoffLive (S : System V) (I : Interface S) {Prog : Type}
    (X : Progress S Prog) (K : Contract Prog) (D : Service) : Prop :=
  ∀ g, S.schema.output .final = some g → ∀ idx gst,
    S.Holds (fun r => S.Healthy X.toExternal K gst r ∧ FGObservationBudget S I r ∧
      S.prog X K .final idx (S.ready K gst r) (S.pt r).horizon r)
    (fun r => ∀ k v i, k ≤ (S.trace r).cuts → i ≤ (S.trace r).cuts →
      S.heal K .final idx gst r ≤ (S.trace r).cutTime k →
      (S.trace r).cutTime k + (D.handoffInterval : Time) * (S.pt r).env.ΔAC ≤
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

omit [Fintype V] in
theorem entrant_not_at_capture (P : Policy V) (Q : P.Serves) (C : CommittedLog) :
    ¬ InstalledLater Q C C := by
  rintro ⟨mid, h, f, suffix, he, _⟩
  have := congrArg List.length he
  simp only [List.length_append, List.length_singleton] at this
  omega

omit [Fintype V] in
theorem entrant_after_install (P : Policy V) (Q : P.Serves) (pre L : CommittedLog)
    (x t h f : Nat) (hx : ¬ P.departure x) (hc : ExactCapture P Q pre x t L)
    (effect : Q.reflects x (P.snapshot L).2)
    (hi : Q.installation L L h f) : Processed P Q pre x t L (L ++ [.handoff h f]) := by
  rw [Processed, ite_eq_right hx]
  exact ⟨L, [], hc, by simp, ⟨[], h, f, [], by simp, by simpa using hi⟩, fun _ => effect⟩

omit [Fintype V] in
/-- Structural processing has semantic force; removing a handoff or replacing
reflection by an arbitrary reported table cannot establish this lemma. -/
theorem processed_effect (P : Policy V) (Q : P.Serves) (pre : CommittedLog)
    (x : Tx) (t : Nat) (mid : CommittedLog) (h f : Nat) (suffix : CommittedLog)
    (departure : P.departure x)
    (fresh : Fresh P pre x) (due : Q.due pre x t ≤ h) (gate : Q.finalizedGate x t ≤ f)
    (assigned : Q.assigned (pre ++ [.request x t] ++ mid) x h f)
    (first : ∀ before h' f' after, mid = before ++ .handoff h' f' :: after →
      ¬ Q.assigned (pre ++ [.request x t] ++ before) x h' f')
    (before : ¬ Q.superseded (pre ++ [.request x t]) x mid)
    (after : ¬ Q.superseded (pre ++ [.request x t] ++ mid ++ [.handoff h f]) x suffix) :
    Q.reflects x (P.snapshot
      ((pre ++ [.request x t] ++ mid ++ [.handoff h f]) ++ suffix)).2 :=
  Q.persists _ x suffix
    (Q.effect pre x t mid h f departure fresh due gate assigned first before) after

omit [Fintype V] in
/-- Reflection starts at the exact entrant capture and persists through later
governing sources, including sources produced after that capture retires. -/
theorem entrant_effect_persists (P : Policy V) (Q : P.Serves) (pre pending mid tail : CommittedLog)
    (x t hc fc h f : Nat) (entrant : ¬ P.departure x) (fresh : Fresh P pre x)
    (due : Q.due pre x t ≤ hc) (gate : Q.finalizedGate x t ≤ fc)
    (assigned : Q.assigned (pre ++ [.request x t] ++ pending) x hc fc)
    (first : ∀ before h' f' after, pending = before ++ .handoff h' f' :: after →
      ¬ Q.assigned (pre ++ [.request x t] ++ before) x h' f')
    (before : ¬ Q.superseded (pre ++ [.request x t]) x pending)
    (between : ¬ Q.superseded (pre ++ [.request x t] ++ pending ++ [.handoff hc fc]) x mid)
    (installed : Q.installation (pre ++ [.request x t] ++ pending ++ [.handoff hc fc])
      (pre ++ [.request x t] ++ pending ++ [.handoff hc fc] ++ mid) h f)
    (after : ¬ Q.superseded (pre ++ [.request x t] ++ pending ++ [.handoff hc fc]) x tail) :
    Q.reflects x (P.snapshot
      ((pre ++ [.request x t] ++ pending ++ [.handoff hc fc]) ++ tail)).2 :=
  Q.persists _ x tail
    (Q.entrantEffect pre x t pending hc fc mid h f entrant fresh due gate assigned first
      before between installed) after

/-- Adoption has no antecedent saying a quorum was tested. It constrains every
current governing table of each ready reader after max(stability, catch-up, heal)
plus the public rank-indexed delay. Historical tables need never change. -/
def Adoption (S : System V) (M : Policy V) (Q : M.Serves) (I : Interface S)
    {Prog : Type} (X : Progress S Prog) (K : Contract Prog) (D : Service) : Prop :=
  ∀ g, S.schema.output .final = some g → ∀ idx gst,
    S.Holds (fun r => S.Healthy X.toExternal K gst r ∧ FGObservationBudget S I r ∧
      S.prog X K .final idx (S.ready K gst r) (S.pt r).horizon r)
    (fun r => ∀ pre x t k, Due S M I g r pre x t k → ∀ v i,
      i ≤ (S.trace r).cuts → (S.pt r).Ready (S.cDur K r) v ((S.trace r).cutTime i) →
      deadline S K M Q D r pre x t
        (max ((S.trace r).cutTime k) (S.heal K .final idx gst r)) ≤ (S.trace r).cutTime i →
      ∀ s ∈ I.governing r v i,
        pre ++ [.request x t] <+: s.log ∧
        (Q.superseded (pre ++ [.request x t]) x (s.log.drop (pre.length + 1)) ∨
          Processed M Q pre x t s.log (I.commitLog r s.chain)))

/-- Same run witnesses actual authorized-request adoption, changed weights, and
the healthy regime with final progress. Nonconstancy of M alone is insufficient. -/
def Changes (S : System V) (M : Policy V) (Q : M.Serves) (I : Interface S)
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
Cryptographic authentication soundness and test extraction remain instance obligations. -/
structure DynamicBehaviour (S : System V) {Prog : Type} (X : Progress S Prog) (K : Contract Prog)
    (M : Policy V) (Q : M.Serves) (I : Interface S) (D : Service)
    (E : ExecutionData S) : Prop where
  final : (S.schema.output .final).isSome
  execution : ∃ B : ExecutionBinding S M I, B.toExecutionData = E
  integrity : S.Holds (ConsentedSubmitted S M) (fun _ => RequestIntegrity M E)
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
    (M : Policy V) (Q : M.Serves) (I : Interface S) (D : Service)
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
  system : Policy V → System V
  progress : (M : Policy V) → Progress (system M) Prog
  interface : (M : Policy V) → Interface (system M)
  execution : (M : Policy V) → ExecutionData (system M)
  /-- Historical PackagingExperiment only; current headlines use CapabilityContract.service. -/
  service : Service

/-! Historical component-packaging experiment. These declarations are NOT
Challenge replacements and are not the current optional headline interface. -/
namespace PackagingExperiment

/-- One headline with or without the advertised capability. Absence means
all-one observations and EXACTLY today's correctness statement, not constant
nonuniform stake. Presence quantifies over the problem-fixed supported class. -/
def CorrectProtocol (S : System V) {Prog : Type} (X : Progress S Prog) (K : Contract Prog)
    (A : Option (Advertisement V)) (F : Implementation V Prog) : Prop :=
  match A with
  | none => UnitWeights S ∧ Consensus.CorrectProtocol S X K
  | some C => ∀ M, ∀ h : M ∈ C.supports,
      DynamicCorrect (F.system M) (F.progress M) K M (C.serves M h) (F.interface M) F.service
        (F.execution M)

theorem static_iff (S : System V) {Prog : Type} (X : Progress S Prog) (K : Contract Prog)
    (F : Implementation V Prog) (h : UnitWeights S) :
    CorrectProtocol S X K none F ↔ Consensus.CorrectProtocol S X K := by
  exact and_iff_right h

/-- Restrict only behaviour; the clean witnesses still belong to the full system.
The dependent predicates below are supplied per policy, before the run. -/
def CorrectProtocolOn (S : System V) {Prog : Type} (X : Progress S Prog) (K : Contract Prog)
    (A : Option (Advertisement V)) (F : Implementation V Prog)
    (R : EnvPoint V → Prop) : Prop :=
  match A with
  | none => UnitWeights S ∧ Consensus.CorrectProtocolOn S X K R
  | some C => ∀ M, ∀ h : M ∈ C.supports,
      let T := F.system M
      DynamicBehaviour (T.restrict fun r => R (T.pt r))
        ((F.progress M).restrict fun r => R (T.pt r)) K M (C.serves M h)
        ((F.interface M).restrict fun r => R (T.pt r)) F.service
          ((F.execution M).restrict fun r => R (T.pt r)) ∧
      Adequate T (F.progress M) (F.interface M) ∧
      (K.params.Room (Fintype.card V) →
        WitnessRows T (F.progress M) K (FGObservationBudget T (F.interface M))
          (fun r => PairBudget T (F.interface M) (T.aheadDur K r) r) ∧
        ∃ r, T.Valid r ∧ ¬ T.Excuse r ∧
          Changes T M (C.serves M h) (F.interface M) (F.progress M) K r)

def CorrectProtocolWithExcuses (S : System V) {Prog : Type}
    (X : Progress S Prog) (K : Contract Prog) (A : Option (Advertisement V))
    (F : Implementation V Prog) (Structural Failure : S.Run → Prop)
    (structural failure : (M : Policy V) → (F.system M).Run → Prop) : Prop :=
  match A with
  | none => UnitWeights S ∧ Consensus.CorrectProtocolWithExcuses S X K Structural Failure
  | some C => ∀ M, ∀ h : M ∈ C.supports,
      let T := F.system M
      (∀ r, structural M r →
        DynamicBehaviour (T.atRun r) ((F.progress M).atRun r) K M (C.serves M h)
          ((F.interface M).atRun r) F.service ((F.execution M).atRun r) ∨ failure M r) ∧
      Adequate T (F.progress M) (F.interface M) ∧
      (K.params.Room (Fintype.card V) →
        WitnessRows T (F.progress M) K (FGObservationBudget T (F.interface M))
          (fun r => PairBudget T (F.interface M) (T.aheadDur K r) r) ∧
        ∃ r, T.Valid r ∧ ¬ T.Excuse r ∧
          Changes T M (C.serves M h) (F.interface M) (F.progress M) K r)

theorem static_on_iff (S : System V) {Prog : Type} (X : Progress S Prog) (K : Contract Prog)
    (F : Implementation V Prog) (R : EnvPoint V → Prop) (h : UnitWeights S) :
    CorrectProtocolOn S X K none F R ↔ Consensus.CorrectProtocolOn S X K R :=
  and_iff_right h

theorem static_excuses_iff (S : System V) {Prog : Type} (X : Progress S Prog)
    (K : Contract Prog) (F : Implementation V Prog) (A B : S.Run → Prop)
    (a b : (M : Policy V) → (F.system M).Run → Prop) (h : UnitWeights S) :
    CorrectProtocolWithExcuses S X K none F A B a b ↔
      Consensus.CorrectProtocolWithExcuses S X K A B := and_iff_right h

/-- A statement-only family frontend. The concrete policy-built shape and its
operational extraction must instantiate this interface before certification. -/
structure Family (Prog : Type) where
  system : (V : Type) → [Fintype V] → [DecidableEq V] → System V
  progress : (V : Type) → [Fintype V] → [DecidableEq V] → Progress (system V) Prog
  advertisement : (V : Type) → [Fintype V] → [DecidableEq V] → Option (Advertisement V)
  implementation : (V : Type) → [Fintype V] → [DecidableEq V] → Implementation V Prog

def Family.correct {Prog : Type} (F : Family Prog) (K : Contract Prog) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    CorrectProtocol (F.system V) (F.progress V) K (F.advertisement V) (F.implementation V)

/-- Components, not an assumed correctness theorem. Lower-layer sufficiency
must discharge these fields from actual chain claims and operational bindings. -/
def Family.Obligations {Prog : Type} (F : Family Prog) (K : Contract Prog) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    match F.advertisement V with
    | none => UnitWeights (F.system V) ∧
        Behaviour (F.system V) (F.progress V) K ∧
        (F.system V).Adequate (F.progress V) ∧
        (K.params.Room (Fintype.card V) → Realizable (F.system V) (F.progress V) K)
    | some C => ∀ M, ∀ h : M ∈ C.supports,
        let T := (F.implementation V).system M
        let X := (F.implementation V).progress M
        let I := (F.implementation V).interface M
        DynamicBehaviour T X K M (C.serves M h) I (F.implementation V).service
          ((F.implementation V).execution M) ∧
        Adequate T X I ∧
        (K.params.Room (Fintype.card V) →
          WitnessRows T X K (FGObservationBudget T I)
            (fun r => PairBudget T I (T.aheadDur K r) r)) ∧
        (K.params.Room (Fintype.card V) →
          ∃ r, T.Valid r ∧ ¬ T.Excuse r ∧ Changes T M (C.serves M h) I X K r)

theorem Family.correct_of_obligations {Prog : Type} (F : Family Prog) (K : Contract Prog)
    (h : F.Obligations K) : F.correct K := by
  intro V _ _
  have hv := h V
  unfold CorrectProtocol
  cases he : F.advertisement V with
  | none =>
    simp only [he] at hv
    exact ⟨hv.1, ⟨hv.2.1, hv.2.2.1, hv.2.2.2⟩⟩
  | some C =>
    simp only [he] at hv
    intro M hm
    have hh := hv M hm
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2⟩

def ObligationsSufficient : Prop :=
  ∀ {Prog : Type} (F : Family Prog) (K : Contract Prog), F.Obligations K → F.correct K

theorem obligationsSufficient : ObligationsSufficient := Family.correct_of_obligations

/-- Communication and served-object statements do not change under optional
membership. The extra policy-log binding is a separate obligation. -/
def LogFaithful : Prop := Consensus.Review.LogFaithful
def HeldIffServed : Prop := Consensus.Review.HeldIffServed

/-- The On statement keeps its unrestricted witness components. The stock L2
derivation is not supplied by this component-level frontend. -/
def Family.correctOn {Prog : Type} (F : Family Prog) (K : Contract Prog)
    (R : ∀ V : Type, EnvPoint V → Prop) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    CorrectProtocolOn (F.system V) (F.progress V) K (F.advertisement V)
      (F.implementation V) (R V)

def Family.ObligationsOn {Prog : Type} (F : Family Prog) (K : Contract Prog)
    (R : ∀ V : Type, EnvPoint V → Prop) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    match F.advertisement V with
    | none => UnitWeights (F.system V) ∧
        Behaviour ((F.system V).restrict fun r => R V ((F.system V).pt r))
          ((F.progress V).restrict fun r => R V ((F.system V).pt r)) K ∧
        (F.system V).Adequate (F.progress V) ∧
        (K.params.Room (Fintype.card V) → Realizable (F.system V) (F.progress V) K)
    | some C => ∀ M, ∀ h : M ∈ C.supports,
        let T := (F.implementation V).system M
        let X := (F.implementation V).progress M
        let I := (F.implementation V).interface M
        DynamicBehaviour (T.restrict fun r => R V (T.pt r))
          (X.restrict fun r => R V (T.pt r)) K M (C.serves M h)
          (I.restrict fun r => R V (T.pt r)) (F.implementation V).service
          (((F.implementation V).execution M).restrict fun r => R V (T.pt r)) ∧
        Adequate T X I ∧
        (K.params.Room (Fintype.card V) →
          WitnessRows T X K (FGObservationBudget T I)
            (fun r => PairBudget T I (T.aheadDur K r) r) ∧
          ∃ r, T.Valid r ∧ ¬ T.Excuse r ∧ Changes T M (C.serves M h) I X K r)

def ObligationsSufficientOn : Prop :=
  ∀ {Prog : Type} (F : Family Prog) (K : Contract Prog)
    (R : ∀ V : Type, EnvPoint V → Prop), F.ObligationsOn K R → F.correctOn K R

theorem obligationsSufficientOn : ObligationsSufficientOn := by
  intro Prog F K R h V _ _
  have hv := h V
  unfold CorrectProtocolOn
  cases he : F.advertisement V with
  | none =>
    simp only [he] at hv
    exact ⟨hv.1, ⟨hv.2.1, hv.2.2.1, hv.2.2.2⟩⟩
  | some C =>
    simp only [he] at hv
    exact hv

omit [Fintype V] [DecidableEq V] in
theorem default_unitWeights (S : System V)
    (h : ∀ r v i, S.weights r v i = {}) : UnitWeights S := by
  refine ⟨unitSnapshot V, rfl, ?_⟩
  intro r v i
  rw [h]
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro g p hp
    have he : p = unitSnapshot V := hp
    subst p
    rfl
  · intro p q hpq
    have he : (p, q) = (unitSnapshot V, unitSnapshot V) := hpq
    cases he
    exact ⟨rfl, rfl⟩

theorem goldilocks_unitWeights (s : Goldilocks.AsChainShape.Setup) :
    UnitWeights (Model.sysOf Goldilocks.AsChainShape.schema
      (Shape.compiled (Goldilocks.AsChainShape.goldilocks s)) V) := by
  apply default_unitWeights
  intro r v i
  change Observations.reindex r.2.key.symm {} = {}
  simp only [Observations.reindex, Snapshot.reindex, unitSnapshot, Set.image_singleton,
    Observations.mk.injEq]
  exact ⟨rfl, rfl⟩

theorem goldilocks_static (s : Goldilocks.AsChainShape.Setup)
    (a : Goldilocks.ContractAssumptions s) (F : Implementation V Blocks.ProgressReq) :
    CorrectProtocol (Model.sysOf Goldilocks.AsChainShape.schema
      (Shape.compiled (Goldilocks.AsChainShape.goldilocks s)) V)
      (Shape.shapeProgress (Goldilocks.AsChainShape.goldilocks s) V)
      (Goldilocks.goldilocksContract a (Goldilocks.contract_coefficients s a)) none F ↔
    Consensus.CorrectProtocol (Model.sysOf Goldilocks.AsChainShape.schema
      (Shape.compiled (Goldilocks.AsChainShape.goldilocks s)) V)
      (Shape.shapeProgress (Goldilocks.AsChainShape.goldilocks s) V)
      (Goldilocks.goldilocksContract a (Goldilocks.contract_coefficients s a)) :=
  static_iff _ _ _ F (goldilocks_unitWeights s)

theorem epbs_unitWeights (ep : EpbsGoldilocks.EpbsParams) :
    UnitWeights (EpbsGoldilocks.epbsSystem ep V) := by
  apply default_unitWeights
  intro r v i
  change Observations.reindex r.2.key.symm {} = {}
  simp only [Observations.reindex, Snapshot.reindex, unitSnapshot, Set.image_singleton,
    Observations.mk.injEq]
  exact ⟨rfl, rfl⟩

theorem epbs_static (ep : EpbsGoldilocks.EpbsParams) (F : Implementation V Blocks.ProgressReq) :
    CorrectProtocol (EpbsGoldilocks.epbsSystem ep V) (EpbsGoldilocks.epbsProgress ep V)
      (EpbsGoldilocks.epbsContract ep) none F ↔
    Consensus.CorrectProtocol (EpbsGoldilocks.epbsSystem ep V) (EpbsGoldilocks.epbsProgress ep V)
      (EpbsGoldilocks.epbsContract ep) :=
  static_iff _ _ _ F (epbs_unitWeights ep)

end PackagingExperiment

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

/-- Static Challenge statement types remain exactly the reviewed stock types.
The dynamic declarations are separate targets, never substitutions by packaging. -/
def ObligationsSufficient : Prop := Consensus.Review.ObligationsSufficient
def ObligationsSufficientOn : Prop := Consensus.Review.ObligationsSufficientOn
def RegimesRealizable : Prop := Consensus.Review.RegimesRealizable
def LogFaithful : Prop := Consensus.Review.LogFaithful
def HeldIffServed : Prop := Consensus.Review.HeldIffServed
def MeetsObligations : Prop := Consensus.Goldilocks.MeetsObligations
def GoldilocksCorrect : Prop := Consensus.Goldilocks.GoldilocksCorrect
def GoldilocksCorrectWithExcuses : Prop := Consensus.Goldilocks.GoldilocksCorrectWithExcuses

theorem static_iff {Prog : Type} (S : System V) (X : Progress S Prog) (K : Contract Prog)
    (D : Service) (h : UnitWeights S) :
    CorrectProtocol ⟨K, D, fun _ => none, by intros; contradiction⟩ (.static S X) ↔
      Consensus.CorrectProtocol S X K := by
  change (none = none ∧ UnitWeights S ∧ Consensus.CorrectProtocol S X K) ↔ _
  simp only [true_and, h, eq_self]

theorem goldilocks_static (s : Goldilocks.AsChainShape.Setup)
    (a : Goldilocks.ContractAssumptions s) (D : Service) :
    CorrectProtocol ⟨Goldilocks.goldilocksContract a (Goldilocks.contract_coefficients s a), D,
      fun _ => none, by intros; contradiction⟩
      (.static (Model.sysOf Goldilocks.AsChainShape.schema
        (Shape.compiled (Goldilocks.AsChainShape.goldilocks s)) V)
        (Shape.shapeProgress (Goldilocks.AsChainShape.goldilocks s) V)) ↔
    Consensus.CorrectProtocol (Model.sysOf Goldilocks.AsChainShape.schema
      (Shape.compiled (Goldilocks.AsChainShape.goldilocks s)) V)
      (Shape.shapeProgress (Goldilocks.AsChainShape.goldilocks s) V)
      (Goldilocks.goldilocksContract a (Goldilocks.contract_coefficients s a)) :=
  static_iff _ _ _ D (PackagingExperiment.goldilocks_unitWeights s)

theorem epbs_static (ep : EpbsGoldilocks.EpbsParams) (D : Service) :
    CorrectProtocol ⟨EpbsGoldilocks.epbsContract ep, D, fun _ => none,
      by intros; contradiction⟩
      (.static (EpbsGoldilocks.epbsSystem ep V) (EpbsGoldilocks.epbsProgress ep V)) ↔
    Consensus.CorrectProtocol (EpbsGoldilocks.epbsSystem ep V) (EpbsGoldilocks.epbsProgress ep V)
      (EpbsGoldilocks.epbsContract ep) :=
  static_iff _ _ _ D (PackagingExperiment.epbs_unitWeights ep)

/-- Restriction applies to behaviour, not to the witnesses or adequacy. -/
def DynamicCorrectOn (S : System V) {Prog : Type} (X : Progress S Prog)
    (K : CapabilityContract Prog) (M : Policy V) (Q : M.Serves)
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

theorem static_on_iff {Prog : Type} (S : System V) (X : Progress S Prog)
    (K : CapabilityContract Prog) (R : EnvPoint V → Prop) (h : UnitWeights S) :
    CorrectProtocolOn K R (.static S X) ↔
      K.advertisement V = none ∧ Consensus.CorrectProtocolOn S X K.base R := by
  simp only [CorrectProtocolOn, h, true_and]

/-- Model-owned state readers, supplied independently of the correctness
adapter. No validity predicate or event result is chosen by a proof witness. -/
structure EngineReadouts {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (F : Shape.ChainShapeFamily O Info)
    (V : Type) [Fintype V] [DecidableEq V] where
  events : (E : Env V) → Model.Event V (Model.protoOf (Shape.compiled F) E).Object →
    (Model.protoOf (Shape.compiled F) E).State →
    (Model.protoOf (Shape.compiled F) E).State → Set (TestEvent V)
  accepted : (E : Env V) → Model.Event V (Model.protoOf (Shape.compiled F) E).Object →
    (Model.protoOf (Shape.compiled F) E).State →
    (Model.protoOf (Shape.compiled F) E).State → TestEvent V → Option Ledger
  adopted : (E : Env V) → V → (Model.protoOf (Shape.compiled F) E).State → Ledger

def EngineReadouts.consumed {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] {F : Shape.ChainShapeFamily O Info}
    (R : EngineReadouts F V) (r : (Shape.Sys F V).Run) (v : V) : Nat → Set (TestEvent V)
  | 0 => ∅
  | i + 1 => match r.2.events[i]? with
    | none => ∅
    | some e => if e.node = v then
        R.events r.1 e (r.2.stateBefore i v).st (r.2.stateBefore (i + 1) v).st
      else ∅

def EngineReadouts.acceptance {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] {F : Shape.ChainShapeFamily O Info}
    (R : EngineReadouts F V) (r : (Shape.Sys F V).Run) (v : V) :
    Nat → TestEvent V → Option Ledger
  | 0, _ => none
  | i + 1, test => match r.2.events[i]? with
    | none => none
    | some e => if e.node = v then
        R.accepted r.1 e (r.2.stateBefore i v).st (r.2.stateBefore (i + 1) v).st test
      else none

theorem EngineReadouts.consumed_zero {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] {F : Shape.ChainShapeFamily O Info}
    (R : EngineReadouts F V) (r : (Shape.Sys F V).Run) (v : V) :
    R.consumed r v 0 = ∅ := rfl

theorem EngineReadouts.consumed_unrelated {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] {F : Shape.ChainShapeFamily O Info}
    (R : EngineReadouts F V) (r : (Shape.Sys F V).Run) (v : V) (i : Nat)
    (e : Model.Event V (Model.protoOf (Shape.compiled F) r.1).Object)
    (event : r.2.events[i]? = some e) (other : e.node ≠ v) :
    R.consumed r v (i + 1) = ∅ := by
  simp [EngineReadouts.consumed, event, other]

def EngineReadouts.Pinned {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] {F : Shape.ChainShapeFamily O Info}
    (R : EngineReadouts F V) (I : Interface (Shape.Sys F V))
    (D : ExecutionData (Shape.Sys F V)) : Prop :=
  (∀ r v i, I.events r v i = R.consumed r v i ∧
    I.adoptedChain r v i = R.adopted r.1 v (r.2.stateBefore i v).st) ∧
  (∀ r v i e, D.eligibleTest r v i e ↔ e ∈ R.consumed r v i) ∧
  ∀ r v i e, D.acceptedCheckpoint r v i e = R.acceptance r v i e

/-- Separate dynamic L2 target at a named supported class. The actual shape,
compiled system, progress reader and engine readers are fixed before the claim.
The engine reader implementation itself still needs concrete model review. -/
structure DynamicShapeAdapter (O : OutputSchema) (Info : Type)
    [DecidableEq Info] [Countable Info] (V : Type) [Fintype V] [DecidableEq V]
    (C : Advertisement V) where
  shape : Policy V → Shape.ChainShapeFamily O Info
  engine : (M : Policy V) → EngineReadouts (shape M) V
  interface : (M : Policy V) → Interface (Model.sysOf O (Shape.compiled (shape M)) V)
  execution : (M : Policy V) → ExecutionData (Model.sysOf O (Shape.compiled (shape M)) V)

/-- Model-level extraction certification. This is a new target, NOT discharged
by supplying an arbitrary eligibleTest predicate. Promotion requires identifying
that predicate with actual engine/FG quorum consumption, before relying on it. -/
def DynamicExtractionFaithful {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (C : Advertisement V)
    (F : DynamicShapeAdapter O Info V C) : Prop :=
  ∀ M, M ∈ C.supports →
    (F.engine M).Pinned (F.interface M) (F.execution M) ∧ ∃ B :
      ExecutionBinding (Model.sysOf O (Shape.compiled (F.shape M)) V) M (F.interface M),
      B.toExecutionData = F.execution M

/-- Weighted, same-run L2 activity: seven budget-bearing L0 witness clauses,
plus the bad-proposer witness, with the budget on that very witness. -/
structure DynamicActive (O : OutputSchema) {Info : Type}
    [DecidableEq Info] [Countable Info] (F : Shape.ChainShapeFamily O Info)
    (I : Interface (Model.sysOf O (Shape.compiled F) V))
    (K : Contract Blocks.ProgressReq) : Prop where
  rows : WitnessRows (Model.sysOf O (Shape.compiled F) V) (Shape.shapeProgress F V) K
    (FGObservationBudget _ I) (fun r => PairBudget _ I
      ((Model.sysOf O (Shape.compiled F) V).aheadDur K r) r)
    (fun cap idx start r => Shape.ProgressActive F K cap idx start r.2)
  badProposer : ∀ cap, (O.output cap).isSome → ∀ (a b gst : Time),
    1 < a → 1 < b → b ≤ (K.params.fgDelay : Time) * a → 0 ≤ gst →
    ∃ idx r, (Model.sysOf O (Shape.compiled F) V).WitnessAt a b r ∧
      (Model.sysOf O (Shape.compiled F) V).HealthyLive (Shape.shapeProgress F V) K
        cap idx gst r ∧ FGObservationBudget _ I r ∧
      Shape.ProgressActive F K cap idx
        ((Model.sysOf O (Shape.compiled F) V).ready K gst r) r.2 ∧
      Shape.BadProposerEvery F K cap idx r.2

/-- Chain-level liveness and safety claims, not L0 correctness packaged as a
premise. Proposal inclusion is refined to transaction inclusion by the existing
payload bridge; weighted common-source accountability is an additional claim. -/
structure DynamicChainClaims {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (F : Shape.ChainShapeFamily O Info)
    (M : Policy V) (I : Interface (Model.sysOf O (Shape.compiled F) V))
    (K : Contract Blocks.ProgressReq) (R : EnvPoint V → Prop := fun _ => True) : Prop where
  outputValid : (Shape.Sys F V).HoldsAlways fun r => R ((Shape.Sys F V).pt r) →
    ∀ cap g, O.output cap = some g → Shape.OutputValid r.2 g
  nested : ∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → O.output c₁ = some g₁ →
    O.output c₂ = some g₂ → (Shape.Sys F V).HoldsAlways fun r => R ((Shape.Sys F V).pt r) →
      (Shape.chainTrace r.2).Nested g₁ g₂
  finalMonotone : ∀ g, O.output .final = some g → (Shape.Sys F V).HoldsAlways fun r =>
    R ((Shape.Sys F V).pt r) →
    (Shape.chainTrace r.2).Monotone g 0
  accountable : ∀ g, O.output .final = some g → (Shape.Sys F V).Holds
    (fun r => R ((Shape.Sys F V).pt r))
    (fun r => AccountablySafe _ M I r K.params.α g)
  healthyLive : ∀ cap g, O.output cap = some g → ∀ idx gst, (Shape.Sys F V).Holds
    (fun r => R ((Shape.Sys F V).pt r) ∧
      (Shape.Sys F V).Healthy (Shape.shapeProgress F V).toExternal K gst r ∧
      FGObservationBudget _ I r ∧ (Shape.Sys F V).prog (Shape.shapeProgress F V) K
        cap idx ((Shape.Sys F V).ready K gst r) ((Shape.Sys F V).pt r).horizon r)
    (fun r => Shape.ProposalLiveReady r.2 ((Shape.Sys F V).cDur K r) g
      ((Shape.Sys F V).heal K cap idx gst r) (K.params.latency cap idx))
  sleepySafe : ∀ cap g, (cap = .available ∨ cap = .stable) → O.output cap = some g →
    (Shape.Sys F V).Holds
      (fun r => R ((Shape.Sys F V).pt r) ∧
        (Shape.Sys F V).Sleepy (Shape.shapeProgress F V).toExternal K r ∧
        PairBudget _ I ((Shape.Sys F V).aheadDur K r) r)
      (fun r => (Shape.chainTrace r.2).ReadySafe ((Shape.Sys F V).cDur K r) g 0)
  sleepyLive : ∀ cap g, (cap = .available ∨ cap = .stable) → O.output cap = some g →
    ∀ idx, (Shape.Sys F V).Holds
      (fun r => R ((Shape.Sys F V).pt r) ∧
        (Shape.Sys F V).Sleepy (Shape.shapeProgress F V).toExternal K r ∧
        PairBudget _ I ((Shape.Sys F V).aheadDur K r) r ∧
        (Shape.Sys F V).prog (Shape.shapeProgress F V) K cap idx 0
          ((Shape.Sys F V).pt r).horizon r)
      (fun r => Shape.ProposalLiveReady r.2 ((Shape.Sys F V).cDur K r) g 0
        (K.params.latency cap idx))
  healedSafe : ∀ cap g, (cap = .available ∨ cap = .stable) → O.output cap = some g →
    ∀ idx gst, (Shape.Sys F V).Holds
      (fun r => R ((Shape.Sys F V).pt r) ∧
        (Shape.Sys F V).Healthy (Shape.shapeProgress F V).toExternal K gst r ∧
        FGObservationBudget _ I r ∧ (Shape.Sys F V).prog (Shape.shapeProgress F V) K
          cap idx ((Shape.Sys F V).ready K gst r) ((Shape.Sys F V).heal K cap idx gst r) r)
      (fun r => (Shape.chainTrace r.2).ReadySafe ((Shape.Sys F V).cDur K r) g
        ((Shape.Sys F V).heal K cap idx gst r))
  persists : ∀ g, O.output .stable = some g → ∀ T b₀ b₁, (Shape.Sys F V).Holds
    (fun r => R ((Shape.Sys F V).pt r) ∧
      (Shape.Sys F V).Outage (Shape.shapeProgress F V).toExternal K T b₀ b₁ r ∧
      PairBudget _ I ((Shape.Sys F V).aheadDur K r) r)
    (fun r => (Shape.chainTrace r.2).ProtectedReadyFrom ((Shape.Sys F V).cDur K r) g
      (resilienceTarget O g) T ((Shape.Sys F V).recoveryAt K b₁ r))

structure DynamicShapeObligations {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (C : Advertisement V)
    (F : DynamicShapeAdapter O Info V C) (K : CapabilityContract Blocks.ProgressReq)
    (R : EnvPoint V → Prop := fun _ => True) : Prop where
  advertisement : K.advertisement V = some C
  admissible : K.base.params.Admissible
  serves : O.Serves
  claims : ∀ M, M ∈ C.supports → DynamicChainClaims (F.shape M) M (F.interface M) K.base R
  progressFits : ∀ M ∈ C.supports, Shape.ProgressFits K.base (F.shape M)
  progressTolerant : Shape.ProgressTolerant O K.base
  guardIdle : ∀ M ∈ C.supports, Shape.GuardIdleAlways (F.shape M)
  fidelity : DynamicExtractionFaithful C F
  integrity : ∀ M ∈ C.supports, (Shape.Sys (F.shape M) V).Holds
    (ConsentedSubmitted _ M)
    (fun _ => RequestIntegrity M (F.execution M))
  final : (O.output .final).isSome
  adequate : ∀ M ∈ C.supports, Adequate (Shape.Sys (F.shape M) V)
    (Shape.shapeProgress (F.shape M) V) (F.interface M)
  stamps : ∀ M ∈ C.supports, ∀ gst, (Shape.Sys (F.shape M) V).Holds
    (fun r => (Shape.Sys (F.shape M) V).Healthy
      (Shape.shapeProgress (F.shape M) V).toExternal K.base gst r ∧
      FGObservationBudget _ (F.interface M) r)
    (FaithfulStamps _ (F.interface M) K.service)
  binding : ∀ M ∈ C.supports, (Shape.Sys (F.shape M) V).HoldsAlways
    (Bind _ M (F.interface M))
  reads : ∀ M ∈ C.supports, (Shape.Sys (F.shape M) V).HoldsAlways
    (ReadBinding _ (F.interface M))
  paths : ∀ M ∈ C.supports, (Shape.Sys (F.shape M) V).HoldsAlways
    (PathBinding _ (F.interface M))
  handoff : ∀ M ∈ C.supports, HandoffLive _ (F.interface M)
    (Shape.shapeProgress (F.shape M) V) K.base K.service
  adoption : ∀ M, ∀ h : M ∈ C.supports, Adoption _ M (C.serves M h) (F.interface M)
    (Shape.shapeProgress (F.shape M) V) K.base K.service
  active : K.base.params.Room (Fintype.card V) → ∀ M ∈ C.supports,
    DynamicActive O (F.shape M) (F.interface M) K.base
  changes : K.base.params.Room (Fintype.card V) → ∀ M, ∀ h : M ∈ C.supports,
    ∃ r, (Shape.Sys (F.shape M) V).Valid r ∧ ¬ (Shape.Sys (F.shape M) V).Excuse r ∧
      Changes _ M (C.serves M h) (F.interface M) (Shape.shapeProgress (F.shape M) V) K.base r

def DynamicObligationsSufficient {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (C : Advertisement V)
    (F : DynamicShapeAdapter O Info V C) (K : CapabilityContract Blocks.ProgressReq) : Prop :=
  DynamicShapeObligations C F K → ∀ M, ∀ h : M ∈ C.supports,
    DynamicCorrect (Model.sysOf O (Shape.compiled (F.shape M)) V)
      (Shape.shapeProgress (F.shape M) V) K.base M (C.serves M h) (F.interface M) K.service
        (F.execution M)

def DynamicObligationsSufficientOn {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (C : Advertisement V)
    (F : DynamicShapeAdapter O Info V C) (K : CapabilityContract Blocks.ProgressReq)
    (R : EnvPoint V → Prop) : Prop :=
  DynamicShapeObligations C F K R → ∀ M, ∀ h : M ∈ C.supports,
    DynamicCorrectOn (Shape.Sys (F.shape M) V) (Shape.shapeProgress (F.shape M) V)
      K M (C.serves M h) (F.interface M) (F.execution M) R

def DynamicRegimesRealizable {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (C : Advertisement V)
    (F : DynamicShapeAdapter O Info V C) (K : Contract Blocks.ProgressReq) : Prop :=
  K.params.Room (Fintype.card V) →
    ∀ M, M ∈ C.supports → DynamicActive O (F.shape M) (F.interface M) K

/-- Realizability is a separate weighted obligation: stock fit/tolerance alone
cannot imply it for arbitrary policies (a single weighted whale may preclude a
faulty-and-honest clean witness). Do not advertise such a sufficiency theorem. -/
theorem dynamic_regimes_of_obligations {O : OutputSchema} {Info : Type}
    [DecidableEq Info] [Countable Info] (C : Advertisement V)
    (F : DynamicShapeAdapter O Info V C) (K : CapabilityContract Blocks.ProgressReq)
    (h : DynamicShapeObligations C F K) : DynamicRegimesRealizable C F K.base := h.active

/-- Concrete headline cannot switch the advertised class off. Its schema is
Goldilocks' schema; progress and structural/failure predicates come from the
actual compiled shape, not independent supplied functions. -/
def DynamicGoldilocksCorrect (s : Goldilocks.AsChainShape.Setup)
    (a : Goldilocks.ContractAssumptions s) (C : Advertisement V)
    (F : DynamicShapeAdapter Goldilocks.AsChainShape.schema Nat V C)
    (K : CapabilityContract Blocks.ProgressReq) : Prop :=
  K.advertisement V = some C ∧
  K.base = Goldilocks.goldilocksContract a (Goldilocks.contract_coefficients s a) ∧
  DynamicExtractionFaithful C F ∧
  (Goldilocks.goldilocksContract a
    (Goldilocks.contract_coefficients s a)).params.OptimalFaultTolerance ∧
  ∀ M, ∀ h : M ∈ C.supports,
    DynamicCorrect (Model.sysOf Goldilocks.AsChainShape.schema (Shape.compiled (F.shape M)) V)
      (Shape.shapeProgress (F.shape M) V)
      (Goldilocks.goldilocksContract a (Goldilocks.contract_coefficients s a))
      M (C.serves M h) (F.interface M) K.service (F.execution M)

/-- No caller-supplied failure predicate: only the compiled engine's actual
StructuralValid and BindingFailure may appear in this headline. -/
def DynamicGoldilocksCorrectWithExcuses (s : Goldilocks.AsChainShape.Setup)
    (a : Goldilocks.ContractAssumptions s) (C : Advertisement V)
    (F : DynamicShapeAdapter Goldilocks.AsChainShape.schema Nat V C)
    (contract : CapabilityContract Blocks.ProgressReq) : Prop :=
  contract.advertisement V = some C ∧
  contract.base = Goldilocks.goldilocksContract a (Goldilocks.contract_coefficients s a) ∧
  DynamicExtractionFaithful C F ∧
  ∀ M, ∀ h : M ∈ C.supports,
    let S := Model.sysOf Goldilocks.AsChainShape.schema (Shape.compiled (F.shape M)) V
    let X := Shape.shapeProgress (F.shape M) V
    let K := Goldilocks.goldilocksContract a (Goldilocks.contract_coefficients s a)
    S.Laws ∧ (∀ r : S.Run, r.2.StructuralValid →
      DynamicBehaviour (S.atRun r) (X.atRun r) K M (C.serves M h)
        ((F.interface M).atRun r) contract.service ((F.execution M).atRun r) ∨ r.2.BindingFailure) ∧
    Adequate S X (F.interface M) ∧
    (K.params.Room (Fintype.card V) →
      WitnessRows S X K (FGObservationBudget S (F.interface M))
        (fun r => PairBudget S (F.interface M) (S.aheadDur K r) r) ∧
      ∃ r, S.Valid r ∧ ¬ S.Excuse r ∧
        Changes S M (C.serves M h) (F.interface M) X K r)

omit [Fintype V] in
theorem unauthorized_inert (P : Policy V) (s : P.State × List (Option V × Nat)) (x t : Nat)
    (h : ¬ P.authorized x) : P.step s (.request x t) = s := by
  simp [Policy.step, h]

omit [Fintype V] in
theorem replay_inert (P : Policy V) (s : P.State × List (Option V × Nat)) (x t : Nat)
    (h : P.replayKey x ∈ s.2) : P.step s (.request x t) = s := by
  simp [Policy.step, h]

def Policy.unit (V : Type) : Policy V where
  State := Unit
  init := ()
  request _ _ _ := ()
  handoff _ _ _ := ()
  captured _ := Consensus.unit
  authorized _ := False
  owner _ := none
  nonce := id
  installedPair _ := ⟨[], []⟩

omit [Fintype V] in
theorem unit_snapshot (L : CommittedLog) : (Policy.unit V).snapshot L = (markers L + 1, unit) := rfl

/-! ## Small concrete controls
Two potential validators. Transaction 7 is an authorized immediate credit of key 1;
8 is malformed. The table changes from {0 ↦ 1, 1 ↦ 0} to both weights one.
This is a finite execution control, not a proof of the whole all-environment
CorrectProtocol or its seven witness families. -/
namespace Control

def policy : Policy (Fin 2) where
  State := Bool × Bool
  init := (false, false)
  request s _ _ := (true, s.2)
  handoff s _ _ := (s.1, s.1)
  captured s v := if v = 0 ∨ s.2 = true then 1 else 0
  authorized x := x = 7
  owner _ := some 1
  nonce := id
  debit _ := True
  ownerConsent _ := True
  inert _ := False
  installedPair L := ⟨L, L⟩

theorem fold_pending (L : CommittedLog) (s : policy.State × List (Option (Fin 2) × Nat))
    (h : s.1.1 = true) :
    (L.foldl policy.step s).1.1 = true ∧
      (s.1.2 = true → (L.foldl policy.step s).1.2 = true) := by
  induction L generalizing s with
  | nil => exact ⟨h, id⟩
  | cons e L ih =>
    cases e with
    | request x t =>
      by_cases hx : policy.authorized x ∧ policy.replayKey x ∉ s.2
      · simp only [List.foldl, Policy.step, ite_eq_left hx]
        exact ih ((true, s.1.2), s.2 ++ [policy.replayKey x]) rfl
      · simpa only [List.foldl, Policy.step, ite_eq_right hx] using ih s h
    | handoff t f =>
      simp only [List.foldl, Policy.step]
      have hh := ih ((s.1.1, s.1.1), s.2) h
      exact ⟨hh.1, fun _ => hh.2 h⟩

theorem fold_invariant (L : CommittedLog) (s : policy.State × List (Option (Fin 2) × Nat))
    (h : s.1.2 = true → s.1.1 = true) :
    (L.foldl policy.step s).1.2 = true → (L.foldl policy.step s).1.1 = true := by
  induction L generalizing s with
  | nil => exact h
  | cons e L ih =>
    apply ih
    cases e with
    | request x t =>
      by_cases hx : policy.authorized x ∧ policy.replayKey x ∉ s.2
      · simp only [Policy.step, ite_eq_left hx]
        simp [policy]
      · simpa only [Policy.step, ite_eq_right hx] using h
    | handoff t f => simp [Policy.step, policy]

def serves : policy.Serves where
  due _ _ t := t
  backlog _ _ := 0
  churn := 1
  churn_pos := by decide
  baseDelay := 0
  reflects _ w := w 1 = 1
  conflicts _ _ := False
  backlog_bound := by intros; exact Nat.zero_le _
  finalizedGate _ _ := 0
  assigned _ _ _ _ := True
  superseded _ _ _ := False
  superseded_sound := by simp
  fair := by intros; omega
  gate_le_due := by intros; exact Nat.zero_le _
  entrantEffect := by intros; contradiction
  effect := by
    intro pre x t mid h f _ fresh _ _ _ _ _
    have hp := fold_pending mid ((true, (policy.replay pre).1.2),
      (policy.replay pre).2 ++ [policy.replayKey x]) rfl
    change (policy.snapshot (pre ++ [.request x t] ++ mid ++ [.handoff h f])).2 1 = 1
    have hf : policy.authorized x ∧
        policy.replayKey x ∉ (policy.replay pre).2 := fresh
    simp only [Policy.snapshot, Policy.replay, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    change policy.captured
      (policy.step (mid.foldl policy.step (policy.step (policy.replay pre) (.request x t)))
        (.handoff h f)).1 1 = 1
    rw [Policy.step, ite_eq_left hf]
    change (if (1 : Fin 2) = 0 ∨
      (mid.foldl policy.step ((true, (policy.replay pre).1.2),
        (policy.replay pre).2 ++ [policy.replayKey x])).1.1 = true then 1 else 0) = 1
    simp [hp.1]
  persists := by
    intro L x suffix hx _
    have ha : (policy.replay L).1.2 = true := by
      simpa [Policy.snapshot, policy] using hx
    have hp : (policy.replay L).1.1 = true :=
      fold_invariant L (policy.init, []) (by simp [policy]) ha
    have hb := (fold_pending suffix (policy.replay L) hp).2 ha
    simpa [Policy.snapshot, Policy.replay, List.foldl_append, policy] using hb
  nonconstant := by
    refine ⟨[], 7, 0, [], 1, 0, ?_, by decide, ?_⟩
    · simp [Fresh, Policy.replay, policy]
    · intro he
      have he' := congrFun he 1
      simp [Policy.snapshot, Policy.replay, Policy.step, policy] at he'

theorem admissible : policy.Admissible := by
  refine ⟨?_, ?_⟩
  · intro L _
    have h0 : (policy.snapshot L).2 0 = 1 := by simp [Policy.snapshot, policy]
    have hle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 2)))
      (f := (policy.snapshot L).2) (fun v _ => Nat.zero_le _) (Finset.mem_univ 0)
    change 0 < ∑ v ∈ (Finset.univ : Finset (Fin 2)), (policy.snapshot L).2 v
    omega
  · intros; rfl

def logOf (L : Ledger) : CommittedLog :=
  L.flatMap fun x => [.request x 0, .handoff 1 0]

def source (L : Ledger) : Source (Fin 2) :=
  ⟨⟨(policy.snapshot (logOf L)).1, L.getLastD 0, (policy.snapshot (logOf L)).2⟩,
    L, L, logOf L⟩

def forkSource : Source (Fin 2) := { source [] with chain := [8] }

def ledger (i : Nat) : Ledger := if i = 0 then [] else [7]

def system : System (Fin 2) where
  schema := ⟨Unit, fun _ => some ()⟩
  Run := Unit
  trace _ :=
    { point :=
        { env := ⟨1, by decide, 1, by decide, fun _ _ => true⟩
          faultyAt := fun _ => ∅
          faultyAt_mono := monotone_const
          horizon := 4
          submit := fun v t => if v = 0 ∧ t = 0 then [7] else [] }
      cuts := 4
      cutTime i := i
      read _ _ i := ledger i }
  Valid _ := True
  Obs := Unit
  log _ := ⟨fun _ _ _ => False, fun _ _ _ => False, fun _ _ => [], fun _ => False⟩
  view _ _ _ := ∅
  convicts _ _ _ := False
  Excuse _ := False
  weights _ _ i :=
    { readSnapshots := fun _ => {(source (ledger i)).snapshot}
      uses := {(forkSource.snapshot, forkSource.snapshot)} }

def interface : Interface system where
  governing _ _ i := {source (ledger i)}
  tests _ _ _ := {(forkSource, forkSource)}
  events _ _ _ := ∅
  adoptedChain _ _ i := ledger i
  authentic _ s := s = source [] ∨ s = source [7] ∨ s = source [8] ∨ s = forkSource
  genesisRoot := 0
  commitLog _ := logOf
  finalLog _ _ _ i := logOf (ledger i)
  readChain _ _ _ i := ledger i
  transactions _ := id
  entryTime _ _ i := i
  entryFinalizedEpoch _ _ _ := 0
  entryFinalizedTime _ _ _ := 0
  onReadPath _ _ _ i s := s = source (ledger i)

theorem source_bound (L : Ledger)
    (h : L = [] ∨ L = [7] ∨ L = [8]) : Bound policy interface () (source L) := by
  refine ⟨⟨?_, rfl, rfl⟩, List.prefix_refl _, Or.inr rfl, ?_⟩
  · rcases h with rfl | rfl | rfl <;> simp [interface]
  · have h0 : (source L).snapshot.weights 0 = 1 := by
      simp [source, Policy.snapshot, policy]
    have hle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 2)))
      (f := (source L).snapshot.weights) (fun v _ => Nat.zero_le _) (Finset.mem_univ 0)
    change 0 < ∑ v ∈ (Finset.univ : Finset (Fin 2)), (source L).snapshot.weights v
    omega

theorem bind : Bind system policy interface () := by
  intro v i _ _
  refine ⟨⟨source (ledger i), rfl⟩, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : s = source (ledger i) := hs
    subst s
    refine ⟨source_bound _ ?_, ?_, rfl⟩
    · by_cases h : i = 0 <;> simp [ledger, h]
    · simp [Installed, Policy.installed, InstalledPair.logs, policy, source, interface]
  · intro a b hab
    have hab' : (a, b) = (forkSource, forkSource) := hab
    cases hab'
    have hb : Bound policy interface () forkSource := by
      refine ⟨⟨by simp [interface], rfl, rfl⟩, ?_, Or.inr rfl, ?_⟩
      · simp [forkSource, source]
      · exact (source_bound [] (by simp)).2.2.2
    exact ⟨hb, hb, rfl, rfl, rfl⟩
  · ext p
    simp [system, interface]

theorem below_empty (s : Source (Fin 2)) (h : 0 < total s.snapshot.weights) (f : ℚ)
    (hf : 0 < f) : Below s.snapshot.weights ∅ f := by
  refine ⟨h, ?_⟩
  simp only [mass, Finset.sum_empty, Nat.cast_zero]
  exact mul_pos hf (by exact_mod_cast h)

theorem horizon_budget : HorizonBudget system interface () := by
  intro v i _ _ a b hab
  have hab' : (a, b) = (forkSource, forkSource) := hab
  cases hab'
  exact ⟨below_empty _ (source_bound [] (by simp)).2.2.2 _ (by positivity),
    below_empty _ (source_bound [] (by simp)).2.2.2 _ (by positivity)⟩

theorem pair_budget (ahead : Time) : PairBudget system interface ahead () := by
  intro v i _ _ a b hab
  have hab' : (a, b) = (forkSource, forkSource) := hab
  cases hab'
  exact Or.inl (below_empty _ (source_bound [] (by simp)).2.2.2 _ (by positivity))

/-- The node really checks an incompatible fork, whose empty signer set fails
the two-thirds quorum. That test is included in Bind and both fault budgets. -/
theorem rejected_fork :
    (forkSource, forkSource) ∈ interface.tests () 0 1 ∧
    ¬ Compatible forkSource.chain ((system.trace ()).read () 0 1) ∧
    ¬ (0 < total forkSource.snapshot.weights ∧
       2 * total forkSource.snapshot.weights ≤
         3 * mass forkSource.snapshot.weights ∅) ∧
    Bind system policy interface () ∧ HorizonBudget system interface () ∧
    PairBudget system interface 0 () := by
  refine ⟨rfl, ?_, ?_, bind, horizon_budget, pair_budget 0⟩
  · simp [forkSource, system, ledger, Compatible]
  · simp [mass]
    have := (source_bound [] (by simp)).2.2.2
    omega

theorem changing_adoption :
    (source []).snapshot.weights ≠ (source [7]).snapshot.weights ∧
    (policy.snapshot (logOf [8, 7, 7])).2 = (policy.snapshot (logOf [7])).2 := by
  have h : (source []).snapshot.weights ≠ (source [7]).snapshot.weights := by
    intro e
    have := congrFun e 1
    simp [source, Policy.snapshot, Policy.replay, Policy.step, logOf, policy] at this
  exact ⟨h, by simp [Policy.snapshot, Policy.replay, Policy.step, logOf, policy]⟩

/-- A genesis source attached cosmetically to a changed candidate is rejected.
An old source on an actually old candidate remains permitted. -/
theorem stale_not_installed :
    ¬ Installed policy interface () { source [] with chain := [7] } := by
  simp [Installed, Policy.installed, InstalledPair.logs, policy, interface, source, logOf]

/-- Distinct owners may safely use the same local nonce. -/
def twoOwners : Policy (Fin 2) :=
  { policy with
    authorized := fun x => x = 7 ∨ x = 9
    owner := fun x => if x = 7 then some 0 else some 1
    nonce := fun _ => 0 }

theorem cross_owner_fresh : Fresh twoOwners [.request 9 0] 7 := by
  simp [Fresh, twoOwners, Policy.replay, Policy.step, Policy.replayKey, policy]

def ownerless : Policy (Fin 2) :=
  { twoOwners with owner := fun _ => none }

theorem ownerless_fresh : Fresh ownerless [.request 9 0] 7 := by
  simp [Fresh, ownerless, twoOwners, Policy.replay, Policy.step, Policy.replayKey, policy]

/-- Cosmetic tests of an incompatible fork cannot justify the nonempty read.
Bind by itself remains fork-permissive, but full extraction rejects this control. -/
theorem irrelevant_tests_not_execution : ¬ Nonempty (ExecutionBinding system policy interface) := by
  rintro ⟨B⟩
  have hc := B.readTestCoverage () () 0 1 trivial (by decide)
    (by simp [System.pt, system, EnvPoint.HonestAt]) rfl
  rcases hc with empty | ⟨j, e, _, he, _⟩
  · simp [interface, ledger] at empty
  · simp [interface] at he

def failedSameChain : Interface system :=
  { interface with events := fun _ _ i =>
      {e | e.candidate = ledger i ∧ e.passed = false} }

/-- Failed checks on the exact returned chain still cannot justify a read. -/
theorem failed_same_chain_not_execution :
    ¬ Nonempty (ExecutionBinding system policy failedSameChain) := by
  rintro ⟨B⟩
  have hc := B.readTestCoverage () () 0 1 trivial (by decide)
    (by simp [System.pt, system, EnvPoint.HonestAt]) rfl
  rcases hc with empty | ⟨j, e, _, he, passed, _⟩
  · simp [failedSameChain, interface, ledger] at empty
  · have failed : e.passed = false := he.2
    rw [failed] at passed
    contradiction

theorem structurally_processed : Processed policy serves [] 7 0 (logOf [7]) := by
  rw [Processed, ite_eq_left (show policy.departure 7 from trivial)]
  refine ⟨[], 1, 0, [], ?_, by decide, by decide, trivial, ?_⟩
  · rfl
  · intro before h f after he
    have := congrArg List.length he
    simp at this

/-- Unlike a single changed-vector example, every later governing observation
reflects the deposit, independently of whether further tests are performed. -/
theorem governing_adoption (v : Fin 2) (i : Nat) (hi : 1 ≤ i) :
    ∀ s ∈ interface.governing () v i,
      [.request 7 0] <+: s.log ∧ serves.reflects 7 s.snapshot.weights := by
  intro s hs
  have hs' : s = source (ledger i) := hs
  subst s
  have hn : i ≠ 0 := by omega
  simp [ledger, hn, source, logOf, serves, Policy.snapshot, Policy.replay,
    Policy.step, policy]

theorem reads : ReadBinding system interface () := by
  intro g v i _
  constructor
  · rfl
  · by_cases hi : i = 0 <;>
      simp [system, interface, ledger, hi, List.eraseDups, List.eraseDupsBy,
        List.eraseDupsBy.loop]

theorem paths : PathBinding system interface () := by
  intro g v i _
  constructor
  · ext p
    simp [system, interface]
  · intro s hs
    have he : s = source (ledger i) := hs
    subst s
    rfl

theorem advertised : ∃ A : Advertisement (Fin 2), policy ∈ A.supports := by
  exact ⟨⟨{policy}, ⟨policy, rfl⟩,
    fun P h => by have : P = policy := h; subst P; exact admissible,
    fun P h => by
      have : P = policy := h
      subst P
      refine ⟨by simp [policy], by simp [policy], by simp [policy],
        by simp [policy], by simp [policy], ?_⟩
      intro s x t hx
      simp [Policy.step, hx],
    fun P h => by have : P = policy := h; subst P; exact serves⟩, rfl⟩

end Control

/-! Two-request FIFO service control. This is separate from the deliberately
small observation controls above: a queue must retain its per-request gate. -/
namespace FIFO

structure State where
  pending : List (Tx × Nat)
  done : List Tx
  deriving DecidableEq

def eligible (s : State) (h : Nat) : Bool :=
  match s.pending with
  | [] => false
  | (_, t) :: _ => decide (t ≤ h)

def pop (s : State) (h : Nat) : State :=
  if eligible s h then
    { pending := s.pending.drop 1, done := s.done ++ [s.pending.head!.1] }
  else s

def State.queue (s : State) : List Tx := s.pending.map Prod.fst

def popped (s : State) (h : Nat) : Finset Tx :=
  if eligible s h then {s.pending.head!.1} else ∅

def itemEligible (s : State) (h x : Nat) : Bool :=
  s.pending.any fun p => p.1 == x && decide (p.2 ≤ h)

def captures (L : CommittedLog) : List CommittedLog :=
  (List.range L.length).filterMap fun n =>
    match (L[n]? : Option Entry) with
    | some (.handoff _ _) => some (L.take (n + 1))
    | _ => none

theorem captures_append (L : CommittedLog) (e : Entry) :
    captures (L ++ [e]) = captures L ++
      (match e with | .handoff _ _ => [L ++ [e]] | _ => []) := by
  unfold captures
  simp only [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  have he : (List.range L.length).filterMap (fun n =>
      match ((L ++ [e])[n]? : Option Entry) with
      | some (Entry.handoff _ _) => some ((L ++ [e]).take (n + 1))
      | _ => none) =
    (List.range L.length).filterMap (fun n =>
      match (L[n]? : Option Entry) with
      | some (Entry.handoff _ _) => some (L.take (n + 1))
      | _ => none) := by
    apply List.filterMap_congr
    intro n hn
    have hn' := List.mem_range.mp hn
    rw [List.getElem?_append_left hn']
    rw [List.take_append_of_le_length (by omega)]
  apply congrArg₂ List.append he
  cases e <;> simp

theorem captures_split (pre suffix : CommittedLog) :
    captures (pre ++ suffix) = captures pre ++ (captures suffix).map (pre ++ ·) := by
  induction suffix using List.reverseRecOn with
  | nil => simp [captures]
  | append_singleton L e ih =>
    rw [← List.append_assoc, captures_append, ih, captures_append]
    cases e <;> simp [List.map_append, List.append_assoc]

theorem captures_length (L : CommittedLog) : (captures L).length = markers L := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L e ih =>
    rw [captures_append]
    cases e <;> simp [markers, List.filter_append, ih]

theorem captures_source (L C : CommittedLog) (mem : C ∈ captures L) :
    C <+: L ∧ ∃ before h f, C = before ++ [.handoff h f] := by
  induction L using List.reverseRecOn with
  | nil => simp [captures] at mem
  | append_singleton L e ih =>
    rw [captures_append] at mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨hp, hs⟩ := ih mem
      exact ⟨hp.trans (List.prefix_append L [e]), hs⟩
    · cases e with
      | request x t => simp at mem
      | handoff h f =>
        have he : C = L ++ [.handoff h f] := List.mem_singleton.mp mem
        subst C
        exact ⟨⟨[], by simp⟩, L, h, f, rfl⟩

def policy : Policy (Fin 3) where
  State := State
  init := ⟨[], []⟩
  request s x t := ⟨s.pending ++ [(x, t)], s.done⟩
  handoff s h _ := pop s h
  departure _ := False
  captured s v := if v = 0 ∨ v.val ∈ s.done then 1 else 0
  authorized x := x = 1 ∨ x = 2
  owner _ := none
  nonce := id
  deposit _ := True
  inert _ := False
  depositBacked _ := True
  -- The last two captures strictly before the tip are the installed roles.
  installedPair L :=
    ⟨(captures L).reverse[2]?.getD [], (captures L).reverse[1]?.getD []⟩

theorem two_request_fifo :
    let L := [.request 2 4, .request 1 4]
    (policy.replay L).1.pending = [(2, 4), (1, 4)] ∧
    (policy.replay (L ++ [.handoff 4 0])).1.pending = [(1, 4)] ∧
    (policy.replay (L ++ [.handoff 4 0, .handoff 4 0])).1.pending = [] ∧
    (policy.replay (L ++ [.handoff 4 0, .handoff 4 0])).1.done = [2, 1] := by
  simp [Policy.replay, Policy.step, Policy.replayKey, policy, pop, eligible]

theorem gates_do_not_reserve_capacity :
    (policy.replay [.request 2 5, .request 1 4, .handoff 4 0]).1.pending =
      [(2, 5), (1, 4)] ∧
    (policy.replay [.request 2 5, .request 1 4, .handoff 5 0]).1.pending = [(1, 4)] := by
  simp [Policy.replay, Policy.step, Policy.replayKey, policy, pop, eligible]

theorem authorized_requests_are_distinct :
    Fresh policy [.request 2 4] 1 ∧ Fresh policy [.request 1 4] 2 := by
  simp [Fresh, Policy.replay, Policy.step, Policy.replayKey, policy]

theorem done_mono (s : policy.State × List (Option (Fin 3) × Nat))
    (L : CommittedLog) : s.1.done ⊆ (L.foldl policy.step s).1.done := by
  induction L generalizing s with
  | nil => exact List.Subset.refl _
  | cons e L ih =>
    apply List.Subset.trans _ (ih _)
    cases e with
    | request x t =>
      simp only [Policy.step]
      split <;> exact List.Subset.refl _
    | handoff h f =>
      change s.1.done ⊆ (pop s.1 h).done
      by_cases he : eligible s.1 h = true
      · simpa only [pop, he, ↓reduceIte] using
          List.subset_append_left s.1.done [s.1.pending.head!.1]
      · simp [pop, he]

theorem popped_done (s : State) (h : Nat) (x : Tx) (hx : x ∈ popped s h) :
    x ∈ (pop s h).done := by
  unfold popped at hx
  split at hx
  · have he : x = s.pending.head!.1 := Finset.mem_singleton.mp hx
    subst x
    simp [pop, *, List.mem_append]
  · exact False.elim (Finset.notMem_empty x hx)

theorem queue_length (L : CommittedLog) : (policy.replay L).1.pending.length ≤ L.length := by
  induction L using List.reverseRecOn with
  | nil => simp [Policy.replay, policy]
  | append_singleton L e ih =>
    simp only [Policy.replay, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | request x t =>
      simp only [Policy.step]
      split
      · simpa [policy, Policy.replay, List.length_append] using Nat.add_le_add_right ih 1
      · simpa only [Policy.replay, List.length_append, List.length_singleton] using
          Nat.le_succ_of_le ih
    | handoff h f =>
      change (pop (policy.replay L).1 h).pending.length ≤ (L ++ [_]).length
      by_cases he : eligible (policy.replay L).1 h = true
      · simp only [pop, he, ↓reduceIte, List.length_drop, List.length_append,
          List.length_singleton]
        omega
      · simp only [pop, he, Bool.false_eq_true, ↓reduceIte, List.length_append,
          List.length_singleton]
        omega

theorem queue_seen (L : CommittedLog) :
    (policy.replay L).1.queue.Nodup ∧
    ∀ x ∈ (policy.replay L).1.queue, policy.replayKey x ∈ (policy.replay L).2 := by
  induction L using List.reverseRecOn with
  | nil => simp [Policy.replay, policy, State.queue]
  | append_singleton L e ih =>
    simp only [Policy.replay, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (policy.step (policy.replay L) e).1.queue.Nodup ∧
      ∀ x ∈ (policy.step (policy.replay L) e).1.queue,
        policy.replayKey x ∈ (policy.step (policy.replay L) e).2
    cases e with
    | request x t =>
      simp only [Policy.step]
      split
      next hx =>
        have hn : x ∉ (policy.replay L).1.queue := fun h => hx.2 (ih.2 x h)
        constructor
        · simpa [policy, State.queue] using ih.1.concat hn
        · intro y hy
          have hy' : y ∈ (policy.replay L).1.queue ++ [x] := by
            simpa [policy, State.queue] using hy
          rcases List.mem_append.mp hy' with hy' | hy'
          · exact List.mem_append_left _ (ih.2 y hy')
          · have he : y = x := List.mem_singleton.mp hy'
            subst y
            exact List.mem_append_right _ (by simp)
      next _ => exact ih
    | handoff h f =>
      change (pop (policy.replay L).1 h).queue.Nodup ∧
        ∀ x ∈ (pop (policy.replay L).1 h).queue, policy.replayKey x ∈ (policy.replay L).2
      by_cases he : eligible (policy.replay L).1 h = true
      · have hq : (pop (policy.replay L).1 h).queue = (policy.replay L).1.queue.drop 1 := by
          simp [pop, he, State.queue]
        rw [hq]
        exact ⟨ih.1.drop, fun x hx => ih.2 x (List.mem_of_mem_drop hx)⟩
      · simpa [pop, he] using ih

theorem keys_mono (s : policy.State × List (Option (Fin 3) × Nat)) (L : CommittedLog) :
    s.2 ⊆ (L.foldl policy.step s).2 := by
  induction L generalizing s with
  | nil => exact List.Subset.refl _
  | cons e L ih =>
    apply List.Subset.trans _ (ih _)
    cases e with
    | request x t =>
      simp only [Policy.step]
      split
      · exact List.subset_append_left _ _
      · exact List.Subset.refl _
    | handoff _ _ => exact List.Subset.refl _

theorem key_after_request (pre : CommittedLog) (x t : Nat) (suffix : CommittedLog)
    (hx : Fresh policy pre x) :
    policy.replayKey x ∈ (policy.replay (pre ++ [.request x t] ++ suffix)).2 := by
  have hm := keys_mono (policy.step (policy.replay pre) (.request x t)) suffix
  simp only [Policy.replay, List.foldl_append, List.foldl_cons, List.foldl_nil] at hm ⊢
  apply hm
  change policy.replayKey x ∈ (policy.step (policy.replay pre) (.request x t)).2
  simp [Policy.step, hx.1, hx.2]

theorem fresh_occurrence_unique (L pre before after suffix : CommittedLog) (x t ty : Nat)
    (hx : Fresh policy pre x) (hy : Fresh policy before x)
    (he : L = pre ++ .request x t :: suffix)
    (hf : L = before ++ .request x ty :: after) : t = ty := by
  have hp := List.prefix_or_prefix_of_prefix (show pre <+: L from ⟨_, he.symm⟩)
    (show before <+: L from ⟨_, hf.symm⟩)
  rcases hp with hp | hp
  · obtain ⟨tail, ht⟩ := hp
    have htail : .request x t :: suffix = tail ++ .request x ty :: after := by
      apply List.append_cancel_left (as := pre)
      simpa only [List.append_assoc, ← ht] using he.symm.trans hf
    cases tail with
    | nil => simpa using congrArg (fun l => l.head?) htail
    | cons e tail =>
      obtain ⟨hh, _⟩ := List.cons.inj htail
      subst e
      have hk := key_after_request pre x t tail hx
      have : ¬ policy.replayKey x ∈ (policy.replay before).2 := hy.2
      apply False.elim
      apply this
      simpa [← ht, List.append_assoc] using hk
  · obtain ⟨tail, ht⟩ := hp
    have htail : .request x ty :: after = tail ++ .request x t :: suffix := by
      apply List.append_cancel_left (as := before)
      simpa only [List.append_assoc, ← ht] using hf.symm.trans he
    cases tail with
    | nil => simpa using congrArg (fun l => l.head?) htail.symm
    | cons e tail =>
      obtain ⟨hh, _⟩ := List.cons.inj htail
      subst e
      have hk := key_after_request before x ty tail hy
      exact False.elim (hx.2 (by simpa [← ht, List.append_assoc] using hk))

theorem queue_occurrence (L : CommittedLog) :
    ∀ x t, (x, t) ∈ (policy.replay L).1.pending → policy.authorized x ∧
      ∃ before after, L = before ++ .request x t :: after ∧ Fresh policy before x := by
  induction L using List.reverseRecOn with
  | nil => simp [Policy.replay, policy]
  | append_singleton L e ih =>
    intro x t hx
    have hs : policy.replay (L ++ [e]) = policy.step (policy.replay L) e := by
      simp [Policy.replay]
    rw [hs] at hx
    cases e with
    | request y ty =>
      simp only [Policy.step] at hx
      split at hx
      next hy =>
        have hm : (x, t) ∈ (policy.replay L).1.pending ++ [(y, ty)] := hx
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨ha, before, after, he, hf⟩ := ih x t hm
          refine ⟨ha, before, after ++ [.request y ty], ?_, hf⟩
          simp only [he, List.append_assoc, List.cons_append]
        · have he := List.mem_singleton.mp hm
          cases he
          exact ⟨hy.1, L, [], rfl, hy⟩
      next _ =>
        obtain ⟨ha, before, after, he, hf⟩ := ih x t hx
        refine ⟨ha, before, after ++ [.request y ty], ?_, hf⟩
        simp only [he, List.append_assoc, List.cons_append]
    | handoff h f =>
      change (x, t) ∈ (pop (policy.replay L).1 h).pending at hx
      have hm : (x, t) ∈ (policy.replay L).1.pending := by
        by_cases he : eligible (policy.replay L).1 h = true
        · simp only [pop, he, ↓reduceIte] at hx
          exact List.mem_of_mem_drop hx
        · simpa [pop, he] using hx
      obtain ⟨ha, before, after, he, hf⟩ := ih x t hm
      refine ⟨ha, before, after ++ [.handoff h f], ?_, hf⟩
      simp only [he, List.append_assoc, List.cons_append]

theorem zero_gate_wait (pre : CommittedLog) (x t : Nat) (_fresh : Fresh policy pre x)
    (ordered : EpochsThrough pre t) :
    ∀ before y ty after, pre = before ++ .request y ty :: after →
      ty ≤ t := by
  intro before y ty after he
  have hm : Entry.request y ty ∈ pre := by simp [he]
  exact ordered _ hm

theorem pending_stamp (pre mid : CommittedLog) (x t ty : Nat)
    (fresh : Fresh policy pre x)
    (mem : (x, ty) ∈ (policy.replay (pre ++ [.request x t] ++ mid)).1.pending) :
    ty = t := by
  obtain ⟨_, before, after, he, hf⟩ := queue_occurrence _ x ty mem
  exact fresh_occurrence_unique _ before pre mid after x ty t hf fresh he (by simp)

theorem assigned_gate (pre mid : CommittedLog) (x t h : Nat)
    (fresh : Fresh policy pre x)
    (assigned : x ∈ popped (policy.replay (pre ++ [.request x t] ++ mid)).1 h) :
    t ≤ h := by
  generalize hs : (policy.replay (pre ++ [.request x t] ++ mid)).1 = s at assigned
  unfold popped at assigned
  split at assigned
  next ready =>
    have hx : x = s.pending.head!.1 := Finset.mem_singleton.mp assigned
    cases hp : s.pending with
    | nil => simp [eligible, hp] at ready
    | cons p tail =>
      have hm : (x, p.2) ∈ (policy.replay (pre ++ [.request x t] ++ mid)).1.pending := by
        rw [hs, hp]
        have he : x = p.1 := by simpa [hp] using hx
        rw [he]
        exact List.mem_cons_self
      have ht := pending_stamp pre mid x t p.2 fresh hm
      simpa [eligible, hp, ht] using ready
  next _ => simp at assigned

theorem gate_ready (pre mid : CommittedLog) (x t h : Nat)
    (fresh : Fresh policy pre x) (due : t ≤ h)
    (mem : x ∈ (policy.replay (pre ++ [.request x t] ++ mid)).1.queue) :
    itemEligible (policy.replay (pre ++ [.request x t] ++ mid)).1 h x = true := by
  obtain ⟨p, hp, hx⟩ := List.mem_map.mp mem
  have he : p = (x, t) := by
    apply Prod.ext hx
    apply pending_stamp pre mid x t p.2 fresh
    have he : (x, p.2) = p := Prod.ext hx.symm rfl
    rw [he]
    exact hp
  subst p
  simp only [itemEligible, List.any_eq_true]
  exact ⟨(x, t), hp, by simp [due]⟩

theorem pop_capacity (s : State) (h : Nat) : (popped s h).card ≤ 1 := by
  unfold popped
  split <;> simp

theorem pop_queue (s : State) (h : Nat) :
    (pop s h).queue = s.queue.drop (popped s h).card := by
  unfold popped pop
  split <;> simp [State.queue]

theorem pop_order (s : State) (h : Nat) :
    (popped s h).toList.Perm (s.queue.take (popped s h).card) := by
  by_cases ready : eligible s h = true
  · cases hp : s.pending with
    | nil => simp [eligible, hp] at ready
    | cons p tail => simp [popped, ready, State.queue, hp]
  · simp [popped, ready]

theorem head_eligible (p : Tx × Nat) (tail : List (Tx × Nat)) (done : List Tx)
    (h : Nat) (unique : ((p :: tail).map Prod.fst).Nodup) :
    itemEligible ⟨p :: tail, done⟩ h p.1 = decide (p.2 ≤ h) := by
  have hn : p.1 ∉ tail.map Prod.fst := (List.nodup_cons.mp unique).1
  have ht : (tail.any fun q => q.1 == p.1 && decide (q.2 ≤ h)) = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨q, hq, heq⟩ := List.any_eq_true.mp he
    have heq' : q.1 = p.1 := (by simpa using heq : q.1 = p.1 ∧ q.2 ≤ h).1
    exact hn (List.mem_map.mpr ⟨q, hq, heq'⟩)
  simp [itemEligible, ht]

theorem work_conserving (pre : CommittedLog) (h : Nat) :
    (popped (policy.replay pre).1 h).card =
      min 1 (((policy.replay pre).1.queue).takeWhile
        (itemEligible (policy.replay pre).1 h)).length := by
  have unique := (queue_seen pre).1
  generalize hs : (policy.replay pre).1 = s at unique ⊢
  cases s with
  | mk pending done =>
    cases pending with
    | nil => simp [popped, eligible, State.queue]
    | cons p tail =>
      have he := head_eligible p tail done h unique
      by_cases ready : p.2 ≤ h
      · simp [popped, eligible, State.queue, he, ready]
      · simp [popped, eligible, State.queue, he, ready]

def reflects (x : Tx) (w : Weight (Fin 3)) : Prop :=
  ∃ v : Fin 3, v.val = x ∧ v ≠ 0 ∧ w v = 1

def installation (C pre : CommittedLog) (h f : Nat) : Prop :=
  C <+: pre ∧ (∃ before hc fc, C = before ++ [.handoff hc fc]) ∧
    C ∈ policy.installed (pre ++ [.handoff h f])

theorem install_next (pre mid : CommittedLog) (hc fc h f : Nat)
    (zero : markers mid = 0) :
    installation (pre ++ [.handoff hc fc]) (pre ++ [.handoff hc fc] ++ mid) h f := by
  have hm : captures mid = [] := by
    have := (captures_length mid).trans zero
    simpa using this
  have split : captures (pre ++ [.handoff hc fc] ++ mid) =
      captures (pre ++ [.handoff hc fc]) := by
    calc
      _ = captures (pre ++ [.handoff hc fc]) ++
          (captures mid).map ((pre ++ [.handoff hc fc]) ++ ·) := captures_split _ _
      _ = _ := by simp [hm]
  refine ⟨List.prefix_append _ _, ⟨pre, hc, fc, rfl⟩, ?_⟩
  change pre ++ [.handoff hc fc] ∈
    [((captures ((pre ++ [.handoff hc fc] ++ mid) ++ [.handoff h f])).reverse)[2]?.getD [],
     ((captures ((pre ++ [.handoff hc fc] ++ mid) ++ [.handoff h f])).reverse)[1]?.getD []]
  rw [captures_append, split, captures_append]
  simp

theorem selected_source (L C : CommittedLog) (mem : C ∈ policy.installed L)
    (nonempty : C ≠ []) : C ∈ captures L := by
  have index_mem : ∀ n : Nat, C = (captures L).reverse[n]?.getD [] → C ∈ captures L := by
    intro n eq
    cases he : (captures L).reverse[n]? with
    | none => exact False.elim (nonempty (by simpa [he] using eq))
    | some value =>
      have hv : C = value := by simpa [he] using eq
      rw [hv]
      exact List.mem_reverse.mp (List.mem_of_getElem? he)
  change C ∈ [(captures L).reverse[2]?.getD [], (captures L).reverse[1]?.getD []] at mem
  rcases List.mem_cons.mp mem with he | mem
  · exact index_mem 2 he
  · exact index_mem 1 (List.mem_singleton.mp mem)

theorem not_installed_before_next (pre mid : CommittedLog) (hc fc : Nat)
    (zero : markers mid = 0) :
    pre ++ [.handoff hc fc] ∉ policy.installed (pre ++ [.handoff hc fc] ++ mid) := by
  let C := pre ++ [.handoff hc fc]
  have hm : captures mid = [] := by simpa using (captures_length mid).trans zero
  have he : captures (C ++ mid) = captures pre ++ [C] := by
    rw [captures_split C mid, hm]
    simpa [C] using captures_append pre (.handoff hc fc)
  have impossible : ∀ n : Nat, C ≠ (captures pre).reverse[n]?.getD [] := by
    intro n eq
    cases hv : (captures pre).reverse[n]? with
    | none => have hz : C = [] := by simpa [hv] using eq
              have := congrArg List.length hz
              simp [C] at this
    | some value =>
      have hc : C = value := by simpa [hv] using eq
      have hp := (captures_source pre value
        (List.mem_reverse.mp (List.mem_of_getElem? hv))).1.length_le
      have hl := congrArg List.length hc
      simp [C] at hl
      omega
  intro mem
  change C ∈ [(captures (C ++ mid)).reverse[2]?.getD [],
    (captures (C ++ mid)).reverse[1]?.getD []] at mem
  simp only [he, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.getElem?_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at mem
  exact mem.elim (impossible 1) (impossible 0)

theorem retire_capture (pre suffix : CommittedLog) (hc fc : Nat)
    (many : 3 ≤ markers suffix) :
    pre ++ [.handoff hc fc] ∉ policy.installed (pre ++ [.handoff hc fc] ++ suffix) := by
  let C := pre ++ [.handoff hc fc]
  have length : 3 ≤ (captures suffix).reverse.length := by simpa [captures_length] using many
  have lenmap : 3 ≤ ((captures suffix).reverse.map (C ++ ·)).length := by simpa using length
  intro mem
  change C ∈ [((captures (C ++ suffix)).reverse)[2]?.getD [],
    ((captures (C ++ suffix)).reverse)[1]?.getD []] at mem
  rw [captures_split C suffix, List.reverse_append, ← List.map_reverse] at mem
  have mem' : C = ((captures suffix).reverse.map (C ++ ·))[2]?.getD [] ∨
      C = ((captures suffix).reverse.map (C ++ ·))[1]?.getD [] := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false,
      List.getElem?_append_left (by omega : 2 < ((captures suffix).reverse.map (C ++ ·)).length),
      List.getElem?_append_left (by omega : 1 < ((captures suffix).reverse.map (C ++ ·)).length)]
      using mem
  have impossible : ∀ n, n < (captures suffix).reverse.length →
      C ≠ ((captures suffix).reverse.map (C ++ ·))[n]?.getD [] := by
    intro n hn eq
    have hn' : n < ((captures suffix).reverse.map (C ++ ·)).length := by simpa using hn
    rw [List.getElem?_eq_getElem hn', Option.getD_some, List.getElem_map] at eq
    have hs := captures_source suffix ((captures suffix).reverse[n])
      (List.mem_reverse.mp (List.getElem_mem hn))
    obtain ⟨before, h, f, he⟩ := hs.2
    have hl := congrArg List.length eq
    simp only [List.length_append] at hl
    rw [he] at hl
    simp at hl
  rcases mem' with he | he
  · exact impossible 2 (by omega) he
  · exact impossible 1 (by omega) he

theorem first_marker (L : CommittedLog) (positive : 0 < markers L) :
    ∃ mid h f suffix, L = mid ++ .handoff h f :: suffix ∧ markers mid = 0 := by
  induction L with
  | nil => simp [markers] at positive
  | cons e L ih =>
    cases e with
    | handoff h f => exact ⟨[], h, f, L, rfl, rfl⟩
    | request x t =>
      have hp : 0 < markers L := by simpa [markers] using positive
      obtain ⟨mid, h, f, suffix, he, hz⟩ := ih hp
      exact ⟨.request x t :: mid, h, f, suffix, by simp [he], by simpa [markers] using hz⟩

theorem selected_after_install (L C : CommittedLog) (mem : C ∈ policy.installed L)
    (nonempty : C ≠ []) :
    ∃ mid h f suffix, L = C ++ mid ++ [.handoff h f] ++ suffix ∧
      installation C (C ++ mid) h f := by
  obtain ⟨hp, before, hc, fc, he⟩ := captures_source L C (selected_source L C mem nonempty)
  obtain ⟨tail, ht⟩ := hp
  have positive : 0 < markers tail := by
    by_contra hn
    have hz : markers tail = 0 := by omega
    apply not_installed_before_next before tail hc fc hz
    simpa [← he, ht] using mem
  obtain ⟨mid, h, f, suffix, hs, hz⟩ := first_marker tail positive
  refine ⟨mid, h, f, suffix, ?_, ?_⟩
  · simp [← ht, hs]
  · simpa [he] using install_next before mid hc fc h f hz

theorem reflects_pop (pre : CommittedLog) (x h f : Nat) (auth : policy.authorized x)
    (hx : x ∈ popped (policy.replay pre).1 h) :
    reflects x (policy.snapshot (pre ++ [.handoff h f])).2 := by
  have hd := popped_done (policy.replay pre).1 h x hx
  have he : (policy.replay (pre ++ [.handoff h f])).1 = pop (policy.replay pre).1 h := by
    simp only [Policy.replay, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Policy.step]; rfl
  rcases auth with rfl | rfl
  · refine ⟨1, rfl, by decide, ?_⟩
    change (if (1 : Fin 3) = 0 ∨ 1 ∈ (policy.replay (pre ++ [.handoff h f])).1.done
      then 1 else 0) = 1
    rw [he]
    simp [hd]
  · refine ⟨2, rfl, by decide, ?_⟩
    change (if (2 : Fin 3) = 0 ∨ 2 ∈ (policy.replay (pre ++ [.handoff h f])).1.done
      then 1 else 0) = 1
    rw [he]
    simp [hd]

def serves : policy.Serves where
  due _ _ t := t
  backlog pre _ := (policy.replay pre).1.queue.length
  churn := 1
  churn_pos := by decide
  baseDelay := 0
  reflects := reflects
  backlog_bound := by intro pre _; simpa [State.queue] using queue_length pre
  finalizedGate _ _ := 0
  assigned pre x h _ := x ∈ popped (policy.replay pre).1 h
  installation := installation
  superseded _ _ _ := False
  superseded_sound := by simp
  fair := by intros; omega
  gate_le_due := by intros; exact Nat.zero_le _
  entrantEffect := by
    intro pre x t pending hc fc mid h f _ fresh _ _ assigned _ _ _ _ _
    exact reflects_pop _ x hc fc fresh.1 assigned
  effect := by intros; contradiction
  persists := by
    intro L x suffix hx _
    rcases hx with ⟨v, hv, hn, hw⟩
    refine ⟨v, hv, hn, ?_⟩
    have hd : v.val ∈ (policy.replay L).1.done := by
      simpa [Policy.snapshot, policy, hn] using hw
    have hm := done_mono (policy.replay L) suffix hd
    simpa [Policy.snapshot, Policy.replay, List.foldl_append, policy, hn] using hm
  nonconstant := by
    refine ⟨[], 1, 0, [], 0, 0, ?_, by decide, ?_⟩
    · simp [Fresh, Policy.replay, policy]
    · intro he
      have hv := congrFun he 1
      simp [Policy.snapshot, Policy.replay, Policy.step, Policy.replayKey,
        policy, pop, eligible] at hv

theorem admissible : policy.Admissible := by
  refine ⟨?_, ?_⟩
  · intro L _
    have h0 : (policy.snapshot L).2 0 = 1 := by simp [Policy.snapshot, policy]
    have hle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 3)))
      (f := (policy.snapshot L).2) (fun v _ => Nat.zero_le _) (Finset.mem_univ 0)
    change 0 < ∑ v ∈ (Finset.univ : Finset (Fin 3)), (policy.snapshot L).2 v
    omega
  · intros; rfl

theorem two_request_changes :
    (policy.snapshot []).2 1 = 0 ∧ (policy.snapshot []).2 2 = 0 ∧
    let L : CommittedLog := [.request 2 4, .request 1 4, .handoff 4 0, .handoff 5 0]
    (policy.snapshot L).2 1 = 1 ∧ (policy.snapshot L).2 2 = 1 ∧
    serves.reflects 1 (policy.snapshot L).2 ∧ serves.reflects 2 (policy.snapshot L).2 := by
  constructor
  · simp [Policy.snapshot, Policy.replay, policy]
  constructor
  · simp [Policy.snapshot, Policy.replay, policy]
  dsimp only
  have hw : (policy.snapshot
      [.request 2 4, .request 1 4, .handoff 4 0, .handoff 5 0]).2 = unit := by
    funext v
    have hv : v = 0 ∨ v = 1 ∨ v = 2 := by
      rcases v with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    rcases hv with rfl | rfl | rfl <;>
      simp [Policy.snapshot, Policy.replay, Policy.step, Policy.replayKey,
        policy, pop, eligible, unit]
  rw [hw]
  exact ⟨rfl, rfl, ⟨1, rfl, by decide, rfl⟩, ⟨2, rfl, by decide, rfl⟩⟩

/-- Non-unit public churn conversion: one unit of service fits inside one
advertised allowance even when epoch and handoff clocks differ. -/
theorem backlog_allowance (backlog E H u : Nat) (h : H ≤ u * E) :
    ((backlog + 1) / 1) * H ≤ ((backlog + 1) * u) * E := by
  simpa only [Nat.div_one, Nat.mul_assoc] using Nat.mul_le_mul_left (backlog + 1) h

theorem captures_and_turnover :
    let C : CommittedLog := [.request 2 4, .handoff 4 0]
    C ∉ policy.installed C ∧
    C ∈ policy.installed (C ++ [.handoff 5 0]) ∧
    C ∈ policy.installed (C ++ [.handoff 5 0, .handoff 6 0]) ∧
    C ∉ policy.installed (C ++ [.handoff 5 0, .handoff 6 0, .handoff 7 0]) := by
  simp [Policy.installed, InstalledPair.logs, policy, captures, List.range_succ]

def service : Service := ⟨2, by decide, 3, by decide, 3, by decide, by decide, 2, by decide⟩

def binding (D : Service) (hD : D.handoffInterval ≤ D.epochsPerChurnUnit * D.epochDuration) :
    ServiceBinding policy serves D where
  operationEffect := reflects
  operationConflict := policy.conflicts
  queue := State.queue
  eligible s h _ x := itemEligible s h x
  popped s h _ := FIFO.popped s h
  installedCapture := installation
  installationExact := by intros; rfl
  installationSource := by intros; assumption
  selectedAfterInstall := selected_after_install
  installNext := by
    intro pre hc fc mid h f C hz _ _
    exact install_next pre mid hc fc h f hz
  retire := by
    intro pre hc fc suffix C many
    exact retire_capture pre suffix hc fc many
  noGenesisAfterThree := by
    intro L many mem
    have len : 3 ≤ (captures L).reverse.length := by simpa [captures_length] using many
    have impossible : ∀ n : Nat, n < (captures L).reverse.length →
        (captures L).reverse[n]?.getD [] ≠ [] := by
      intro n hn eq
      rw [List.getElem?_eq_getElem hn, Option.getD_some] at eq
      obtain ⟨_, pre, h, f, he⟩ := captures_source L ((captures L).reverse[n])
        (List.mem_reverse.mp (List.getElem_mem hn))
      have hl := congrArg List.length (he.symm.trans eq)
      simp at hl
    change [] ∈ [(captures L).reverse[2]?.getD [], (captures L).reverse[1]?.getD []] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    exact mem.elim (fun h => impossible 2 (by omega) h.symm)
      (fun h => impossible 1 (by omega) h.symm)
  rotationCaptured := by intros; rfl
  activationCaptured := by intros; rfl
  rotationQueue := by intros; rfl
  activationQueue := by intros; rfl
  gateWait _ _ _ := 0
  gateWaitCovers := by
    intro pre x t _ ordered
    refine ⟨by simp [serves], ?_⟩
    intro before y ty after he _ _
    have ht := ordered_through pre x t ordered (.request y ty) (by simp [he])
    exact ⟨ht, Nat.zero_le _⟩
  gateAndDrainBound := by
    intro pre x t _ _
    simpa [serves] using backlog_allowance (serves.backlog pre x) D.epochDuration
      D.handoffInterval D.epochsPerChurnUnit hD
  assignment := by intros; rfl
  queueInit := rfl
  queueAfterRequest := by intros; simp [policy, State.queue]
  reflection := by intros; rfl
  conflict := by intros; rfl
  rank := by intros; rfl
  queuedFresh := by
    intro pre
    refine ⟨(queue_seen pre).1, ?_⟩
    intro x hx
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hx
    obtain ⟨ha, before, after, hl, hf⟩ := queue_occurrence pre p.1 p.2 hp
    rw [he] at ha hf hl
    exact ⟨ha, before, p.2, after, hl, hf⟩
  actualCapacity := by intros; exact pop_capacity _ _
  assignedGate := by
    intro pre x t mid h f fresh assigned
    exact ⟨assigned_gate pre mid x t h fresh assigned, Nat.zero_le _⟩
  workConserving := by intros; exact work_conserving _ _
  gateReady := by
    intro pre x t mid h f fresh due _ mem
    exact gate_ready pre mid x t h fresh due mem
  queueAfterPop := by intros; exact pop_queue _ _
  newlyReflectedOnlyPopped := by intros; contradiction
  batchUnopposed _ _ _ _ := True
  batchUnopposedExact := by intros; simp [serves, policy]
  popEffect := by intros; contradiction
  departureWeight := by intros; contradiction
  popOrder := by intros; exact pop_order _ _

theorem two_request_inhabited (D : Service)
    (hD : D.handoffInterval ≤ D.epochsPerChurnUnit * D.epochDuration) :
    Nonempty (ServiceBinding policy serves D) ∧
      Fresh policy [] 1 ∧ Fresh policy [.request 1 0] 2 :=
  ⟨⟨binding D hD⟩, by simp [Fresh, Policy.replay, policy],
    by simp [Fresh, Policy.replay, Policy.step, Policy.replayKey, policy]⟩

end FIFO

end

end Consensus.Draft.Valset

end
