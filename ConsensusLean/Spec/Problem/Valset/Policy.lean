module
public import ConsensusLean.Spec.Problem.CorrectProtocol

/-! # Committed validator-set policy and public service contract

Frozen policy replay, admission, integrity and FIFO service semantics. -/

@[expose] public section
namespace Consensus.Valset
noncomputable section
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V]
variable {S : System V}

/-- Protocol key slots, fixed before a run chooses its key-to-person map. -/
abbrev Slot (V : Type) [Fintype V] := Fin (Fintype.card V)

/-- Read a slot vector over persons through the run's fixed key map. -/
def pull (e : Slot V ≃ V) (w : Weight (Slot V)) : Weight V :=
  fun v => w (e.symm v)

structure Service (Idx : Type) where
  epochDuration : Nat
  epochDuration_pos : 0 < epochDuration
  handoffInterval : Idx → Nat
  handoffInterval_pos : ∀ idx, 0 < handoffInterval idx
  /-- Capture, install, then retire the previous governor. -/
  adoptionHandoffs : Nat
  adoptionHandoffs_ge_three : 3 ≤ adoptionHandoffs
  adoptionHandoffs_le_three : adoptionHandoffs ≤ 3
  /-- Public per-unit allowance covers gate waiting AND FIFO service. -/
  epochsPerChurnUnit : Idx → Nat
  epochsPerChurnUnit_pos : ∀ idx, 0 < epochsPerChurnUnit idx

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

/-- Capture-source prefixes, in committed marker order. -/
def markerPrefixes (L : CommittedLog) : List CommittedLog :=
  (List.range L.length).filterMap fun i =>
    match (L[i]? : Option Entry) with
    | some (.handoff _ _) => some (L.take (i + 1))
    | _ => none

/-- Capture zero is genesis; capture j ends at the j-th marker. -/
def markerCapture (L : CommittedLog) (j : Nat) : CommittedLog :=
  if j = 0 then [] else (markerPrefixes L).getD (j - 1) []

/-- The installed roles lag the latest capture by two and one markers. -/
def markerPair (L : CommittedLog) : InstalledPair :=
  ⟨markerCapture L (markers L - 2), markerCapture L (markers L - 1)⟩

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
  conflictsFixed : conflicts = P.conflicts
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
structure ServiceBinding {Idx : Type} (P : Policy V) (Q : P.Serves) (D : Service Idx) where
  /-- Pin previous/current roles, not just membership in the installed pair. -/
  installedPairExact : ∀ L, P.installedPair L = markerPair L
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
  gateAndDrainBound : ∀ idx pre x t, Fresh P pre x → LogOrdered (pre ++ [.request x t]) →
    gateWait pre x t * D.epochDuration +
      ((Q.backlog pre x + Q.churn) / Q.churn) * D.handoffInterval idx ≤
    (Q.baseDelay + (Q.backlog pre x + 1) * D.epochsPerChurnUnit idx) * D.epochDuration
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
  supports : Set (Policy (Slot V))
  nonempty : supports.Nonempty
  admissible : ∀ P ∈ supports, P.Admissible
  integrity : ∀ P ∈ supports, P.Integrity
  serves : ∀ P ∈ supports, P.Serves

/-- Timing and policy service semantics are fixed by the problem, not selected
by the implementation or a correctness proof. None advertises static only. -/
structure CapabilityContract (Prog : Type) where
  base : Contract Prog
  service : Service base.Idx
  advertisement : (V : Type) → [Fintype V] → [DecidableEq V] →
    Option (Advertisement V) := fun _ => none
  serviceBinding : ∀ (V : Type) [Fintype V] [DecidableEq V] (C : Advertisement V),
    advertisement V = some C → ∀ M (h : M ∈ C.supports),
      Nonempty (ServiceBinding M (C.serves M h) service)

/-- The instance builds a registry from this narrower interface. No full-block/FG-state
callback is allowed to affect policy replay except through committed entries.
Admissibility is certified only for policies in an advertisement, not required to
construct the total operational shape at unsupported policies. -/
structure FGPolicy (n : Nat) where
  policy : Policy (Fin n)
  decode : Nat → List Tx
  epochOf : Nat → Nat

end
end Consensus.Valset
end
