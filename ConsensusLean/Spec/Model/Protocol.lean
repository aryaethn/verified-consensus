module
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Fintype.Card
public import ConsensusLean.Spec.Problem.Basic
public import ConsensusLean.Spec.Model.Objects

@[expose] public section

/-! # The protocol interface (L1)

What a protocol supplies to the execution model: its types, who may act in
each role (closed selection syntax), a state machine, its output ledgers (one
per output identifier of its schema), and its slashing rule. There is no slot,
proposer or block here: a proposer is a role whose selection has one key and
whose duty acts at the proposal time, and blocks are items of the protocol.

Honest code knows the public parameters `n`, `ΔAC` and `ΔFG`, its own key
(`init` and `restore` receive it) and its own role membership (`init` receives
it). It never sees other nodes' membership, the PKI, the
fault profile, the GST, the awake profile, the submission or relay functions, or
the hash function: the engine gives it its own and relayed transactions (at its
ticks) and the digests of the items it receives or signs. Dispatch is engine-side:
a candidate is signed only if the key is selected for both the duty and candidate roles.
Hiding the selection
from honest code buys nothing against the all-knowing adversary, and
the model does not attempt it. -/

namespace Consensus.Model

/-- The public parameters that honest code may depend on: the number of
validators and the two delay bounds (`Env.ΔAC`, `Env.ΔFG`). -/
structure Public where
  n : Nat
  ΔAC : Time
  ΔAC_pos : 0 < ΔAC
  ΔFG : Time
  ΔFG_pos : 0 < ΔFG

/-- Validator keys: the public key space `Fin n`. The run's PKI maps keys to
validators. -/
abbrev Key (pub : Public) := Fin pub.n

/-- Closed selection syntax: a fixed public set of keys (everybody is
`.fixed univ`), or some set of `m` keys (all keys if `m ≥ n`) chosen by the
run. The run picks one admissible set per role. -/
inductive SelSpec (n : Nat) where
  | fixed (S : Finset (Fin n))
  | sized (m : Nat)

namespace SelSpec

variable {n : Nat}

/-- `S` is an admissible selection for the specification. -/
def Admits : SelSpec n → Finset (Fin n) → Prop
  | .fixed T, S => S = T
  | .sized m, S => S.card = min m n

end SelSpec

/-- Engine-only release dependency policy. Readiness depends monotonically on held
objects, not on hashes or the protocol's acceptance state. -/
structure DependencyPolicy (Object : Type) where
  ready : List Object → Object → Bool
  mono : ∀ held held' o, held ⊆ held' → ready held o = true →
    ready held' o = true

/-- No dependency restrictions. -/
def DependencyPolicy.trivial (Object : Type) : DependencyPolicy Object where
  ready := fun _ _ => true
  mono := fun _ _ _ _ _ => rfl

/-- **Vote authentication available to a node** (installed at `init`, kept across restarts by
the protocol): `check k r d z` verifies evidence `z` presented with vote data `d` claimed signed
by key `k` in role `r`; `own r d` issues evidence for the node's *own* vote data `d` in role `r`
(`none` when its key is not eligible). The node cannot query the eligibility of another key or
enumerate evidence; it only checks what is presented and copies what it holds. -/
structure VoteIO (Tok Role Data : Type) (n : Nat) where
  check : Fin n → Role → Data → Tok → Bool
  own : Role → Data → Option Tok

/-- A protocol for public parameters `pub`, with output identifiers `Out`. -/
structure Protocol (pub : Public) (Out : Type) : Type 1 where
  State : Type
  /-- Read history and per-cut consumption from consecutive states. -/
  weights : StateWeights (Fin pub.n) Out State := {}
  /-- Signing roles. A signature binds its role. -/
  Role : Type
  /-- Duties: each executes, at the times `duties` lists it, only when its role (`role`) selects
  the key; each candidate it returns is signed in that candidate's role (`candidateRole`). -/
  Duty : Type
  /-- Items: what the engine hashes (for example block headers). -/
  Item : Type
  /-- Protocol data. -/
  Body : Type
  /-- What a restart keeps. -/
  Durable : Type
  decRole : DecidableEq Role
  decItem : DecidableEq Item
  decBody : DecidableEq Body
  /-- Items are countable, so an injective hash exists. -/
  cntItem : Countable Item
  /-- Vote-authentication evidence (an abstract, copyable carrier; infinite, so distinct
  evidence exists for every canonical vote claim). Default: `Nat`, for protocols with no
  delegated vote authentication; its decidable equality and infinitude are instance-implicit. -/
  Token : Type := Nat
  [decToken : DecidableEq Token]
  [infToken : Infinite Token]
  /-- The vote data authenticated by evidence (the signed vote without its evidence);
  `Empty` for a protocol that delegates no vote authentication. -/
  VoteData : Type := Empty
  /-- The signer and role a vote data claims (pure, read off the data). -/
  claim : VoteData → Option (Fin pub.n × Role) := fun _ => none
  /-- The evidence carrier can represent every canonical claim: some injection of the vote
  data that claim a signer and role into `Token`. A canonical claim `(k, r, d)` is determined
  by `d`, so this is what lets distinct canonical claims get distinct evidence
  (`VoteVerification`). No default: every protocol supplies it. -/
  tokensCover : Nonempty ({d : VoteData // (claim d).isSome} ↪ Token)
  /-- The data bodies whose role membership is authenticated by evidence, not by the
  credential binding. -/
  voteBody : Body → Bool := fun _ => false
  /-- Parse a canonical signed vote object into its claimed signer, role, vote data and
  presented evidence (a parser, not a membership test); `none` on any other object. -/
  presented : Obj pub.n Role Item Body → Option ((Fin pub.n × Role × VoteData) × Token) :=
    fun _ => none
  /-- Who may act in each role: public, closed syntax; the run picks an
  admissible set of keys. -/
  selSpec : Role → SelSpec pub.n
  role : Duty → Role
  /-- The role authorizing a candidate, including a queued historical message.
  Both the duty role and this role must select the signing key. -/
  candidateRole : Duty → Msg Item Body → Role := fun d _ => role d
  /-- The signing population whose participation is observed at time `t`.
  `none` observes the whole population; `some r` observes the actual selection
  of role `r`. This public query cannot inspect state, faults or awake profiles. -/
  participationRole : Time → Option Role := fun _ => none
  /-- The duties due at a time, in the order the engine runs them (one after
  the other, each from the state the previous one left). -/
  duties : Time → List Duty
  /-- The duties the engine runs at a delivery at the given time, in order,
  after `process` and before gossip, so that what a receipt makes the node
  emit leaves at the delivery's own time. Default: none. -/
  deliverDuties : Time → List Duty := fun _ => []
  /-- The initial state, given the own key, its actual role membership, and its vote
  authentication (`VoteIO`). -/
  init : Key pub → (Role → Bool) → VoteIO Token Role VoteData pub.n → State
  /-- The clock update at a tick, with the node's cumulative own and relayed transactions
  so far. -/
  clock : State → Time → List Tx → State
  /-- Duty `d`: the new state and ordered candidates. A candidate `m` is signed in
  `candidateRole d m` (by default the duty's role `role d`), and only if both that role and the
  duty's role select the key; otherwise it is dropped. The duty's role gates execution: an
  unselected duty does not execute. For a selected duty the engine applies
  the state even if candidates are refused. Own membership is known at init;
  there is no release feedback, no fault or awake oracle, and no other nodes'
  membership. A later duty (also within the tick)
  learns of a successful release only through `recordOwn`. A purely local
  step returns `[]`. Candidates are released in list order through `releaseAll`;
  each successful release updates holdings before the next candidate's guards. -/
  act : State → Duty → State × List (Msg Item Body × List (Obj pub.n Role Item Body))
  /-- Unsigned objects (items allowed). Relay of received objects is done here,
  by carrying them. -/
  gossip : State → Time → List (Msg Item Body × List (Obj pub.n Role Item Body))
  /-- Processing a raw arrival, with the digests of the items it contains.
  Total: any object, at any time, regardless of dependency readiness.
  Buffering, retries and consensus admission belong to the protocol. -/
  process : State → Obj pub.n Role Item Body → List (Item × Nat) → State
  /-- Dependencies held before release. This does not restrict raw arrivals. -/
  dependencies : DependencyPolicy (Obj pub.n Role Item Body) := .trivial _
  /-- Recording an object the node has just released, with the digests of the
  items it contains. -/
  recordOwn : State → Obj pub.n Role Item Body → List (Item × Nat) → State
  durable : State → Durable
  /-- The state after a restart of the node with the given key, from what it
  kept, at the restart time. -/
  restore : Key pub → Durable → Time → State
  /-- The output ledgers, one per output identifier. -/
  out : Out → State → Ledger
  /-- The slashing rule: two objects that, signed by one validator, convict
  it. -/
  conflicts : Obj pub.n Role Item Body → Obj pub.n Role Item Body → Bool
  /-- The FG attestation objects: delivered within the FG delay `ΔFG` instead of `ΔAC`
  (`CommLog.fgAtt`, through `Run.log`). Every other object is delivered within
  `ΔAC`. Default: none. -/
  isFGAtt : Obj pub.n Role Item Body → Prop := fun _ => False

attribute [instance] Protocol.decRole Protocol.decItem Protocol.decBody Protocol.cntItem
  Protocol.decToken Protocol.infToken

/-- `sel` is an admissible selection of `P`: admissible for every role. -/
def Protocol.SelAdmits {pub : Public} {Out : Type} (P : Protocol pub Out)
    (sel : P.Role → Finset (Fin pub.n)) : Prop :=
  ∀ r, (P.selSpec r).Admits (sel r)

/-- Wire objects of a protocol. -/
abbrev Protocol.Object {pub : Public} {Out : Type} (P : Protocol pub Out) : Type :=
  Obj pub.n P.Role P.Item P.Body

/-- A protocol for every choice of the public parameters, with the outputs of
schema `O`. -/
abbrev ProtocolFamily (O : OutputSchema) := (pub : Public) → Protocol pub O.Id

end Consensus.Model

end
