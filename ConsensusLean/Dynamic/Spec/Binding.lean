module
public import ConsensusLean.Dynamic.Spec.Membership
public import ConsensusLean.Spec.Blocks.Payload

/-! # Authenticated execution binding and validator-set safety budgets -/

@[expose] public section
namespace Consensus.Valset
noncomputable section
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V]
variable {S : WSystem V}

/-- Snapshot identity is the full (index, captureRoot, weights), not vector equality.
The source is authenticated *on the candidate chain*, before the quorum is used.
The instance defines root authentication, capture index and certificate ancestry. -/
structure Source (V : Type) where
  snapshot : Snapshot V
  chain : Ledger
  ledger : Ledger
  log : CommittedLog
  /-- Indexed occurrences of `log` this table applies, read from fork-local engine state. -/
  applied : Finset Nat

/-- Two sources are the same table: identical snapshot, capture ledger, log and applied set.
The chain on which a source was authenticated is not part of the table. -/
def Source.SameTable (a b : Source V) : Prop :=
  a.snapshot = b.snapshot ∧ a.ledger = b.ledger ∧ a.log = b.log ∧ a.applied = b.applied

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
structure Interface (S : WSystem V) where
  governing : S.Run → V → Nat → Set (Source V)
  /-- The tables a chain installs, read from that chain's own replay. Quorum tests use the
  tables of their candidate's parent chain; a reader's governing tables are those of its
  adopted chain. -/
  governingOf : S.Run → Ledger → Set (Source V)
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
  /-- The run's fixed slot-to-person map; pinned to the actual PKI at L1. -/
  runKey : S.Run → Slot V ≃ V

def Interface.restrict (I : Interface S) (R : S.Run → Prop) : Interface (S.restrict R) :=
  ⟨I.governing, I.governingOf, I.tests, I.events, I.adoptedChain, I.authentic, I.genesisRoot,
    I.commitLog, I.finalLog, I.readChain,
    I.transactions, I.entryTime, I.entryFinalizedEpoch, I.entryFinalizedTime,
    I.onReadPath, I.runKey⟩

def Interface.atRun (I : Interface S) (r : S.Run) : Interface (S.atRun r) :=
  ⟨I.governing, I.governingOf, I.tests, I.events, I.adoptedChain, I.authentic, I.genesisRoot,
    I.commitLog, I.finalLog, I.readChain,
    I.transactions, I.entryTime, I.entryFinalizedEpoch, I.entryFinalizedTime,
    I.onReadPath, I.runKey⟩

/-- Committed log extraction is bound to the exact read chain. The concrete
instance must additionally prove commitLog decodes every block's requests and
exactly the actual handoffs, and authentic authenticates its source root/index.
Those operational meanings cannot be proved from opaque L0 observations alone. -/
def ReadBinding (S : WSystem V) (I : Interface S) (r : S.Run) : Prop :=
  ∀ g v i, i ≤ (S.trace r).cuts →
    I.finalLog r g v i = I.commitLog r (I.readChain r g v i) ∧
    (S.trace r).read g v i = (I.transactions r (I.readChain r g v i)).eraseDups

/-- Accountability provenance reuses L0 read histories; governing tables are a
different projection and are deliberately not identified with these archives. -/
def PathBinding (S : WSystem V) (I : Interface S) (r : S.Run) : Prop :=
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
structure ExecutionData (S : WSystem V) where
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
  /-- Owner signature at the same Tx and owner slot. RequestIntegrity says every
  decoded request is signed by its owner. On a ConsentedSubmitted run, a request read
  by an honest node whose mapped owner is independently honest implies
  SubmittedToSome. This is not a cryptographic signer ↔ person iff, nor a proof
  that the owner submitted it: SubmittedToSome names an honest awake recipient.
  Request authentication is not modelled: Tx is opaque, the engine has no
  request verifier, and Pinned does not pin signed. No safety row consumes
  ConsentedSubmitted or assumes request unforgeability. Budgets charge the actual
  sets. Unforgeable covers only delivered Obj signatures. At L0 runKey is unpinned
  like the rest of I; the headline uses the L2 Pinned fidelity pin to the actual run key. -/
  signed : Tx → Option (Slot V) → Prop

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

/-- Explicit environment convention in the opaque-transaction model, consumed
only by the integrity row, not by safety. Request authentication is not modelled. -/
def ConsentedSubmitted (S : WSystem V) (I : Interface S) (r : S.Run) : Prop :=
  ∀ g v i x q, i ≤ (S.trace r).cuts →
    (S.pt r).HonestAt v ((S.trace r).cutTime i) → x ∈ (S.trace r).read g v i →
    Request.decode (Fintype.card V) x = some q →
    (S.pt r).HonestAt (I.runKey r q.owner) ((S.trace r).cutTime i) →
    (S.pt r).SubmittedToSome x ((S.trace r).cutTime i)

/-- Owner submission, the explicit environment assumption that stands in for signature
unforgeability (requests are not authenticated; see `Request.decode`): every request in an
honest reader's finalized log whose owner is honest at that read was submitted by its owner.
It is the converse of `ConsentedSubmitted`. It constrains only the non-vacuity witnesses
(`DepositRealized` and the witness budgets); no correctness row assumes it. -/
def OwnerSubmitted (S : WSystem V) (I : Interface S) (r : S.Run) : Prop :=
  ∀ g u k x t q, k ≤ (S.trace r).cuts → (S.pt r).HonestAt u ((S.trace r).cutTime k) →
    Entry.request x t ∈ I.finalLog r g u k → Request.decode (Fintype.card V) x = some q →
    (S.pt r).HonestAt (I.runKey r q.owner) ((S.trace r).cutTime k) →
    ∃ τ, τ ≤ (S.trace r).cutTime k ∧ x ∈ (S.pt r).submit (I.runKey r q.owner) τ

/-- Every decoded request is signed by its owner, and only owners sign requests. -/
def RequestIntegrity (E : ExecutionData S) : Prop :=
  ∀ x k, E.signed x k ↔ ∃ q, Request.decode (Fintype.card V) x = some q ∧ k = some q.owner

/-- An authenticated table is canonical membership of an applied set of its own log.
Positivity is not part of binding: exits always apply, so a table may be empty. Budgets
(`Below`) and passed quorum tests require positive total weight. -/
def Bound (I : Interface S) (r : S.Run) (s : Source V) : Prop :=
  (I.authentic r s ∧ s.log = I.commitLog r s.ledger ∧
    s.snapshot.captureRoot = s.ledger.getLastD I.genesisRoot) ∧ s.ledger <+: s.chain ∧
    AppliedSet (Fintype.card V) s.log s.applied ∧
    s.snapshot.weights = pull (I.runKey r) (membersOn s.log s.applied)

/-- Predicates in this record are *instance obligations*. Their implementation
is the trusted concrete extraction, not freely chosen L0 observations. Both
failed and successful authenticated quorum tests are included; malformed checks
that fail before authentication are not eligible quorum tests. -/
structure ExecutionBinding (S : WSystem V) (I : Interface S)
    extends ExecutionData S where
  extraction : ∀ r L, I.commitLog r L = L.flatMap (decoder r).entries ∧
    I.transactions r L = L.flatMap (fun root => (decoder r).decode ((decoder r).input root))
  requestProjection : ∀ r L, (I.commitLog r L).filterMap requestTx = I.transactions r L
  readBlocks : ∀ r g v i, S.Valid r ∧ ¬ S.Excuse r → i ≤ (S.trace r).cuts →
    (∀ root ∈ I.readChain r g v i, actualBlock r root) ∧
    (∀ pair ∈ (I.readChain r g v i).zip (I.readChain r g v i).tail,
      (decoder r).parent pair.2 = pair.1)
  parentSlot : ∀ r b, S.Valid r ∧ ¬ S.Excuse r → actualBlock r b →
    (decoder r).slot ((decoder r).parent b) < (decoder r).slot b
  finalizedPrefixExact : ∀ r root candidate, S.Valid r ∧ ¬ S.Excuse r → actualBlock r root →
    candidate.getLast? = some root → (∀ b ∈ candidate, actualBlock r b) →
    (∀ pair ∈ candidate.zip candidate.tail, (decoder r).parent pair.2 = pair.1) →
    (candidate.head?.map (decoder r).parent = some I.genesisRoot) →
    (finalizedPrefix r root <+: candidate) ∧
    finalizedSlot r root =
      (decoder r).slot ((finalizedPrefix r root).getLastD I.genesisRoot)
  stamp : ∀ r root, S.Valid r ∧ ¬ S.Excuse r → actualBlock r root →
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
  epochsMonotone : ∀ r g v i, S.Valid r ∧ ¬ S.Excuse r → i ≤ (S.trace r).cuts →
    (I.finalLog r g v i).Pairwise (fun a b => a.epoch ≤ b.epoch)
  eventsExact : ∀ r v i e, e ∈ I.events r v i ↔ eligibleTest r v i e
  eventWellFormed : ∀ r v i e, S.Valid r ∧ ¬ S.Excuse r → eligibleTest r v i e →
    Bound I r e.previous ∧ Bound I r e.current ∧
    e.previous.chain = e.candidate ∧ e.current.chain = e.candidate ∧
    e.preState = I.commitLog r e.candidate.dropLast ∧
    e.previous.log <+: e.current.log ∧ e.current.log <+: e.preState ∧
    e.previous.applied ⊆ e.current.applied ∧
    (∃ p ∈ I.governingOf r e.candidate.dropLast, p.SameTable e.previous) ∧
    (∃ c ∈ I.governingOf r e.candidate.dropLast, c.SameTable e.current) ∧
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
  readTestCoverage : ∀ r g v i, S.Valid r ∧ ¬ S.Excuse r → i ≤ (S.trace r).cuts →
    (S.pt r).HonestAt v ((S.trace r).cutTime i) →
    S.schema.output .final = some g →
    I.readChain r g v i = [] ∨
    ∃ j e, j ≤ i ∧ e ∈ I.events r v j ∧ e.passed = true ∧
      acceptedCheckpoint r v j e = some (I.readChain r g v i) ∧
      I.readChain r g v i <+: e.candidate
  governingExact : ∀ r v i,
    (S.Valid r ∧ ¬ S.Excuse r →
      I.governing r v i = I.governingOf r (I.adoptedChain r v i) ∧
      ∀ s ∈ I.governing r v i, s.log <+: I.commitLog r (I.adoptedChain r v i)) ∧
    ∀ s ∈ I.governing r v i, s.chain = I.adoptedChain r v i
  /-- Applied sets only grow along ordered captures of one fork: on a chain extension, a
  capture whose ledger is a prefix (and, at the same capture block, whose index is no
  larger) applies no more. -/
  appliedMonotone : ∀ r a b, S.Valid r ∧ ¬ S.Excuse r → I.authentic r a → I.authentic r b →
    a.chain <+: b.chain → a.ledger <+: b.ledger →
    (a.ledger = b.ledger → a.snapshot.index ≤ b.snapshot.index) → a.applied ⊆ b.applied
  rootExact : ∀ r s, I.authentic r s →
    s.ledger <+: s.chain ∧ s.snapshot.captureRoot = s.ledger.getLastD I.genesisRoot
  /-- Every authenticated table is canonical membership of an applied set of its log. -/
  provenance : ∀ r s, I.authentic r s →
    AppliedSet (Fintype.card V) s.log s.applied ∧
      s.snapshot.weights = pull (I.runKey r) (membersOn s.log s.applied)

/-- Canonical stamp faithfulness is asserted, not assumed in Bind. An epoch
stamp's time interval contains the actual block time; finalized epoch never
exceeds current epoch. This is required in Healthy, where deadlines are promised. -/
def FaithfulStamps (S : WSystem V) (I : Interface S) {Idx : Type} (D : Service Idx)
    (r : S.Run) : Prop :=
  ∀ g v i, i ≤ (S.trace r).cuts → (S.pt r).HonestAt v ((S.trace r).cutTime i) →
    ∀ pre e post, I.finalLog r g v i = pre ++ e :: post →
      let epoch := match e with | .request _ t => t | .handoff t _ => t
      let τ := I.entryTime r (I.readChain r g v i) pre.length
      (epoch * D.epochDuration : Nat) * (S.pt r).env.ΔAC ≤ τ ∧
      τ < ((epoch + 1) * D.epochDuration : Nat) * (S.pt r).env.ΔAC ∧
      τ ≤ (S.trace r).cutTime i ∧
      (match e with | .handoff t f => f ≤ t | _ => True) ∧ EpochsThrough pre epoch

/-- Both projections are exact. Completeness must be proved from the actual node
transition, not established by supplying empty tests. No own-read ancestry for tests. -/
def Bind (S : WSystem V) (I : Interface S) (r : S.Run) : Prop :=
  ∀ v i, i ≤ (S.trace r).cuts → (S.pt r).HonestAt v ((S.trace r).cutTime i) →
    (I.governing r v i).Nonempty ∧
    (∀ s ∈ I.governing r v i, Bound I r s ∧
      s.log <+: I.commitLog r (I.adoptedChain r v i) ∧ s.chain = I.adoptedChain r v i) ∧
    (∀ a b, (a, b) ∈ I.tests r v i →
      Bound I r a ∧ Bound I r b ∧ a.chain = b.chain ∧
      a.log <+: b.log ∧ b.log <+: I.commitLog r a.chain.dropLast ∧
      a.applied ⊆ b.applied ∧
      (∃ p ∈ I.governingOf r a.chain.dropLast, p.SameTable a) ∧
      (∃ c ∈ I.governingOf r a.chain.dropLast, c.SameTable b)) ∧
    (S.weights r v i).uses =
      (fun ab => (ab.1.snapshot, ab.2.snapshot)) '' I.tests r v i

def Below (w : Weight V) (faulty : Finset V) (f : ℚ) : Prop :=
  0 < total w ∧ (mass w faulty : ℚ) < f * (total w : ℚ)

/-- Charge all tests, including pre-GST ones, against faults at the horizon.
This is strictly stronger than a pointwise fault premise. Counted AC rows remain. -/
def HorizonBudget (S : WSystem V) (I : Interface S) (r : S.Run) : Prop :=
  ∀ v i, i ≤ (S.trace r).cuts → (S.pt r).HonestAt v ((S.trace r).cutTime i) →
    ∀ a b, (a, b) ∈ I.tests r v i →
      Below a.snapshot.weights ((S.pt r).faultyAt (S.pt r).horizon) (1 / 3) ∧
      Below b.snapshot.weights ((S.pt r).faultyAt (S.pt r).horizon) (1 / 3)

/-- This is specifically the fixed one-third FG threshold, not a generic β
parameter. Cover governing and read-path tables even at cuts with no tests. -/
def FGObservationBudget (S : WSystem V) (I : Interface S) (r : S.Run) : Prop :=
  HorizonBudget S I r ∧
    ∀ v i, i ≤ (S.trace r).cuts → (S.pt r).HonestAt v ((S.trace r).cutTime i) →
      ∀ s, s ∈ I.governing r v i ∨ (∃ g, I.onReadPath r g v i s) →
        Below s.snapshot.weights ((S.pt r).faultyAt (S.pt r).horizon) (1 / 3)

/-- At least one member has an honest signer in any two-thirds quorum.
`ahead` is public proof-required look-ahead; zero charges at consumption. -/
def PairBudget (S : WSystem V) (I : Interface S) (ahead : Time) (r : S.Run) : Prop :=
  ∀ v i, i ≤ (S.trace r).cuts → (S.pt r).HonestAt v ((S.trace r).cutTime i) →
    ∀ a b, (a, b) ∈ I.tests r v i →
      Below a.snapshot.weights
        ((S.pt r).faultyAt ((S.pt r).lookAhead ahead ((S.trace r).cutTime i))) (2 / 3) ∨
      Below b.snapshot.weights
        ((S.pt r).faultyAt ((S.pt r).lookAhead ahead ((S.trace r).cutTime i))) (2 / 3)

/-- One positive authenticated indexed snapshot actually certifies both reads.
Evidence is already in the union of the views at the two read cuts. No regime. -/
def AccountablySafe (S : WSystem V) (I : Interface S)
    (r : S.Run) (α : ℚ) (g : S.schema.Id) : Prop :=
  ∀ u i v j, i ≤ (S.trace r).cuts → j ≤ (S.trace r).cuts →
    (S.pt r).HonestAt u ((S.trace r).cutTime i) →
    (S.pt r).HonestAt v ((S.trace r).cutTime j) →
    Compatible ((S.trace r).read g u i) ((S.trace r).read g v j) ∨
    ∃ a b, Bound I r a ∧ Bound I r b ∧ a.snapshot = b.snapshot ∧
      0 < total a.snapshot.weights ∧
      a.ledger = b.ledger ∧
      a.chain = I.readChain r g u i ∧ b.chain = I.readChain r g v j ∧
      I.onReadPath r g u i a ∧ I.onReadPath r g v j b ∧
      (∃ k, k < (I.readChain r g u i).length ∧
        ¬ (I.readChain r g u i).take (k + 1) <+: I.readChain r g v j ∧
        a.log <+: I.commitLog r ((I.readChain r g u i).take k) ∧
        ∃ c e, c ≤ i ∧ e ∈ I.events r u c ∧ e.passed = true ∧
          e.candidate = (I.readChain r g u i).take (k + 1) ∧
          e.preState = I.commitLog r ((I.readChain r g u i).take k) ∧
          ((e.previous.snapshot = a.snapshot ∧ e.previous.log = a.log ∧
              e.previous.applied = a.applied) ∨
           (e.current.snapshot = a.snapshot ∧ e.current.log = a.log ∧
              e.current.applied = a.applied))) ∧
      (∃ k, k < (I.readChain r g v j).length ∧
        ¬ (I.readChain r g v j).take (k + 1) <+: I.readChain r g u i ∧
        b.log <+: I.commitLog r ((I.readChain r g v j).take k) ∧
        ∃ c e, c ≤ j ∧ e ∈ I.events r v c ∧ e.passed = true ∧
          e.candidate = (I.readChain r g v j).take (k + 1) ∧
          e.preState = I.commitLog r ((I.readChain r g v j).take k) ∧
          ((e.previous.snapshot = b.snapshot ∧ e.previous.log = b.log ∧
              e.previous.applied = b.applied) ∨
           (e.current.snapshot = b.snapshot ∧ e.current.log = b.log ∧
              e.current.applied = b.applied))) ∧
      α * (total a.snapshot.weights : ℚ) ≤
        (mass a.snapshot.weights
          (Finset.univ.filter fun x => S.convicts r (S.view r u i ∪ S.view r v j) x) : ℚ)


end
end Consensus.Valset
end
