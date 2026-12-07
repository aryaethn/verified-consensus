# Optional validator-set correctness contract

The validator-set contract adds optional weighted dynamics without changing
the eight stock Challenge statement types. Its definitions are in
`Dynamic/Spec` and `Dynamic/Statements.lean`.
Concrete dynasty targets are in `Instances/Goldilocks/Dynasty/Statements.lean`.
Dynamic sufficiency and full protocol correctness remain unproved and outside
the stock Challenge/Solution endpoint, consistent with `docs/decisions.md`,
§“Trusted surface and Challenge scope”.

## Capability and policy

`Claim` has only the dynamic constructor: a supported policy class with its
implementation. `CorrectProtocol` uses a problem-owned `CapabilityContract`,
containing the stock contract, public service timing and advertisement.
A dynamic claim checks equality with the advertisement and
quantifies over each policy in that fixed nonempty class. Its authorized-request
nonconstancy witness excludes both an empty authorized alphabet and clock-only
changes; it is log-level, and a same-run change is witnessed by the instance's
realizability statement for a chosen supported policy. The class, shape, progress and service are fixed before correctness
is asserted; the concrete headline also retains stock numerical optimality.

Weights belong to the extension structures `WProtocol`, `WChainShape` and
`WSystem`, not the stock protocol, shape or system and not `Interface`.
`compileW` forwards weighted state observations, and `wsysOf.toSystem` is
definitionally the unchanged `sysOf`. The `DynastyUnit` proofs provide the
unit-weight bridge without a static claim branch or an equivalence headline.

Membership is a problem-fixed replay of committed inputs, not merely a request
ledger. Entries are requests with inclusion epochs and handoffs with current
and finalized epochs. Requests precede their block's handoff. Sibling handoffs
with identical request ledgers can therefore capture different weights.
`FGPolicy.decode : Nat → List Tx` is the decoder interface; its policy-built
registry must refine update/pop/capture/activate to this committed replay.
Additional necessary inputs must be committed entries, not arbitrary callbacks.

`Policy.step` keys replay protection by `(some owner, nonce)` for owned
requests and `(none, transaction)` for ownerless requests. Unauthorized and
replayed requests leave state and replay protection unchanged. The policy
owns debit/deposit/inert classification, consent, backing, domain and conflicts.
`Policy.Integrity`, required by `Advertisement.integrity`, supplies authorization,
classification, unauthorized inertness, request-kind, owned nonce scope and
invalid no-op laws. Debits require consent; deposits require backing or consent.

`RequestIntegrity` relates consent to the implementation's signature reader
over owner/domain under `ConsentedSubmitted`. That run premise uses only honest
trace reads, read-cut time and environment submission, with an owner honest at
the read cut. It applies to authorized owner-consented transactions; backed
third-party deposits without owner consent are not forced. Relays are permitted.
It guards integrity only, never Adoption or Changes. Choosing a signature reader
equal to owner consent satisfies the abstract row, so it is not an independent
cryptographic soundness guarantee. Concrete signature verification needs instance
justification. Ordinary transaction liveness still gives inclusion only.

## Sources, extraction and observations

`Source.chain` is the candidate certified or validated, `ledger` its capture-source
block prefix and `log` the exact committed extraction of that prefix. `Bound`
authenticates source, root, index, weights and positive total; the root is the
capture prefix's last block. `Policy.installed` determines the governing source
logs. `Installed` rejects an old table attached cosmetically to a newer candidate.
`Bind` requires tested sources to be installed for their common candidate, not
ancestors of the node's final read. An old certificate on an incompatible candidate
remains testable.

Governing tables are current installed tables, not staged-next or archived
certificate history. They are nonempty, tied to the adopted tip rather than a
lagging final read, and their log projection equals the policy's installed pair.
Tests use the ordered previous/current roles immediately before the candidate's
last block; a handoff block tests the old pair and exposes the rotated pair in
its post-state. Events retain candidate, pre-state, signers and pass/fail result.
Eligibility and observation are equivalent without filtering malformed roles.
Eligible checks exclude failures before authentication, not failed authenticated
quorums. `uses` is exactly the per-cut snapshot-pair projection; `readSnapshots`
is certificate provenance, not governing tables.

`EngineReadouts.consumed` derives tests at cut i+1 from event i, its participant
and transition pre/post states. Cut zero, missing events and unrelated-node cuts
have no tests. The adopted tip is a state reader. `EngineReadouts.Pinned` fixes
events and accepted finality targets to engine readers in
`DynamicExtractionFaithful`; it is not enough to call arbitrary readers canonical.
Every honest nonempty final read has a no-later passed event whose authenticated
accepted target equals that exact read chain. An extending candidate alone is
insufficient, as is a failed-only test on the exact chain. Execution binding
retains every committed request occurrence; read binding deduplicates only the
returned transactions. Parent slots, epoch monotonicity and `FaithfulStamps` tie
extraction to actual blocks. Finalized time is the actual finalized-prefix last
block time, not the epoch start. Prefix extraction is scoped to retained chains.

## Adoption and service

Adoption is universal and independent of tests. One honest final read containing
a fresh request starts the clock. Every governing source of a ready honest reader
after the deadline must contain the request even if a later request replaces its
effect. Processing and semantic reflection remain distinct obligations.

`Captured` records the first assigned pop after current/finalized gates.
`Processed` branches on problem-fixed departure classification: departures need
capture in the source log; entrants additionally need a strictly later handoff
on governing ancestry installing that exact pop-ending capture. Capture and
governing logs are separate arguments, so an entrant source need not contain its
own installation. Processing requires reflection in later sources after retirement
too; no archived table must change. A replacement-effect exception requires a fresh,
conflicting, same-owner request with a distinct nonce in the actual suffix.
Ownerless requests cannot supply that exception. Supersession persists when its
interval is extended and composes across a split (`superseded_extend`,
`superseded_shift`), so whole-suffix non-supersession in Adoption splits into the
pending and installation intervals the entrant laws use; a cancelling service
without the extension law is a negative control (`ConsensusLeanTest/Valset/Supersession`).

`ServiceBinding` describes next-handoff FIFO service: empty initially,
fresh requests appended, the whole eligible prefix popped at handoff, and the queue
shortened by exactly that prefix, with fresh earlier occurrence provenance.
Assignment means actual pop membership, not reservation at inclusion. Work
conservation applies to the eligible prefix; eligibility is required once the
request gates hold. EIP-style rate limiting is a later, separate policy profile.
Variable-balance churn, rewards, leak, ejections and per-epoch deposit admission
are not implemented. This is a Lite profile, not full EIP economics.

The public deadline is max(inclusion cut, healing cut) +
`d₀ · epochDuration +
3 · handoffInterval idx + epochDuration`, scaled by ΔAC, plus catch-up.
`Service K.Idx` fixes a positive handoff interval at the
same index as healing/progress, with exactly three turnover handoffs. Epoch
duration and d₀ are fixed. The healing maximum deliberately promises no
inclusion-only pre-GST wall-clock deadline; see `docs/decisions.md`, §“Regimes”.

`LogOrdered (pre ++ [.request x t])` is hereditary to earlier request prefixes.
It is the chronology premise of `fair`. No backlog, churn allowance or capacity
term enters the deadline. Every advertised policy has a binding to the contract-owned
service via `CapabilityContract.serviceBinding`; it is not an implicit fairness
assumption. `epoch_clock` proves rounding conversion; the complete queue/turnover
wall-clock adoption theorem remains unproved.

Handoffs execute pop/capture → rotate → activate. The latter microsteps are
unobservable separately and preserve queue and capture. `installationSource`
and `selectedAfterInstall` tie installation to an exact earlier capture and
policy-selected governing logs. `installNext` requires installation at the next
handoff, allowing intervening requests; `retire` excludes the capture after three
later handoffs, and `noGenesisAfterThree` excludes genesis after three markers.
`HandoffLive` supplies actual wall-clock recurrence, not merely epoch progress.

Departures have guarded `popEffect` and nonincreasing owner weight at capture,
excluding a later same-owner conflict in the same popped batch. Entrant effects
are staged until later installation, with explicit due/finalized gates,
first-assignment and replacement-effect conditions. `entrant_effect_persists`
derives capture reflection and persistence under those conditions;
`entrant_not_at_capture` and `entrant_after_install` check the timing boundary.

## Budgets and accountability

Healthy charges < 1/3 faulty weight at the horizon in both members of every
historical honest tested pair, including failed/pre-GST tests.
`FGObservationBudget` also covers governing/read-path snapshots at cuts without
tests. The threshold is FG-specific, not a generic theorem for arbitrary
`K.params.β`. Sleepy/Outage charge < 2/3 in one pair member at consumption with
contract look-ahead. All counted AC rows remain; this is FG-only dynasty scope,
not generic weighted-AC churn. Frozen, undiscounted weights are used, with no
coordinate hull or default churn/decay slack.

Accountability is unconditional on regimes. Conflicting honest reads require
one common positive full authenticated indexed snapshot, the same capture ledger,
provenance on both exact read chains and evidence in both read-cut views. On each
path it must be installed before a counting candidate not shared with the other
read; the pre-state may be shared. The index k satisfies k < path.length and is
tied to a passed event no later than the read: candidate `path.take (k+1)`,
pre-state extraction `path.take k` and a previous/current role counting that
same snapshot and source log. Earlier triggers are permitted. Equal vectors
alone do not suffice. Rotation alone does not establish candidate-level provenance;
it needs a separate accountability proof.

## Correctness, witnesses and controls

Dynamic correctness takes fixed `ExecutionData` and binds those same readers;
On and explicit-excuses forms preserve them. Actual compiled structural validity
and binding failure are used, not freely supplied failure predicates. Laws,
adequacy and clean witnesses remain global even when behaviour is run-restricted.
`DynamicShapeObligations` includes weighted chain claims, fit, tolerance, guard,
extraction fidelity, integrity, budgets, binding, handoff/adoption and activity.
Dynamic sufficiency remains a theorem target, not a proof.

All seven activity/growth rows retain their weighted budgets on the same run.
`Changes` orders before/inclusion/after cuts and requires counterfactual
request-caused weight change when that request is removed from replay. It is
required by the instance's realizability statement, not of every supported policy.
`DynamicActive` adds same-run L2 progress activity and a budget-bearing bad-proposer
witness. `dynamic_regimes_of_obligations` projects required activity; it does not
construct witnesses. Full all-environment dynamic non-vacuity remains unproved.

`FIFO.binding D` constructs the entire service binding for every service.
`two_request_inhabited D` adds distinct fresh authorized requests. General queue
and capture-list inductions cover arbitrary logs, intervening requests, next
installation, retirement, unique fresh occurrence, stamp/gate fidelity,
work conservation and ordered pops. Positivity and `policy.Serves` are inhabited.
The concrete service has epoch duration 2 and interval 3.
FIFO is entrant-only, ownerless and conflict-free; departure obligations
are vacuous. It is not full DynamicCorrect or the wall-clock adoption theorem.

The finite observation control proves exact Bind/read/path and budgets for
nonconstant weights (1,0) → (1,1), capture-side adoption/reflection, incompatible
failed-fork handling, unauthorized/replay inertness, stale-source rejection and
cross-owner/ownerless freshness. Its empty events do not satisfy ExecutionBinding
or full DynamicCorrect. There is no static claim branch or static equivalence
theorem in the dynamic contract; `DynastyUnit` is the proof-level bridge.
`PackagingExperiment` has
separate packaging/projection controls, not L2 sufficiency or stock correctness
proofs; its implementation-owned timing and free failure predicates are not
the capability contract described here.

The stock `ObligationsSufficient`, `ObligationsSufficientOn`, `RegimesRealizable`,
`LogFaithful`, `HeldIffServed` and three Goldilocks endpoint statement types are
unchanged. Separate dynamic targets supplement them without weakening them.
Held/served does not imply authentication or adoption. Full policy-built protocol
correctness, dynamic sufficiency, complete deadline derivation and nonconstant
protocol realizability are not established by the finite controls.
