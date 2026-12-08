# Optional validator-set correctness contract

The validator-set contract adds optional weighted dynamics without changing
the eight stock Challenge statement types. Its definitions are in
`Dynamic/Spec` and `Dynamic/Statements.lean`.
Concrete dynasty targets are in `Instances/Goldilocks/Dynasty/Statements.lean`.
Dynamic sufficiency and full protocol correctness remain unproved and outside
the stock Challenge/Solution endpoint, consistent with `docs/decisions.md`,
§“Trusted surface and Challenge scope”.

## Capability and canonical membership

The problem fixes one membership outcome; protocols differ only in the mechanism
that applies it. `Claim` has only the dynamic constructor: an implementation with
its system, progress reader, interface and execution data. `CorrectProtocol` uses a
problem-owned `CapabilityContract`, containing the stock contract and the public
`Service`: a positive epoch duration and the advertised change latency per contract
index. There is no policy class, advertisement or service binding. A static protocol
claims the stock contract instead, with no change-liveness clause.

Weights belong to the extension structures `WProtocol`, `WChainShape` and
`WSystem`, not the stock protocol, shape or system and not `Interface`.
`compileW` forwards weighted state observations, and `wsysOf.toSystem` is
definitionally the unchanged `sysOf`. The `DynastyUnit` proofs provide the
unit-weight bridge without a static claim branch or an equivalence headline.

Committed logs (`CommittedLog`) hold requests with their inclusion epochs and the
mechanism's handoff markers with current and finalized epochs. `members` reads only
the requests, in log order, from the all-one `genesis` vector. `Request.decode` fixes
the transaction format: ownerless and malformed transactions are not requests; a
request names an owner slot, a kind and a nonce. A deposit adds its amount to its
owner, an exit sets its owner to zero and always applies, and a replayed
`(owner, nonce)` is ignored. A deposit followed by an exit of the same owner leaves
weight zero because that is what the fold computes; there is no separate conflict or
supersession rule. Positivity is not part of membership: a run that empties the set
falls outside the budget premises, since `Below` requires positive total weight.

`membersOn L A` is canonical membership of the occurrences of `L` indexed by `A`.
`AppliedSet` requires `A` to lie within the log and to be downward closed per owner,
so each owner's requests apply in log order; it need not be a global prefix, which
leaves room for separate deposit and exit queues. Scope: membership changes only
through these requests. Stake changes that come from no request (rewards, inactivity
leak, ejection, slashing) are outside the dynamic claim.

Requests are not authenticated: `Tx` is opaque and the engine has no request
verifier. `RequestIntegrity` says the execution data's `signed` reader marks exactly
the decoded requests with their owner slot. `ConsentedSubmitted` is an environment
convention under which a request read by an honest node, whose mapped owner is
honest, was submitted to some honest awake recipient. Only the integrity row consumes
it; no safety row assumes request unforgeability, and budgets charge the actual sets.

## Sources, extraction and observations

`Source.chain` is the candidate certified or validated, `ledger` its capture-source
block prefix, `log` the exact committed extraction of that prefix and `applied` the
indexed occurrences of `log` the table applies, read from fork-local engine state.
`Bound` authenticates the source and its root, and requires the weights to be
`membersOn log applied` through the run key, for an applied set of that log. The root
is the capture prefix's last block. `SameTable` compares snapshot, ledger, log and
applied set, not the chain on which a source was authenticated.

`Bind` requires nonempty governing tables, bound and tied to the adopted tip, and
tests whose two roles are bound on their common candidate, ordered by log prefix and
applied-set inclusion, and installed as governing tables of the candidate's parent.
`ExecutionBinding.appliedMonotone` makes applied sets grow along ordered captures of
one fork. Which tables a mechanism installs is mechanism data: the dynasty's
previous/current pair schedule is `PairSchedule` in the dynasty statements, not part
of the generic binding.

Governing tables are current installed tables, not staged-next or archived
certificate history. Events retain candidate, pre-state, both role sources, signers
and pass/fail result. Eligible checks exclude failures before authentication, not
failed authenticated quorums. `uses` is exactly the per-cut snapshot-pair projection;
`readSnapshots` is certificate provenance, not governing tables.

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

## Change liveness and service

`ChangeLiveness` is universal and independent of tests. In healthy, FG-budgeted runs
with final progress, take the request at index `j` of an honest reader's finalized log
at cut `k`. From `max(cutTime k, heal)` plus the advertised change latency (in ΔAC
units) plus catch-up on, every governing table of every ready reader extends that log
prefix and has `j` in its applied set. Index `j` names the same occurrence on every
reader, since finalized logs extend each other. Applied, not reflected in some weight,
is the obligation: a request whose effect a later request replaces still has to be
applied.

The latency is a public number per mechanism and contract index, like the stock
latencies, and the problem places no bound on it. A gradual mechanism would advertise
a latency that grows with queue position as a public function of the committed log;
none is built. The healing maximum deliberately promises no inclusion-only pre-GST
wall-clock deadline; see `docs/decisions.md`, §“Regimes”.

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
same snapshot, source log and applied set. Earlier triggers are permitted. Equal
vectors alone do not suffice. Rotation alone does not establish candidate-level
provenance; it needs a separate accountability proof.

## Correctness, witnesses and controls

Dynamic correctness takes fixed `ExecutionData` and binds those same readers;
On and explicit-excuses forms preserve them. Actual compiled structural validity
and binding failure are used, not freely supplied failure predicates. Laws,
adequacy and clean witnesses remain global even when behaviour is run-restricted.
`DynamicShapeObligations` includes weighted chain claims, fit, tolerance, guard,
extraction fidelity, integrity, budgets, stamps, binding, change liveness, activity
and non-vacuity. Dynamic sufficiency remains a theorem target, not a proof.

All seven activity/growth rows retain their weighted budgets on the same run.
`DynamicActive` adds same-run L2 progress activity and a budget-bearing bad-proposer
witness. `dynamic_regimes_of_obligations` projects required activity; it does not
construct witnesses. Non-vacuity of change is `DepositRealized`: one clean healthy,
budgeted, progressing run on which a fresh positive deposit is finalized and applied
by a ready reader's governing table after its deadline.

Finite controls of the binding rows live in `ConsensusLeanTest/Valset`; they check
single rows on small observations and are not full `DynamicCorrect`. There is no
static claim branch or static equivalence theorem in the dynamic contract;
`DynastyUnit` is the proof-level bridge.

The stock `ObligationsSufficient`, `ObligationsSufficientOn`, `RegimesRealizable`,
`LogFaithful`, `HeldIffServed` and three Goldilocks endpoint statement types are
unchanged. Separate dynamic targets supplement them without weakening them.
Held/served does not imply authentication or application. Full protocol
correctness, dynamic sufficiency and a complete deadline derivation are not
established by the finite controls.
