# Dynasty contract

The dynasty extension is additive: the stock Goldilocks obligations and
Challenge/Solution endpoint remain unchanged. The registry-indexed implementation
is in `Instances/Goldilocks/Dynasty/AsChainShape.lean`; its dynamic statements are
in `Instances/Goldilocks/Dynasty/Statements.lean`. These statements are unproved
and are not part of the stock endpoint. The trusted-surface distinction follows
`docs/decisions.md`, §“Trusted surface and Challenge scope”.

## Registry and transition

`Registry` supplies its application type, seed, full-block-plus-post-FG update,
pop, capture and activation with installed weights. Replay is deterministic,
not an adversarial strategy callback. Registry inputs are committed in blocks;
honest block construction uses the registry's input rule. The dynasty's one
registry is `canonicalRegistry`: a block appends its decoded requests to the
committed log, a handoff appends its marker and captures canonical membership of
the whole log so far (all at once), and activation installs that frozen vector
without changing state. Equal request ledgers alone need not produce equal
captures when their committed handoffs differ.

The dynasty table's weights are frozen and undiscounted. Inactivity scores are
frozen at capture; current slashable principal and live discounts are not
substituted. `Cfg` carries previous, current and next indexed snapshots, whose
identities include both index and capture-block root. Equal vectors do not
authenticate a handoff.

The transition performs core finalization and pruning, then at most one
rotation per block in the order update → pop → capture → activate. The trigger
is height advance, positive finalized height, and start slot no later than the
finalized block's slot. It reads a slot, not a height. Capture is fork-local to
the popped handoff state. The handoff block tests the pre-transition installed
pair; its post-state exposes the rotated pair.

The AC last-cycle/rollover readiness gate is omitted by design: the dynasty
rotates when the finalized height advances, without EIP-8453's extra wait
before rollover. Safety is unaffected, but the timing bounds do not carry over
to EIP-8453 as is. Rate-limited and EIP-style mechanisms, including this gate,
would be separate mechanisms with their own advertised change latency. This is
a modelling choice rather than literal equivalence to the Goldilocks reference
in `specs/goldilocks/tex/`. The general model choices are described in
`docs/decisions.md`, §“Goldilocks model choices”.

`dualQuorum` requires both previous and current weighted quorums. Finality,
justification and timeout use the pre-step configuration. `Counted` and
`heightEvents` share the finalized counting state and the justification guard:
`dualQuorum c t.target ∧ (¬ t.previousHeightJustified ∨ t.hF = t.hj)`.
Progress is classified only when that entire guard fails and the progress
quorum and delay hold. No pending-finality filter is added. Window 1 and this
stock justification guard are part of the concrete transition contract.

The dynasty FG module restates four quorum-sensitive stock helpers
(`bestFinal`, `finalizedCountingState`, `JustificationGuard`, `heightEvents`).
The dynasty transition, replay and certificates are separate dynasty semantics
carried from the candidate, not restatements of those four stock helpers.

## Store, caches and observations

Each accepted store block has its replayed configuration. A cache target is
certified by `CountedOnStoreChain`: a successfully replayed parent-linked chain
of held outer blocks, the exact replayed pre-configuration and a counted
certificate naming that target. The selected finality pair or a successful
justification supplies the target; timeout alone does not. A reachable-cache
invariant must also produce its signers and their held target attestations,
not merely an arbitrary configuration with a quorum.

The actual node and shape are registry-indexed. The concrete observation
reader computes final reads and their snapshot histories from the same state.
A read history consists of the authentic seed and the Uses-snapshots of the
Counted certificates on the chain certifying the final read. It is not the
set of governing tables. Per-cut uses contain the pairs actually consumed at
that cut, including validated caches and failed authenticated honest quorum
tests. Repeated, no-op, unrelated-node and restart cuts must retain their
actual consumption semantics; past uses are not charged again unless reused.

`WSystem`, `WProtocol` and `WChainShape` extend the unchanged stock structures
with weight readers; `WProtocol.weights` and `WChainShape.weights` default to unit
observations. The state reader takes a cut and consecutive states; compilation
reindexes validator identities through the run key's inverse. No arbitrary
observation-binding fields or observation-monotonicity laws are added to the
base system laws. Binding is a concrete extraction obligation.

## Weighted regimes and accountability

Counted AC population/committee participation and `HealthyOn` remain. Weighted
FG budgets are additional, not replacements for counted AC rows. Healthy
charges both members of every historical honest-use pair at the horizon,
including pre-GST and failed tests, and every governing or read-path table at
an honest cut, even without a test. Sleepy and Outage charge at consumption
with the contract look-ahead and the minimal honest-row condition on at least
one pair member. Snapshot scope and charge times are a modelling choice: the
implemented contract uses these rules.

Weighted accountability (`AccountablySafe`) requires, for two honest reads,
that their outputs are compatible or that sources on both read paths have one
common positive authenticated indexed snapshot and the same capture ledger. On each side, by
its read cut, a passed test in that reader's events used that snapshot and its
log as the previous or current table installed in the pre-state of a candidate
that is a prefix of that read chain but not of the other read chain. The union
of the two read-cut views convicts at least α of the snapshot's weight. The
table itself may have been installed in shared history, including the seed.
There is no live discount of earlier evidence.

`ChainAccountability` requires successful replay, `OuterAuthenticated` and
`Conflict`, and returns `E ⊆ qa ∩ qb`, `EvidenceAt` for every member, and the
integer mass bound on E itself. `OuterAuthenticated` binds full parent-linked
outer blocks, including registry input and AC payload, with within-chain and
cross-chain root injectivity and no non-genesis block using the genesis root.
`Captured`
reconstructs seed or handoff capture from replay. Snapshot agreement means
full equality, including root and index. `captured_snapshot` reads every
capture back as the chain's snapshot at its index, so two captures on one
chain with the same index are equal (`captured_index_unique`).
When two chains reach one entry state, its current and next snapshots are
captures of both (`shared_snapshots`); this does not prove that such a shared
entry exists. Under
`canonicalRegistry`, `transition_capture` identifies a handoff's capture as
canonical membership of the whole post-handoff log.

The genesis-prepending adapter relates lists omitting genesis to explicit
genesis chains. Certificate indices and history positions are related by
that adapter, not an assumed off-by-one identification. Coverage requires
seed/handoff induction, authenticated prefixes, first divergent handoffs and
late cache adoption. For a use pair it requires a common witness among the
relevant pair members or current read observations, or earlier evidence;
an unrelated installed seed cannot discharge the pair clause.

The generic accountability contract further ties the common source to
each exact read chain: it is installed before a counting candidate not shared
with the other read. The counting pre-state may be shared. This candidate-level
provenance is an additional proof obligation, not a consequence of rotation
alone. See `valset-contract.md`, §“Budgets and accountability”.

## Correctness and witnesses

Weighted behaviour retains the original table's quantifiers, progress windows,
output scopes and collision exception. Adequacy preserves reads, views, log,
progress, selection, excuse and weights on one and the same prefix witness.
All seven realizability clauses retain the weighted regime and optional
activity on that same run, including the weighted bad-proposer witness.
Run-restricted correctness restricts behaviour only; laws, adequacy and clean
witnesses remain global. The stock timing and regime rationale is in
`docs/decisions.md`, §“Contract numbers” and §“Regimes”.

Membership is canonical and its genesis is all-one, so no registry class or
zero-input admissibility condition is quantified. A captured table may be empty,
since exits always apply; positivity enters only through the budgets, which
require positive total weight. Empty populations remain quantified. No NoWhale
premise is added to behaviour, adequacy or the headline.

The concrete optional headline fixes the dynasty shape, progress, public
service and canonical membership before asserting correctness, and includes the
dynasty's previous/current pair schedule (`PairSchedule`). The base numerical
Goldilocks contract is fixed definitionally. `DynamicPremises` requires the
handoff interval to cover `handoffBound`, the epoch conversion, the advertised
change latency to equal `dynastyLatency` (one epoch for the stamp, then three
handoff intervals for capture, installation and retirement) and request
integrity. `handoffBound` is four final-latency intervals including their
reserves; its sufficiency remains unproved. `HandoffLive`, marker recurrence
within the interval, is a dynasty mechanism lemma, not part of the generic
claim. Universal statements quantify over all implementations satisfying the
explicit premises, not an existentially chosen implementation.
`DynamicPremisesRealizable` separately requires the premises to be satisfiable
at the useful handoff bound for every nonempty population; non-vacuity of
change itself is the `nonVacuous` clause of correctness (`DepositRealized`).
The instance supplies concrete inhabitants; declaring the propositions does not
construct them.

## Unit specialization and ePBS

For every positive population the unit dual quorum equals the stock q-test.
Rotation preserves unit vectors although snapshot metadata may change. The
projected unit core transition agrees with the stock transition. The unit
quorum and transition bridges are proved in
`Instances/Goldilocks/Lemmas/FGChain/DynastyUnit.lean`.

`UnitWeights` requires all observed vectors to be all-one and one authentic
all-one seed in every read history without identifying the roots and indices
of all snapshots. Weighted accountable safety and Healthy reduce to their
stock forms under the corresponding unit bridges. The sufficient stock
SafeWeights bridge explicitly requires θ ≥ 1/2; generic admissibility remains
0 ≤ θ < 1. No bridge is asserted below its required threshold.

Full unit-family transport concerns valid runs, excuses, points/cuts/times,
reads, views, convictions, log including FG tags and inbox, external data,
progress, selection and observation-preserving prefix closure. Core transition
equality alone is not that transport. Endpoint assembly from component
bridges does not construct the missing component proofs or assert equivalence
for all registries. ePBS remains on the unchanged stock node, without weighted
observations, rather than sharing the extended dynasty state.
