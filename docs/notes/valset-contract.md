# Optional validator-set capability: C1 review draft

**WIP revision — NOT FOR REVIEW.** The current Lean file is ahead of the read-back
below; the latter still describes the first delivered draft. The review revision
is not complete and must not be frozen. Current additions cover installed-source
Bind, owner-scoped replay, request projection/submission integrity, structural
processing, actual marker timing, three handoffs plus epoch slack, and the
contract-owned Service headline. Genuine weighted L2/fidelity targets,
handoff-assigned FIFO deadlines, timing derivation, and the full per-review map
are still in progress. No trusted/library files are modified.

Status: **proposal, not trusted or certified**. `drafts/ValsetContract.lean`, namespace
`Consensus.Draft.Valset`, is outside all libraries and generated roots. No existing statement,
protocol, snapshot or Challenge target changes. Check it with `python3 drafts/check-valset.py`
after building its imports. There are no axioms or unfinished proof terms in this draft.

## Read-back and definition choices

1. **Advertisement is optional and fixed before execution.** `CorrectProtocol` takes
   `Option (Advertisement V)`. Absence is `UnitWeights S ∧ Consensus.CorrectProtocol S X K`:
   all-one observations and the entire stock contract, not constant nonuniform stake.
   Presence quantifies over every policy in a nonempty supported class. Each policy must
   have a positive-total admissibility proof, finite service, shared-capacity accounting,
   and a request-sensitive nonconstancy witness. The protocol does not choose its policy
   after seeing a run. `Implementation` is an explicit parameter, not a purported node.
2. **Committed logs, not the plain request projection, determine membership.** A log has
   epoch-stamped requests and `handoff(epoch, finalizedEpoch)` entries. Replay folds a
   problem-fixed state machine; the snapshot index is the marker count plus one. Full
   block-root chains are distinct from transaction ledgers, so sibling handoffs cannot
   be identified just because their request projections agree. This is the refinement
   hook: `FGPolicy` supplies policy, block-input decoder and slot-to-epoch map. Before
   integration, prove the concrete registry is exactly this replay, including the popped
   handoff state's relevant inputs. If more inputs are required, add committed entries,
   not an unconstrained full-state callback. Source-finalized-before-installed is a
   separate lemma target, not an extra Bind premise.
3. **Transactions and integrity.** Requests use the existing `Tx = Nat` alphabet. A policy's
   `authorized` means owner-verifiable authorization for exits/debits, and backing or
   authorization for deposits; relays are permitted. Globally scoped nonces encode
   owner/nonce/operation domain. `Policy.step` rejects unauthorized and replayed requests
   before calling the policy; invalid inclusions do not burn a nonce. Authorization
   soundness is an instance obligation, not established by naming this predicate.
   Existing transaction liveness still promises inclusion only, not request validity or
   processing. A dynamic policy has an actual authorized request witness, ruling out an
   empty authorized alphabet and clock-only nonconstancy.
4. **Positive total, not positive weight for every potential validator.** Zero individual
   weights represent nonmembers. Every authenticated observed table has positive total;
   policy admissibility requires this for nonempty populations. The empty type remains
   legal for the static headline; a dynamic advertisement on it cannot satisfy the
   request-sensitive nonconstancy requirement. No no-whale hypothesis is added.
5. **Two observables.** `Interface.governing` means current tables controlling the adopted
   chain, not every archived certificate and not staged-next. `Interface.tests` means
   actual safety-relevant quorum-test pairs at this cut, pass or fail, including old
   certificates re-verified during catch-up. Arbitrary probes are excluded. Bind equates
   this pair projection with S-L0 `uses`; it does not cumulatively charge exited tables
   at subsequent cuts. Nonempty governing observations prevent adoption vacuity when
   testing stops. Concrete transition extraction must establish completeness; an opaque
   L0 field cannot prove that an implementation did not omit a test.
6. **Exact Bind without own-read ancestry.** Every tested source is authenticated, its
   source chain is a prefix of the candidate chain under validation, its committed log
   is exactly that source's extraction, and index/weights equal policy replay. Snapshot
   identity retains the capture root. Authentication must verify that root/index against
   the actual certificate. Failed candidates need not be ancestors of the node's final
   read. There is no coordinate hull or protocol-reported-table escape.
7. **Adoption is universal and independent of tests.** One honest final read containing a
   fresh request starts `Due`; it does not wait for all readers to agree. Under counted
   Healthy, the horizon budget, and named final progress, every current governing source
   of every ready reader must contain and reflect it by the public deadline. The clock
   starts at the maximum of that inclusion cut and healing; readiness accounts for
   catch-up and a further catch-up duration is in the deadline. The delay is
   `(dueEpoch − requestEpoch)·epochDuration + 2·handoffInterval`, in AC delay units,
   plus catch-up. `HandoffLive` and faithful stamps are additional obligations, not
   claimed consequences of transaction inclusion. A finalized-epoch gate must be no
   later than the due epoch. No archived table is asked to change.
8. **Service and supersession.** `Serves.fair` gives finite backlog-indexed service;
   `SharedCapacity` bounds all fresh unit-cost requests assigned an epoch by one shared
   churn allowance. `effect` requires reflection at the first eligible handoff and
   `persists` retains it unless a later conflicting owner request supersedes it.
   Supersession witnesses a fresh authorized occurrence in the suffix after the owed
   request, with the same owner and a different nonce; an earlier request or replay
   cannot excuse adoption. A production policy must establish its actual queue rank,
   ordering and the relation between reflection and requested state changes. The unit
   capacity interface is not yet a variable-balance churn model.
9. **Fault budgets.** Healthy adds `< 1/3` faulty weight, charged using faults at the
   horizon in both members of every honest historical tested pair, including pre-GST.
   This is deliberately stronger than a pointwise-at-test proposal. Sleepy and Outage
   add `< 2/3` in at least one pair member at consumption with `aheadDur` look-ahead.
   Counted AC population/committee predicates, thresholds and progress windows remain.
   The look-ahead is a contract coefficient justified by the consuming proof, not a new
   arbitrary protocol choice; zero gives consumption-cut charging.
10. **Accountability has no regime premise.** For conflicting honest reads, one positive,
    authenticated, indexed snapshot must be tied to certificates on both read paths,
    possibly via an earlier trigger. Equal vectors are insufficient: full snapshots
    agree, including root/index. Evidence is the union of views at the two read cuts.
    `PathBinding` identifies this provenance with S-L0 `readSnapshots`, not governing
    tables. The stock collision exception inside `Holds` remains; there is no Healthy,
    Sleepy or fault-budget escape. Non-framing remains unconditional.
11. **Same-witness realizability.** All seven stock activity clauses are retained in
    `WitnessRows`, adding the relevant weighted budget on that very run. `Changes`
    additionally demands a clean Healthy/final-progress run with an actual finalized
    authorized request and changed governing weights. Policy nonconstancy by itself is
    not enough. Dynamic adequacy preserves all observations, logs, evidence and selection
    on one prefix witness. No synthetic second witness may replace inconvenient data.
12. **No default churn/decay slack.** Reserved extension: a future profile must provide
    balance-cost accounting, conservation/budget, queue order and proved slack for
    decaying safety. Rewards, leak, ejections and exact per-epoch deposit admission are
    not represented by this handoff-only policy interface. A credit-model policy with
    handoff-time deposits is a possible instance, not a claim about the full economics.

## S-L0 reuse and changes

Unchanged: `Weight`, `mass`, `total`, `Snapshot`, reindexing, `Observations`, `StateWeights`,
`System.weights`, `UnitWeights`, counted regimes, and the stock static correctness/bridges.
`uses` continues to mean exact per-cut pairs. `readSnapshots` continues to mean certificate
provenance and may include earlier triggers; **it is not renamed to governing tables**.
The new interface supplies a separate governing projection and authenticated committed-log
sources for both observables. The stock default has a shared unit seed; no corresponding
arbitrary seed is introduced for dynamic accountability. Pending-decision comments in the
S-L0 source are superseded by this proposal's explicit scopes, but are not edited here.

## Headline forms

`DynamicBehaviour` contains read/path binding, stamp faithfulness, Bind, the complete row
table, handoff recurrence and adoption. `DynamicCorrect` adds adequacy, the seven weighted
witness rows and changing adoption. `CorrectProtocol` dispatches on the optional capability.
`CorrectProtocolOn` restricts only behaviour to the chosen environment class; clean adequacy
and witnesses remain global. `CorrectProtocolWithExcuses` asks for the entire dynamic
behaviour on a structural run or a named binding failure, keeping clean global witnesses.
These are typechecked definitions. `Family.correct_of_obligations` proves component-level
sufficiency by packaging the supplied rows and witnesses; it is **not** the stock L2→L0
derivation from chain claims. The typed Goldilocks frontend is an implementation parameter,
not an actual instantiated family or proved endpoint.

## Exact old → new Challenge inventory

All eight certified declarations are covered below. This is a migration specification,
not an edit of `Challenge.lean`. Keep all old setup, timing, profile, finite-type and
optimality quantifiers unless the replacement explicitly adds one. Let `A` be a
problem-fixed optional advertisement at each validator type, and `F` its implementation.
`CP`, `CPOn`, `CPExc` below mean the three C1 definitions, including their static branch.

| Challenge statement | Old → proposed new |
|---|---|
| `Review.obligationsSufficient` | `ShapeObligations family K → ∀ V, Consensus.CorrectProtocol S X K` → draft `ObligationsSufficient`: `∀ F K, F.Obligations K → F.correct K`. The draft explicitly supplies L0 components; the genuine L2 replacement must retain progress fit/tolerance, output validity and guard-idle and derive those components from concrete chain claims/extraction. |
| `Review.regimesRealizable` | Stock admissibility + progress fit + tolerance imply `RealizableActive` → draft `RegimesRealizable`: `∀ F K, F.Obligations K → F.Witnesses K`. This only projects supplied witnesses. The future L2 theorem must also retain same-witness progress activity/bad-proposer clauses. No generic weighted witness construction from fit/tolerance alone is claimed. |
| `Review.logFaithful` | **Identical statement**, binder for binder. Observation extensions do not change sent/received/inbox or environment tagging. New policy-log fidelity is an additional obligation, not a weakening of communication fidelity. |
| `Review.heldIffServed` | **Identical statement**, binder for binder. Honest deadline, horizon and execution-validity hypotheses remain. Neither adoption nor authorization is inferred from this theorem. |
| `Review.obligationsSufficientOn` | `ShapeObligationsOn family K R → ∀ V, Consensus.CorrectProtocolOn S X K (R V)` → draft `ObligationsSufficientOn`: `∀ F K R, F.ObligationsOn K R → F.correctOn K R`. Restrict dynamic behaviour only; keep adequacy and all clean witnesses unrestricted. Component-level packaging, not an L2 derivation. |
| `Goldilocks.meetsObligations` | `∀ setup assumptions, ShapeObligationsAs .ebbAndFlow (goldilocks setup) K` → draft `MeetsObligations I`: `∀ setup assumptions, (I.family setup).Obligations K`. `I : GoldilocksImplementation` must ultimately identify the actual policy-built FG/AC family, stock at absence. This component frontend does not yet assert the exact .ebbAndFlow profile or L2 validity/fit/tolerance/guard obligations: those remain required before certification. |
| `Goldilocks.goldilocksCorrect` | `∀ setup assumptions V, Consensus.CorrectProtocol S X K ∧ K.params.OptimalFaultTolerance` → draft `GoldilocksCorrect I`: `∀ setup assumptions, (I.family setup).correct K ∧ K.params.OptimalFaultTolerance`. Fractions and timing assumptions are unchanged; the family fixes advertisement/implementation before runs. Replace C0's arbitrary positive/WitnessNoop registry quantifier with problem-fixed policies. |
| `Goldilocks.goldilocksCorrectWithExcuses` | Stock `CorrectProtocolWithExcuses S X K StructuralValid BindingFailure` → draft `GoldilocksCorrectWithExcuses I`: `∀ setup assumptions V, CPExc ((I.family setup).system V) ((I.family setup).progress V) K ((I.family setup).advertisement V) ((I.family setup).implementation V) (I.structural setup V) (I.failure setup V) (I.policyStructural setup V) (I.policyFailure setup V)`. Concrete instantiation must use the actual engine predicates. Retain the single-run disjunction, global monotone laws, and clean global witnesses. |

All eight draft statement forms are typechecked (the two unchanged communication forms
are aliases). `obligationsSufficient`, `obligationsSufficientOn` and `regimesRealizable`
prove only the stated component packaging/projection. **The L2 adapter is still missing:**
replacing a genuine chain-shape sufficiency theorem by packaging L0 components loses a
substantial result. These are reviewable headline shapes, not certification-ready
replacements. The implementation record also needs concrete identification with the
policy-built Goldilocks node and exact profile before promotion.

## Proofs and controls

- `static_iff`, `static_on_iff`, `static_excuses_iff`: under `UnitWeights`, the absent
  capability reduces exactly to the corresponding stock definition for **any** system.
  `goldilocks_unitWeights`, `epbs_unitWeights` instantiate the actual compiled/default
  observations; `goldilocks_static`, `epbs_static` prove concrete stock correctness
  reductions. Neither asserts a proof of the underlying stock correctness proposition.
- `unauthorized_inert`, `replay_inert`, `unit_snapshot`: generic replay checks.
- `Control.admissible`, `serves`, `capacity`, `advertised`: a genuine nonconstant policy
  belongs to a nonempty advertised class. Only backed transaction 7 activates key 1;
  malformed 8 is inert. Weights change from `(1,0)` to `(1,1)` at a handoff.
- `Control.bind`, `reads`, `paths`, `horizon_budget`, `pair_budget`: exact-source binding
  and budgets hold in the finite control. `governing_adoption` proves all observations
  after cut 1 contain and reflect the request, independent of any testing antecedent.
- `Control.rejected_fork`: a safety-relevant test of incompatible chain `[8]` fails its
  empty-signer quorum, while Bind and both budgets hold. Requiring own-final-read
  ancestry would wrongly reject this control. `changing_adoption` also checks invalid
  inclusions and replay do not change the result.

The finite control is **not** an inhabitant of `DynamicCorrect`: it does not cover every
environment/delay, all seven clean witness families, or prove the full universal adoption
and handoff rows. It is not a correct dynamic protocol implementation. That larger
non-vacuity theorem remains open; there is no proof stub disguised as a theorem.

## Review blockers before promotion

1. Define and prove concrete extraction/authentication, including failed/catch-up tests,
   source-root identity, committed handoff fidelity and stamp monotonicity. L0 cannot
   establish these operational meanings for arbitrary opaque observations.
2. Review policy service strength: `persists` assumes no unrelated administrative change
   erases a reflected request. It suits the simple credit policy, not arbitrary future
   balance drift. Shared capacity currently counts unit requests, not weighted amounts.
3. Prove HandoffLive and adoption for the actual FG/AC composition; the stated deadline
   is a required bound, **not yet derived** from the policy service fields and recurrence.
   In particular finalized-epoch progress must pay the gate and handoff wait.
4. Supply L2 obligations and actual dynamic family identification. Keep the L2
   bad-proposer activity requirement, not just the seven L0 witness rows.
5. Construct a full dynamic non-vacuity family, including unbounded delays and growth
   witnesses, before treating the optional capability as ready for a trusted statement.

## Validation

The draft is checked separately with warnings treated as errors by
`python3 drafts/check-valset.py`. Its imports were built through memory-limited heavy
jobs. `python3 -I scripts/check-boundaries.py` passes. The repository changed-mode gate
against `d90944272c` passes; it deliberately skips the library build, declaration audit
and trusted snapshots because only isolated drafts/notes changed. Consequently that
gate does **not** substitute for the direct draft typecheck. Full certification and
comparator replay are not run or claimed for this proposal.
