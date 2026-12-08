# Layout

How the code is organised: the libraries, the layers and their import rules, what `scripts/` holds, where the
proofs are, and the tests. `scripts/boundaries.toml` is the authoritative configuration; this file explains it.

## Libraries and layers

Lean module names are global. The main library is `ConsensusLean`; its layers are module
prefixes under `ConsensusLean/`. Namespaces and declarations stay unchanged.
The only default target is `ConsensusLean` (`defaultTargets = ["ConsensusLean"]`).
`ConsensusLeanTest` is the test library, selected by the lakefile's `testDriver` and built by
`lake test`; it is not a default target.
`Solution` and `Challenge` are single-module libraries for the comparator.
`ConsensusLeanWitness` holds witness runs too large for the default memory tier; only `scripts/check-witness.sh`
builds it ([`docs/checks.md`](checks.md#witness-library)).
Reference snapshots that no target builds or checks (an earlier Goldilocks Lean model and spec, a Baseline properties sheet and the regime rows R.3–R.6) are outside the tree, at [`archive/` of `79cdddc8`](https://github.com/ethlabs-org/verified-consensus/tree/79cdddc8e8e4c981211076da0ab1e7ee0bac1a25/archive), each with its `ARCHIVE.md`.
`specs/goldilocks/tex/` is the live LaTeX spec of Goldilocks, edited here; it is outside every Lake target and check and not trusted surface: fidelity is carried by the Lean statements and `docs/goldilocks-mapping.md` ([`README.md`](../specs/goldilocks/tex/README.md)).

| Layer under `ConsensusLean/` | Contents |
|---|---|
| `Init.lean` | Curated public imports: `Mathlib.Init` and `Mathlib.Tactic.Common`. |
| `Core/`, `ToMathlib/` | Trusted support; both empty for now. |
| `Spec/{Problem,Model,Blocks,Shape}/` | Trusted definitions. |
| `Statements/Review.lean` | The five review statements. |
| `Lemmas/{Problem,Model,Blocks,Shape}/` | Derived definitions, lemmas, canonical runs and witnesses. |
| `Proofs/<M>/Main.lean` | Milestones: `Behaviour`, `RegimesRealizable`, `Faithful`. |
| `Main.lean` | `ShapeObligations.correct` and `ShapeObligations.activeService`. |
| `ProtocolBlocks/` | Shared FG-chain, FG-store (including growing faults), frame and Compose/AnyAC lemmas, milestone statements and proofs. These use the Goldilocks protocol-component vocabulary, not its particular AC implementation. |
| `Instances/<P>/{Spec,Statements}/` | Goldilocks (`Spec/`: what the endpoint statement reaches; `Statements/Obligations`: the endpoint) and EpbsGoldilocks (`Spec/`: the ePBS available chain on the reused Goldilocks node; `Statements/`: G4 and G5). |
| `Instances/<P>/Milestones/` | Goldilocks milestone vocabulary and statements, not on the trusted surface. |
| `Instances/<P>/Lemmas/{X,Growing/X}/` | `Lemmas/X`: a fixed honest set `H : Set`, or the engine level; `Lemmas/Growing/X`: a time-indexed honest set `H : Time → Set`, lifted from the fixed-set lemmas by `upTo`/`retain`. `Lemmas/Growing/Continuation` (the side property `GoldilocksContinues`) is a layer of its own that only the continuation milestone and the tests import. |
| `Examples/Shape/` | Shape examples, not on the trusted surface: Bft, Streamlet, Tendermint as contract values. |

`Init.lean` is imported last by `Spec/Problem/Basic.lean` and `Spec/Model/Objects.lean`,
so every module reaches it. It is part of the trusted surface.
`scripts/boundaries.toml` is the one configuration of the import rules, checked
at source level by `scripts/check-boundaries.py` (module headers parsed by `lean --deps-json`; no build,
so no stale build output hides a violation). Every module is in exactly one `[[layer]]` (prefixes never
overlap); `allow` lists the layers it may import, written out in full:

| Layer | May also import |
|---|---|
| `Init`, `ToMathlib` (trusted) | Mathlib only |
| `Core` (trusted) | Init, ToMathlib |
| `Spec` (trusted) | the above, Core |
| `Statements` (trusted) | the above, Spec |
| `Lemmas` | the above, Statements |
| `Proofs.<M>` (one layer per milestone directory) | the above, Lemmas |
| `Main` | the above, every `Proofs.<M>` |
| `Examples` (Shape examples, untrusted) | Init, ToMathlib, Core, Spec |
| `Instances.Goldilocks.*` (one layer per component and level: `Spec.{Common,FG,Frame,Trace,FGStore,AC,GoldilocksAC,Node,Run}`; `Spec.AC` (the generic AC interface) and `Spec.GoldilocksAC` (the Goldilocks AC) are separate layers that share the directory `Spec/AC`, with explicit module prefixes, `AsChainShape`, `Statements.*`, `Lemmas.*`, `Proofs.<M>`, `Main`) | its row in `scripts/boundaries.toml`: no FG layer imports an AC layer and no AC layer an FG layer; `Statements.FG` reaches only the chain-level FG |
| `Instances.Goldilocks.Lemmas.{Simulation,Obligations}` | its row above, including `Lemmas.Healing` for finite regime consumers and healing/final adapters; Healing cannot import either, and Simulation cannot import Obligations |
| `ProtocolBlocks.*` | component-specific rows in `scripts/boundaries.toml`; build on generic and Goldilocks component vocabulary, not instance lemmas or proofs |
| `Instances.EpbsGoldilocks.*` (`Spec`, `Statements` (both protected), `Milestones.Statements`, `Lemmas`, `Proofs.<M>`) | its row in `scripts/boundaries.toml`: each the one below plus the Goldilocks `Spec.{Common,FG,Frame,FGStore,AC,GoldilocksAC,Node}` layers; proof-side reuse goes through `ProtocolBlocks`, not Goldilocks Lemmas, Proofs, Milestones, `Spec.Run` or `AsChainShape`; protected rows cannot import `ProtocolBlocks` and no Goldilocks layer imports an EpbsGoldilocks one |
| `Solution` | every generic layer and the closure of its finished instance milestones: the Goldilocks obligations and their supporting shared and instance-specific proofs |
| `Test` (`ConsensusLeanTest`) | everything above; library roots, import-only aggregates, `import all` |
| `Witness` (`ConsensusLeanWitness`, a separate library: built only by `scripts/check-witness.sh`) | everything above, `Test` included; no other library imports it |

The checker fails on: a missing, unparsable or mistyped config (missing or unknown keys included); a
module in no layer; a `Proofs/<M>/` directory without its own layer, or a milestone imported other than
through `Proofs.<M>.Main` (exception or not); an import outside `allow`, directly or through another
module's exception (printed with its path); allow lists that are cyclic, not downward-closed, or let a
trusted layer import an untrusted one; `import Mathlib`; an import of a library root or an import-only
aggregate, or `import all`, outside the tests; a module that does not reach `ConsensusLean.Init` through
public imports (except `ToMathlib` and the meta tool `ReviewGuard`); a fixture module or an unknown
top-level name; the attribute `expose` (a whole-file `@[expose]` section, on a declaration, or `attribute
[expose]`; comments and strings ignored) in a layer without `expose = true`, which only Core, Spec, Statements,
the instance Spec, Statements and `AsChainShape` layers, the Examples layer, the solution and the tests have (Lemmas, Proofs, Main and ToMathlib export no
bodies; the solution and the tests are leaves, so their exposure costs no rebuild), or `expose = true` on a
Lemmas, Proofs, ToMathlib or Main layer. Lean also exports the bodies of `abbrev`s and of instances of non-`Prop`
classes without the attribute; the checker does not flag those (today `Trace.Agree` and `kv`). Its self-test (`scripts/fixtures/boundaries/cases.toml`, one case per
failure kind) runs in check.sh step 2. Today's deviations from the matrix are reviewed
`[[exception]]` entries, each with its reason. An exception lets the modules under its `from` depend on the modules
under its `to` (and so on what those reach), never the importers of the `from` modules; none starts in a
trusted layer, and every `from` and `to` entry, and every (`from`, `to`) pair of an entry, must be used.

The trusted layers' closure holds only trusted modules and the pinned base set: it cannot reach proofs,
instances, the solution, tests or fixtures (`CheckFixtures`, `CheckDeclsTest`, `Challenge`).
Every file of `ConsensusLean` and `ConsensusLeanTest` is imported by its library root. The generated
roots `ConsensusLean.lean` and `ConsensusLeanTest.lean` import every module of their library;
`check-boundaries.py` fails on an unlisted file. Regenerate them with
`scripts/mk-roots.sh`, which disables the file-length linter only in these import-only roots.
The generated roots and other modules with descendants own no constants.
The external base set is `Init`, `Std`, `Lean`, `Lake`, `Mathlib`, `Batteries`, `Aesop`, `Qq`,
`ProofWidgets`, `Plausible`, `ImportGraph`, `LeanSearchClient`; unknown names fail.
Pins establish the provenance of those names.
The inventory configuration is cross-checked against `lakefile.toml`, including default targets
and globs. A `Proofs` component is allowed only under `ConsensusLean.Proofs` and
`ConsensusLean.Instances.Goldilocks.Proofs` (`[checks].proofs_component_prefixes`): check-decls
exempts definitions there from reaches-opaque, which is sound because no trusted layer can
reach them. `Exports` components are refused.

In `scripts/`:

- `check.sh`: the single driver, fixture self-tests and pass/fail/skip summary.
- `check-boundaries.py`, `boundaries.toml`: the layer matrix, its exceptions and the library inventory.
- `check-pins.py`, `pins.toml`: toolchain, dependency revisions, clean checkouts and resolution checks.
- `SpecSurface.lean`, `spec-extensions.txt`, `spec-theorems.txt`, `spec-snapshot.txt`, `instance-spec-snapshot.txt`: persisted-extension policy, theorem hygiene and the reviewed Spec and protected-surface snapshots.
- `CheckDecls.lean`, `check_decls_baseline.txt`: EthLib declaration checker (three local patches, see TRUST.md) and reviewed exceptions.
- `AxiomAudit.lean`, `AxiomAuditMain.lean`, `LICENSE.axiom-audit`: leanprover-community/axiom-audit v0.1.2 (verbatim; step 3b).
- `test_check_decls.sh`, `CheckDeclsTest.lean`, `CheckDeclsTest/`, `CheckDeclsForeign.lean`: verbatim EthLib fixture suite.
- `LICENSE.EthLib`, `vendor.sha256`: CC0 licence and hashes of every vendored copy.
- `fixtures/`: build (`--wfail`), boundary, `sorry` placement, axiom-audit, Spec-surface, review-pin, grep, pins, docs, comparator and Lake-check controls.
- `metrics-baseline.py`: report-only module metrics per layer of `boundaries.toml`
  (`docs/notes/metrics-baseline.md`); step 13 prints its totals.

The fixture libraries are `Challenge` (`Challenge.lean`, comparator statements
with placeholder proofs, importing exactly `ConsensusLean.Statements.Review` and the
`milestone_statements_modules`), rootless
`CheckFixtures` (under `scripts/fixtures/`, each fixture a separate target), and `CheckDeclsTest`
(EthLib fixtures under `scripts/`).
They may contain deliberately unfinished proofs or extra axioms; no checked library reaches them.
`comparator.json` connects the challenge to `Solution.lean`.

## Where the proofs are

### Responsibility and entry-point guide

Read the claim before its proof: [the definition](definition.md) explains the generic contract,
[the mapping](goldilocks-mapping.md) identifies the Goldilocks statement, and
[scenario coverage](scenario-coverage.md) distinguishes witnesses from proof packaging.
The generated library root is an inventory, not the recommended reading order.

| Question | Start here (paths under `ConsensusLean/`) | Responsibility / next layer |
|---|---|---|
| What does correctness require? | `Spec/Problem/CorrectProtocol.lean`, `Statements/Review.lean` | Generic property table and review roots; `Main.lean` composes the sufficiency proof. |
| What does an execution mean? | `Spec/Model/Run.lean`, `Lemmas/Model/View.lean`, `Lemmas/Model/Laws.lean` | Events, holdings and reads; `Proofs/Faithful/Main.lean` packages communication faithfulness. |
| How does a shape give correctness? | `Spec/Shape/Obligations.lean`, `Proofs/Behaviour/Main.lean` | Shape claims refine the generic properties; `Proofs/RegimesRealizable/Main.lean` constructs active regime witnesses. |
| What is the concrete protocol? | `Instances/Goldilocks/Spec/`, `Instances/Goldilocks/AsChainShape.lean` | Node transition rules and their engine representation; `Statements/Obligations.lean` fixes the contract and endpoint. |
| Where is a Goldilocks paper claim stated? | `Instances/Goldilocks/Milestones/Statements/` and the mapping | Milestone vocabulary outside the certified statement surface; `Proofs/<M>/Main.lean` packages proved fields. |
| Where is the endpoint assembled? | `Instances/Goldilocks/Proofs/Growing/Obligations/Main.lean`, `Instances/Goldilocks/Lemmas/Growing/Obligations/Concrete/Endpoint.lean` | Endpoints consume finite regime suppliers, simulation and read projections, rather than assuming open whole-run transport goals. |

The following paths are relative to `ConsensusLean/Instances/Goldilocks/Lemmas/`:

| Area | Entry points and responsibilities |
|---|---|
| `Common/`, `FG/`, `FGChain/`, `FGStore/` | `Common/Claims` states tree/digest facts; `FG/` and `FGChain/` handle chain safety and replay; `FGStore/` lifts them to node stores and effective phases. Consult the milestone's proof entry rather than importing a large hub for one helper. |
| `AC/` | `Basic` and `Trace` provide trace vocabulary; `Steps/` handles node-call preservation and locks; `FrameClaims` records frame statements. `ACBase` and `ACSteps` proof entries assemble the respective milestones. |
| `Compose/` | `Run/` relates the node to AC/FG projections; `Persist/` holds step lemmas of C1.1's induction; no module joins them into C1.1. `Service/{Record,Later}` and `Sleepy/{Served,Transport,Read}` separate service, transport and observable reads. Their parent modules only re-export interfaces. |
| `Healing/` | `Assembly` packages run claims, `Service` packages phase service, `AC/Standalone` is the driven-AC endpoint. `Retention/` and `Outcome/` supply preservation and outcome arguments; the corresponding milestone statements fix their contracts. |
| `Simulation/` | `Interface` states the simulation bundle. `Core`/`Provenance` tie canonical objects and trace cuts to engine holdings; `Queue` follows pool/queue inventories; `Steps` identifies event-local node transitions; `Run` assembles run laws; `Release` follows the release path; `Transport` supplies read-side adapters. |
| `Obligations/` | `ContractDefs` provides proof-side coefficient facts; `NonfinalSuppliers` holds the finite sleepy service; the confirmed, healthy preparation and outage queries are the growing endpoint's (`Growing/Obligations/Queries/Defs`). `HealthyEffective` develops operational update/selection and report coverage. `NetworkTransport` holds the finite services of the population-binding engine run. The growing endpoint (`Growing/Obligations`) assembles the obligations. |

For a report-only inventory of the current checkout, run `python3 -I scripts/metrics-baseline.py`;
`python3 -I scripts/module-cones.py --help` describes static downstream-cone reports. These are navigation
aids, not graph-size gates or measured rebuild times. Historical measurements in `docs/notes/` retain
their original scope. When a module is split, update this table by responsibility, not by line count.

Proof support outside the trusted surface: `ConsensusLean/Lemmas/Problem/Derived.lean` defines
`Agree`, `Safe`, `ReadySafeUpTo` and `FaultsBelow` with their characterising lemmas (not on the trusted surface: the
Goldilocks sheet that read them is archived), and `ConsensusLean/Lemmas/Problem/DerivedFacts.lean` defines `SendsFromZero` and
`Trace.map` with theirs (not protected); `CorrectProtocol` reads none of them. `ConsensusLean/Lemmas/Problem/Facts/` holds the derived `CorrectProtocol.*`
lemmas, including `CorrectProtocol.served`; `ConsensusLean/Lemmas/Blocks/Facts.lean` holds the block lemmas.
`ConsensusLean/Lemmas/Shape/Payload.lean` proves the payload bridges;
`ConsensusLean/Proofs/Behaviour/Main.lean`, `ConsensusLean/Proofs/RegimesRealizable/Main.lean`,
and `ConsensusLean/Main.lean` prove
refinement, coverage/witnesses, `ShapeObligations.correct` and `ShapeObligations.activeService`.
`ConsensusLean/Lemmas/Model/` and `ConsensusLean/Proofs/Faithful/Main.lean` prove
`sysOf_adequate`, `sysOf_log_faithful`,
`Run.held_iff_served`, `sysOf_nonFraming` and `sysOf_laws`, with support for canonical runs
(`canonical_run_from`), truncation (`Run.truncate_*`), views (`Run.mem_viewIdx_iff`)
and non-framing from an idle slashing guard (`honestNeverSlashed`). A node's `Run.ViewIdx` is the closure
of its engine `seen` log; the view lemma gives the event-index form.
Injective-hash lifting is checked in `ConsensusLeanTest/Model/Lift.lean`.

## Rule ownership map

Paths in the table are relative to `ConsensusLean/Instances/Goldilocks/`. For a rule change,
follow the numbered groups in the last column in order:

1. **Definition:** update the reference TeX under `specs/goldilocks/tex/` and the rule definition;
   read back any protected changes against the reference.
2. **Owners:** reprove the owner lemmas and contracts. Write footprints describe fields that can
   change; semantic laws describe the stock recipes and must be revisited when those recipes change.
3. **Consumers:** update affected rule-specific proofs and concrete-run tests. Check whether any
   milestone statements name the old rule directly; restatements need separate review.
4. **Review records:** regenerate `scripts/instance-spec-snapshot.txt` for protected changes;
   update `docs/goldilocks-mapping.md` and `ConsensusLeanTest/Index.lean` for affected citations,
   and regenerate library roots if modules were added or moved.

| Definition (1) | Contract modules (2) | Existing owner lemmas (2) | Change order (3–4) |
|---|---|---|---|
| `Spec/AC/Actions.lean`: `AC.acProposal` | `Lemmas/AC/Contract/Actions.lean`, **wired** through `HandlerFields`, `Compose/Service/PivotBase` and `Compose/ProposalReceipt`. The read-only footprint `acProposal_state` and six field-preservation corollaries are separate from stock view, unlock, getHead, scoring and payload recipes. The field facts also hold for a lock-writing proposal; whole-state identity does not. | `Lemmas/AC/HandlerFields.lean` | 3. Proposal construction and AC-to-Node composition. 4. Review records. |
| `Spec/AC/Actions.lean`: `AC.acOnBlock` | No separate contract; unused laws deleted. | `Lemmas/AC/HandlerFields.lean` | 3. AC block receipt, votes and confirmation. 4. Review records. |
| `Spec/AC/Actions.lean`: `AC.acOnTick` | `Lemmas/AC/Contract/Actions.lean`, **wired** through `HandlerFields`, `Compose/Sleepy/HeldRow` and `Compose/Service/Adopt`. The tick phase equation `acOnTick_state_eq_phases` has 7 direct consumer modules, excluding its defining module; this is not an import-closure count. | `Lemmas/AC/HandlerFields.lean` | 3. AC tick votes and confirmation. 4. Review records. |
| `Spec/AC/Actions.lean`: Vote (`AC.tryVote`, `AC.admitVote`) | `Lemmas/AC/Contract/Actions.lean`, **wired** through `HandlerFields`, `AC/Invariant` and `AC/Steps/Writer`; `tryVote_state` is used by `acOnTick_state` in the contract itself. | `Lemmas/AC/{HandlerFields,PoolFacts}.lean` | 3. Vote attempts, receipts and lock preservation. 4. Review records. |
| `Spec/AC/Confirmation.lean`: Confirmation (`AC.updateConfirmation`, `AC.updateLatestConfirmed`, `AC.optimisticConfirmation`) | `Lemmas/AC/Contract/Confirmation.lean`, **wired** through `HandlerFields`, `PoolFacts`, `AC/Invariant` and `AC/Steps/Writer`. The first two rules have write footprints; optimistic confirmation is owned through `HandlerFields` and `LockStore/Inv`, not an additional unused law. | `Lemmas/AC/HandlerFields.lean`, `Lemmas/AC/LockStore/Inv.lean` | 3. Confirmation, lock updates and record writes. 4. Review records. |
| `Spec/FG/Store/Handlers.lean`: `Store.onAttestation` | No separate contract; unused laws deleted. | `Lemmas/FGStore/Handlers.lean` | 3. FG pool and Node delivery proofs. 4. Review records. |
| `Spec/AC/Actions.lean`: `AC.acToFG` | `Lemmas/AC/Contract/Actions.lean`, **wired** through `HandlerFields`, `Compose/Run/GoldilocksAC` and `Compose/Sleepy/Provenance`. | `Lemmas/AC/HandlerFields.lean` | 3. Source selection, release and healing proofs. 4. Review records. |
| `Spec/Node/State.lean`: `Node.acProposal` | No separate contract; the literal body mirror was deleted. | `Lemmas/Compose/Service/PivotBase.lean`, `Lemmas/Compose/ProposalReceipt.lean` | 3. Node proposal cuts and simulation. 4. Review records. |
| `Spec/Node/Handlers.lean`: `Node.onBlock` | No separate contract. | `Lemmas/Compose/Cuts.lean` | 3. Node block cuts and simulation. 4. Review records. |
| `Milestones/Spec/Node/Handlers.lean`: `Node.onTick` (not protected) | No separate contract. | `Lemmas/Compose/Cuts.lean` | 3. Tick-step composition and simulation. 4. Review records. |
| `Spec/FG/Store/View.lean`: `Store.IsViable` | No separate contract. | `Lemmas/FGStore/{Safety,Frame}.lean` | 3. Frame viability and healing windows. 4. Review records. |
| `Spec/Frame.lean`, `Milestones/Spec/Frame.lean`: viability and ancestry | `Lemmas/AC/Contract/Frame.lean`, **wired** through `AC/Basic`, `AC/FrameStatements`, Locks and healing viability proofs. These laws isolate a change of the frame root; they do not abstract over alternative lock algorithms (veto, anchor selection). `Frame.construction` reports explicit constructors and named fields only: anonymous constructors cannot reliably be recognized without elaboration. | `Lemmas/FGStore/Frame.lean` | 3. Frame geometry, viable walks and healing windows. 4. Review records. |
| `Spec/AC/{Locks,ForkChoice}.lean`: `AC.unlock`, `AC.getAnchor`, `AC.getHead` | `Lemmas/AC/Contract/Locks.lean`, **wired** through `LockStore/{Chain,Unlock,LiveChain}`, `AC/Steps/Core` and `Compose/Service/Head`. These laws isolate a change of the frame root; they do not abstract over alternative lock algorithms (veto, anchor selection). | `Lemmas/AC/LockStore/{Highest,Unlock,Inv}.lean` | 3. Lock preservation and proposal/vote head and anchor proofs. 4. Review records. |
| `Spec/AC/Locks.lean`: `AC.conflictsWithLock` | No separate contract. | `Lemmas/AC/LockStore/{Highest,Inv}.lean` | 3. Confirmation veto and lock-write proofs. 4. Review records. |
| `Spec/AC/Locks.lean`: `fastExpiry` (fast-lock +2 survival) | None; gate only. A weakening of the two-slot floor makes the fact false, so these files must change. | `Lemmas/AC/FastExpiry.lean`: `le_fastExpiry` and `slot_le_fastExpiry` | 3. Known semantic dependents: `Lemmas/AC/Steps/ExpiryFloor.lean`, `Lemmas/Compose/Sleepy/RecordWrites.lean`, `Lemmas/Growing/Healing/Report/FastLockRenewal.lean`, `Lemmas/Growing/Obligations/Healthy/ConfirmedSupply.lean`, `Lemmas/Healing/FloorUpdate.lean` and `Lemmas/Healing/OperationalReports.lean`. 4. Review records. |
| `Spec/AC/Restart.lean`: `AC.acRestart` | `Lemmas/AC/Contract/Restart.lean`, **wired** through `HandlerFields`, `Simulation/Outbox`, `Simulation/Relay` and `Simulation/Queue`. | `Lemmas/AC/{Restart,RestartStamp}.lean` | 3. Restart preservation and replay proofs. 4. Review records. |

For the instrumented rules, [the rule-leak report](checks.md#rule-leak-report) lists body unfolds
and direct uses of the configured rule laws outside the owners, with their union as dependencies
on the rule, as starting points for group 3. Import closure is not a direct-use measurement.

Add new AC knobs as defaulted fields of `ACParams` (`Spec/AC/Schedule.lean`), as with
`optimistic` and `deepDepth`. Give pure `ACInterface` hooks (`Spec/AC/Interface.lean`) default
implementations, following the DP2 `seal` pattern, and note in the read-back that test ACs
inherit the identity default. If an AC knob must depend on `FGP` (so it cannot live in `ACParams`), put a node-called operation on `ACInterface` with a default, and for a Goldilocks-internal knob introduce one defaulted `FGP`-indexed config record (`:= {}`) on `goldilocksAC` and `goldilocksNode` at the first such knob, never a bare positional argument.
Do not add new positional knobs to `goldilocksAC` (`Spec/AC/Instance.lean`) or
`goldilocksNode` (`Spec/Run/Goldilocks.lean`).

Put spec freedoms, such as an order with laws over the frame, in a bundle the statements
already quantify over (`∀ sp` for `ACParams`, or `Setup`), never in positional arguments.
For internal spec choices, use `ACChoices sp FGP` as the defaulted record described above;
introduce it only when the first frame- or `FGP`-dependent freedom needs it.

## Tests (`ConsensusLeanTest/`)

The [statement-to-scenario coverage map](scenario-coverage.md) records premise witnesses, reachable
events, rejection/control pairs, arithmetic checks and branch limitations, especially for Healing
and persistence. Use it before interpreting a missing-witness comment as a work queue.

`lake test` builds this library, including the review pins and citation index. The review files are at the top;
the generic tests are grouped by layer and the Goldilocks tests by component.

- `ReviewAxioms`, `ReviewGuard`: statement alpha-equality, completeness and axiom pins. `MilestoneAxioms`: the axiom
  pins of the other Goldilocks milestones.
- `Gaps`: the gap dispositions. `Index`: every cited name, checked to exist.
- `Problem/Properties`: every L0 property has teeth; local accountability (`local_accountability_teeth`).
- `Problem/Network`: the delivery rule (wakers served strictly before the bound, not instantly), faithfulness, silent runs and truncation.
- `Problem/Regimes`: what each regime admits and rejects; the explanatory regime lemmas of the abstract definition (L0, `docs/definition.md`).
- `Problem/CorrectProtocol`: vacuous systems are not correct; censoring progress, rotating sleepers, η-sleepy history.
- `Model/Basic`, `Blocks/Basic`, `Shape/Basic`: model mechanics, recurrence, compiled roles and poll mode.
- `Shape/Leaks`: do-nothing, fabricating and self-silencing protocols fail `ShapeClaims`; `recorder_live_testK` passes.
- `Shape/Realizable`: coverage, `allProposers_no_witness`, late-GST and late-outage witnesses.
- `Shape/Controls`: positive controls at explicit numbers.
- `Shape/Vacuity`: admissibility rejections, progress fit and tolerance, forgery, `noService_not_obligations`.
- `Model/Lift`, `Fixtures/{Support,Common}`: injective-hash lifting and fixtures; the example contract values are in `ConsensusLean/Examples/Shape/{Bft,Streamlet,Tendermint}.lean`.
- `Tactic/LinarithFrontEnd`: regressions for the `linarith` front end.
- `Goldilocks/`: one folder per component (`FG`, `FGStore`, `Frame`, `AC`, `Compose`, `Run`, `Regimes`, `Persist`,
  `Healing`, `Refinement`), with the concrete executions they share in `Runs/`.

### Gap dispositions

One line per gap (M1–M39 and the vacuous system), with `example`s for the
by-construction rows: `ConsensusLeanTest/Gaps.lean`.
