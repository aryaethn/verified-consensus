# Dynasty contract draft

Status: early, non-binding envelope. No certified definition or default build is changed.
The executable text is `drafts/DynastyContract.lean`, namespace
`Consensus.Draft.Dynasty`. It is outside all Lake libraries and generated roots.
Open targets are definitions of propositions, not axioms, theorems or `sorry` proofs.

## Decisions and limits

- **Weight rule:** weights from the dynasty table are frozen and undiscounted, with inactivity
  scores frozen at capture. Do not
  substitute current slashable principal or apply a live discount.
- **Pending owner decision — recommended scope and charges:** accountability and validation
  budgets are different observables. Both survive prefixing exactly
  at every retained cut. A snapshot identity includes its index and capture-block root; equal
  weight vectors do not authenticate a handoff.
- Counted AC population/committee participation and `HealthyOn` remain. Weighted β is additional.
  Healthy charges every historical honest-use pair at the horizon, even pre-GST. Sleepy/Outage
  charge each honest-use pair at its consumer cut, with the minimal honest-row condition on at
  least one member. The sufficient stock budget's bridge requires θ ≥ 1/2 explicitly.
  Generic `Params.Admissible` remains 0 ≤ θ < 1.
- The registry is deterministic, not a strategy callback. Rotation is after core finalization
  and pruning, at most once per block: update → pop → capture → activate. Its guard reads the
  finalized block's **slot**, not its height. Capture is fork-local to the popped handoff state.
- **Modelling choice for owner read-back:** as in stage 0, the AC last-cycle/rollover readiness
  gate is omitted. This is not literal equivalence to the reference specification; S-FG must
  decide the gate and record the fidelity consequence before binding statements freeze.
- The headline quantifies over positive registries for nonempty populations, not UnitWeights.
  The empty population remains in all headline quantifiers; positivity is not demanded of its
  impossible FG. Reusable witness proofs may be UnitWeights-restricted. No NoWhale premise has
  been placed on Behaviour, Adequate or the headline.
- `GoldilocksImplementation` is an explicit temporary parameter: the trusted FG lane must
  supply the actual extended node/shape family. A typechecked statement over this parameter is
  **not** an implementation or proof of dynasty Goldilocks. The draft's abstract certificate
  observations require concrete authenticated-replay definitions before freeze.

### Pending owner items (one decision at a time)

1. Snapshot scopes and charge times: the recommendations above remain pending.
2. The headline quantifies over positive registries **also satisfying `WitnessNoop`**.
   This is stronger witness-friendly admissibility, not required for chain safety; approve
   this class or weaken it to captures on actual zero-input reachable paths.
3. Under `∃ p` over shared read histories, **the seed or any shared-prefix snapshot can
   carry α**: older convictions can account for a later conflict. Confirm this historical
   undiscounted target. `UnitWeights` deliberately includes the authentic seed in every
   read history, without forcing every snapshot to have the seed's root/index.
4. Omitted rollover readiness gate: retain the abstraction or add the gate in S-FG.

## Exact old → new: top-level semantics

These are additive sibling declarations during C0. Old refers to the current certified source;
new refers to the named draft declaration, whose complete Lean text is the authoritative proposed
body. Existing timing constants, schemas, PKI, selection and external inputs are unchanged.

| Current definition | Exact proposed replacement contract |
|---|---|
| `System` fields end at `Excuse` | Draft `System` adds only `weights : Run → V → Nat → Observations V schema.Id`, default unit. No `countedRead` or `validationUse`. |
| `System.Laws` = trace laws + conviction monotonicity + view monotonicity | Unchanged base laws; no `read_mono`, `use_mono`, `read_exact` or `use_exact`. Trusted concrete `observe` defines actual read/certificate binding and complete per-cut consumption; tautological L0 membership laws do not establish either. |
| `Protocol` and `ChainShape` have no weight observation | Siblings add `weights : StateWeights (Fin pub.n) Out State := {}`. `observe i pre st` receives the cut and consecutive states; read history comes from the same current `stateBefore i v` as the read. Per-cut uses must be extracted from this transition, not accumulated. PKI reindexing uses `key.symm`. |
| No registry quantifier | Every `R : Registries` in `MeetsObligations`, `GoldilocksCorrect` and `GoldilocksCorrectWithExcuses` carries `registry : ∀ n, Registry n`, positivity for `n > 0`, and `witnessNoop : ∀ n, (registry n).WitnessNoop`. The latter restricts all zero-input contexts, including popped captures and complete activation cycles, not only update. This stronger admitted class is pending owner read-back. |
| `Trace.AccountablySafe`: `Compatible … ∨ (card V : ℚ) * α ≤ (convicted …).card` | Draft `System.AccountablySafe`: `Compatible … ∨ ∃ p, p ∈ (weights r u i).readSnapshots g ∧ p ∈ (weights r v j).readSnapshots g ∧ 0 < total p.weights ∧ α * (total p.weights : ℚ) ≤ mass p.weights (convicted (convicts r) (view r u i ∪ view r v j))`. Same cuts, honesty and evidence union. |
| `System.Healthy X K g r` | `S.toSystem.Healthy X K g r ∧ S.StakeHealthy K.params.β r`. This retains the counted HealthyOn and all old conjuncts. |
| `System.Sleepy X K r` | `S.toSystem.Sleepy X K r ∧ S.SafeWeights r`. |
| `System.Outage X K T b₀ b₁ r` | `S.toSystem.Outage X K T b₀ b₁ r ∧ S.SafeWeights r`. |
| `System.Adequate.prefixClosed` preserves reads, views, log, progress, selection, excuse | Preserves all on **one and the same prefix witness**, plus equality of `weights` at every retained cut. No extra binding-field conjuncts. |
| `Behaviour` and `ShapeClaimsAt` use counted accountability and old regimes | Draft `BehaviourRows` and `ShapeRows` instantiate `Rows` with the weighted predicates. Every unchanged table row has the old quantifier structure, progress window, output scope and collision behavior. Shape claims retain output validity separately. |
| `Realizable` has seven witness clauses | Draft `Realizable` retains all seven clauses, replacing the regime on the **same witness**, with optional activity on that witness. Draft `RealizableActive` instantiates activity with `ProgressActive` and retains weighted `badProposer`. |
| `ShapeObligations` derives realizability generically | Draft `ShapeObligations.realizable : ∀ (V : Type) [Fintype V] [DecidableEq V], K.params.Room (Fintype.card V) → RealizableActive F K V`. Other fields retained; draft laws are explicit. |
| `CorrectProtocol` | Draft `CorrectProtocol` has the same three fields, with weighted `Behaviour`, observation-preserving `Adequate`, and weighted `Realizable`. Room is still counted. |
| `CorrectProtocolWithExcuses` | Same structural/binding-failure disjunction, preserving the original collision exception inside Holds rows only, now over weighted Behaviour and the weighted witnesses. |
| `CorrectProtocolOn` / `ShapeObligationsOn` | Restrict only the weighted behaviour/claim rows to `Q`; keep weighted adequacy, laws, realizability, admissibility, service, fit, tolerance and guard obligations unrestricted. |

### Obligation sufficiency

Old (`Statements/Review.lean`):

```lean
∀ {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
  {F : ChainShapeFamily O Info} {K : Contract ProgressReq}, ShapeObligations F K →
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    CorrectProtocol (sysOf O (compiled F) V) (shapeProgress F V) K
```

New (draft namespace):

```lean
∀ {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
  {F : Family (O := O) (Info := Info)} {K : Contract Blocks.ProgressReq},
  ShapeObligations F K → ∀ (V : Type) [Fintype V] [DecidableEq V],
    CorrectProtocol (F.system V) (Shape.shapeProgress F.shape V) K
```

`RegimesRealizable` adds `∀ V, UnitWeights (F.system V)` before the old admissibility,
fit and tolerance premises, and returns weighted `RealizableActive`. The general headline
does not add that premise.

### Obligation sufficiency on a class of runs

Old (`Statements/Review.lean`, also certified by `Challenge.lean`):

```lean
∀ {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
  {F : ChainShapeFamily O Info} {K : Contract ProgressReq} (Q : ∀ V : Type, EnvPoint V → Prop),
  ShapeObligationsOn F K Q → ∀ (V : Type) [Fintype V] [DecidableEq V],
    CorrectProtocolOn (sysOf O (compiled F) V) (shapeProgress F V) K (Q V)
```

New (draft namespace):

```lean
∀ {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
  {F : Family (O := O) (Info := Info)} {K : Contract Blocks.ProgressReq}
  (Q : ∀ V : Type, EnvPoint V → Prop), ShapeObligationsOn F K Q →
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    CorrectProtocolOn (F.system V) (Shape.shapeProgress F.shape V) K (Q V)
```

Challenge inventory: `ObligationsSufficient` and `ObligationsSufficientOn` change as
above; `RegimesRealizable` gains `UnitWeights`; `LogFaithful` and `HeldIffServed`
retain their statements (the new observation does not alter communication/served);
the three concrete Goldilocks statements change as below. S-L0 must update Challenge
and Index together; integration owns the final roots/pins.

### Goldilocks endpoint

Old (`Instances/Goldilocks/Statements/Obligations.lean`):

```lean
∀ (S : Setup) (A : ContractAssumptions S),
  ShapeObligationsAs .ebbAndFlow (goldilocks S)
    (goldilocksContract A (contract_coefficients S A))
```

New (with `I : GoldilocksImplementation`, draft namespace):

```lean
∀ (S : Goldilocks.AsChainShape.Setup) (A : Goldilocks.ContractAssumptions S) (R : Registries),
  ShapeObligationsAs .ebbAndFlow (I.family S R)
    (Goldilocks.goldilocksContract A (Goldilocks.contract_coefficients S A))
```

### Headline

Old:

```lean
∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V],
  CorrectProtocol (Model.sysOf schema (compiled (goldilocks S)) V)
    (shapeProgress (goldilocks S) V)
    (goldilocksContract A (contract_coefficients S A)) ∧
    (goldilocksContract A (contract_coefficients S A)).params.OptimalFaultTolerance
```

New (with the implementation parameter):

```lean
∀ (S : Goldilocks.AsChainShape.Setup) (A : Goldilocks.ContractAssumptions S)
  (R : Registries) (V : Type) [Fintype V] [DecidableEq V],
  CorrectProtocol ((I.family S R).system V) (Shape.shapeProgress (I.family S R).shape V)
    (Goldilocks.goldilocksContract A (Goldilocks.contract_coefficients S A)) ∧
    (Goldilocks.goldilocksContract A
      (Goldilocks.contract_coefficients S A)).params.OptimalFaultTolerance
```

### Explicit excuses

Old:

```lean
∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V],
  CorrectProtocolWithExcuses (Model.sysOf schema (compiled (goldilocks S)) V)
    (shapeProgress (goldilocks S) V)
    (goldilocksContract A (contract_coefficients S A))
    (fun r => r.2.StructuralValid) (fun r => r.2.BindingFailure)
```

New (with the implementation parameter):

```lean
∀ (S : Goldilocks.AsChainShape.Setup) (A : Goldilocks.ContractAssumptions S)
  (R : Registries) (V : Type) [Fintype V] [DecidableEq V],
  CorrectProtocolWithExcuses ((I.family S R).system V)
    (Shape.shapeProgress (I.family S R).shape V)
    (Goldilocks.goldilocksContract A (Goldilocks.contract_coefficients S A))
    (fun r => r.2.StructuralValid) (fun r => r.2.BindingFailure)
```

## FG representation and unit results

`FGParams.registry` defaults to unit. `ChainState.cfg` is concrete; its three indexed snapshots
carry provenance. `slots` records replayed block slots for the finalized-root rotation guard.
`FGBlock.input` is replayed registry input. `bestFinal`, justification and timeout all use
`dualQuorum` against the pre-step cfg. No pending-finality filter is added.

Proved in the draft:

- `mass_unit`, `total_unit`.
- `accountablySafe_unit`, including the empty validator type (an actual reader establishes
  positivity when the accountable disjunct is needed).
- `stockBudget_safeWeights`, explicitly θ ≥ 1/2, without changing admissibility.
- `healthy_unit`: exact unit Healthy equivalence, retaining counted HealthyOn.
- `unit_quorum_all_n`: `(0 < n ∧ 2*n ≤ 3*k) ↔ (0 < n ∧ (2*n+2)/3 ≤ k)` for every n and k.
- `dualQuorum_unit`: exactly the old q-test whenever the concrete FG's n ≥ 1 premise holds.
- `rotate_unit`: previous/current/next remain unit; metadata need not remain equal.
- `bestFinal_unit`, `heightEvents_unit`, `stateTransition_unit`: projected core transition
  agrees with the actual current transition, not just an independently copied threshold.
- `unit_read_evidence`: the draft extension's underlying engine system is definitionally
  the stock engine for its supplied family. This does **not** identify the future dynasty family
  with stock Goldilocks.
- `epbs_unit_default`: unit-pinning a supplied system preserves that whole system.

Stated, not proved: `UnitRegimeBridges` (sleepy/outage on valid runs and L0 witnesses),
`CoverageInduction`. `UnitTransitionBridge` is proved by `unit_transition_bridge`.
`UnitWeights` says every observed vector is all-one and one authentic all-one seed
belongs to every read history; indices and roots of all other observations remain
unchanged. `accountablySafe_unit` and `healthy_unit` are proved for this general
condition, not only the artificial default singleton. `GoldilocksUnitBridge` and
the shared-node form of `EpbsUnitBridge` request run transport,
not literal equality of systems with different state types. Transport preserves
valid runs, excuses, points/cuts/times, reads, views, convictions, log (including
FG tags and inbox), external data, progress and selection.
`UnitEndpointParts` names the remaining behaviour/adequacy/realizability proof
outputs. `unit_endpoint_iff` and `goldilocks_unit_endpoint_iff` prove assembly from
those outputs; **neither constructs the still-missing concrete transport or its
component proofs**. No all-registries equivalence is asserted.
`UnitCorrespondenceSufficient` states the fuller generic theorem target with explicit
θ ≥ 1/2, admissibility and observation-prefix adequacy transport. Those are necessary:
arbitrary all-one observations can change provenance on every prefix, and ordinary
trace/log correspondence alone cannot recover the new prefixClosed clause. The
generic theorem and unit sleepy/outage/witness proofs are still open, not claimed proved.

## Review delta: classification, binding and coverage

1. `Counted` and `heightEvents` share `finalizedCountingState` and
   `JustificationGuard`: `dualQuorum c t.target ∧ (¬ t.previousHeightJustified ∨ t.hF = t.hj)`.
   Progress is classified only when that entire guard fails and the progress quorum
   and delay hold. `heightEvents_blocked_target` proves the barred-target regression case.
2. `ChainAccountability` returns `E ⊆ qa ∩ qb`, with `EvidenceAt c d j x` for
   every member and the integer mass bound on **E**, not on an arbitrary evidence set.
   `OuterAuthenticated` binds parent-linked full outer blocks (including input and AC
   payload). `Captured` reconstructs seed/handoff capture from replay. The conclusion
   is full snapshot equality `pa = pb`, including root and index. `capture_replay_identity`
   proves identity from a reconstructed common parent prefix and handoff block; deriving
   those common prefixes, or earlier evidence, is the chain port's nontrivial obligation.
3. Following the more specific architecture decision, the extra L0 binding fields/laws
   and **both** observation monotonicity laws are deleted. Binding is the trusted concrete
   `observe` definition, not new arbitrary fields. `uses r v i` means pairs consumed at
   cut i only; historical entries are charged when actually reused, not at every later cut.
   `CoverageInduction` requires a common witness
   among the relevant use-pair members or current read observations, or earlier evidence;
   choosing an unrelated installed seed cannot discharge the use-pair clause. The
   read-history clause intentionally permits the seed (pending owner item 3). Late adoption must enter
   the observed-use budget and be authenticated (completeness as well as soundness).
4. Unit provenance and transport are as described above; concrete proofs remain open.
5. `Registry` now supplies its application type, seed, full-block-plus-post-FG update,
   pop, capture and activation with **installed weights**, matching stage 0's operation
   interface. No claim is made that stage 0's core theorem directly covers the stock guard.
   `Registry.WitnessNoop` is explicitly stronger, witness-friendly admissibility, **not
   a safety requirement**. It preserves popped capture but also unsampled intermediate
   phases and arbitrary installed weights. A weaker actual-reachable-capture law can
   replace it when the witness lane supplies its construction. The headline's admitted
   registry class currently includes this stronger witness condition explicitly.
6. Exact trusted ownership and named join contracts follow below. The owner decision on
   scope and charge times remains pending; none of these fixes changes the proposed charges.

## Proof fan-out: disjoint ownership

All inputs below are frozen only after the trusted-Spec stages and stage-0 join. Until then,
declaration names are proposed names. No proof lane edits statements or another lane's files.
Existing `Main`, `Solution`, snapshots, roots and test pins belong to integration exclusively.
All paths are relative to `ConsensusLean/`; specific exclusions override directory prefixes.

| Lane | Exclusive owned files | Input contract | Output declarations |
|---|---|---|---|
| L-generic | `Lemmas/{Model,Problem,Shape}/**`, `Proofs/{Behaviour,Faithful,RegimesRealizable}/**` | S-L0 weighted definitions, same-prefix weights, UnitWeights | `ObligationsSufficient(On)` proofs, compile/sysOf observation transport, weighted prefix closure, generic realizability and correspondence theorem |
| FG accountability port (critical) | new `ProtocolBlocks/Lemmas/FGDynasty/**` | Stage-0 no-drop theorem in both orientations; deterministic registry; dual quorum; authenticated block prefixes; fork-local popped capture | `Dynasty.chain_accountable`, `Dynasty.shared_snapshot`, `Dynasty.quorum_mono`, `Dynasty.honest_quorum`, `Dynasty.margin` with one shared positive indexed historical snapshot and exact integer evidence bound |
| FGChain invariants + store | `ProtocolBlocks/Lemmas/{FGChain,FGStore}/**`, `ProtocolBlocks/Proofs/{FGSafety,FGStore}/**`, `Instances/Goldilocks/Lemmas/{FGChain,FGStore}/**`; new `Instances/Goldilocks/Lemmas/Dynasty/Run/**` | Extended transition; chain accountability contract; observation semantics | characterising transition lemmas; `Dynasty.Run.coverage`, `authenticated_prefix`, `first_divergent_handoff`, `late_adoption`, `compatible_configs`; coverage proved by seed/handoff induction, not assumed honest finality |
| ProtocolBlocks healing/growing FG | `ProtocolBlocks/Lemmas/{Healing,Growing}/**`, `ProtocolBlocks/Proofs/Growing/**` | Weighted honest-quorum/margin; run compatibility; budget charges | component endpoints restored; weighted `cache_quorum`: for reachable `st`, each `X ∈ {st.J,st.F}` is genesis or `∃ c Q, dualQuorum c Q ∧ CountedOnStoreChain st c Q X ∧ ∀ v ∈ Q, ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = X.root`; cfg/certificate authentication is part of `CountedOnStoreChain`, not a free cfg |
| Goldilocks generic/healing | `Instances/Goldilocks/Lemmas/{Generic,Healing}/**` | Counted AC premises plus weighted β, shared-snapshot margin | existing generic and healing declarations; explicit two-height audit for every margin use |
| Goldilocks growing healing | `Instances/Goldilocks/Lemmas/Growing/Healing/**` | prior lane's generic results; coverage and horizon budget | existing growing healing declarations, including historical cache acceptance; report and non-report subtrees can be subdivided later without overlap |
| Obligations/healthy + continuation | `Instances/Goldilocks/Lemmas/Growing/{Obligations,Continuation}/**`, `Instances/Goldilocks/Lemmas/Obligations/**`, `Instances/Goldilocks/Proofs/Growing/**` | `StakeHealthy`, counted AC rows, healthy funnel, other lanes' frozen endpoints | healthy finite suppliers, continuation and obligation assembly; no replacement of counted AC rows |
| Sleepy/outage | `Instances/Goldilocks/Lemmas/Growing/{Sleepy,Outage}/**` | Per-cut `SafeWeights`, weighted cache_quorum, stock θ range where used | sleepy safety/liveness and outage persistence suppliers |
| Simulation | `Instances/Goldilocks/Lemmas/Growing/Simulation/**` **except** `Endpoint/Accountable.lean`; `Instances/Goldilocks/Lemmas/Simulation/**` | Concrete states/reads and authenticated coverage | observation, read/evidence, prefix and run transport; simulation endpoints |
| ePBS pin | `Instances/EpbsGoldilocks/{Lemmas,Proofs}/**` **except** `Lemmas/DynastyUnit.lean` | S-L0 default-unit system; S-FG node-sharing decision | ePBS stays stock by recommendation: `UnitDefaultBridge`; if S-FG shares extended node, use `EpbsUnitBridge` correspondence and remaining unit parts |
| Realizability witnesses | new `Instances/Goldilocks/Lemmas/Dynasty/Realizable/**`; new witness tests under `ConsensusLeanTest/Goldilocks/Dynasty/Witnesses/**` | Room, registry admissibility and no-op law; weighted RealizableActive clauses | `Dynasty.realizable` per admitted registry, fixed-seed path; separate `Dynasty.rotating_witness` with genuinely nonconstant installed weights; any obstruction reported before adding NoWhale |
| Weighted endpoint | `Instances/Goldilocks/Lemmas/Growing/Simulation/Endpoint/Accountable.lean`; new `Instances/Goldilocks/Lemmas/Dynasty/Endpoint/**` | chain accountability; coverage/authentication; actual view evidence and read-certificate snapshots | `Dynasty.final_accountable`, α ≥ 1/3 in one common positive indexed snapshot; registry-generic endpoint/headline assembly helpers |
| Unit bridges | new `Lemmas/Dynasty/Unit/**`; new `Instances/Goldilocks/Lemmas/Dynasty/Unit/**`; new `Instances/EpbsGoldilocks/Lemmas/DynastyUnit.lean` (excluded from simulation lane) | C0 cheap bridges; frozen concrete family and cfg | regime/accountability/witness iff bridges; concrete transition/read/evidence iff bridges; `goldilocks_unit`, `epbs_unit`; unit specialization of headline iff current headline |

**Single margin owner:** FG accountability port owns the weighted mathematical
quorum margin (`Dynasty.margin`). FGChain/store owns the existing
`Instances/Goldilocks/Lemmas/FGChain/QuorumMargin.lean` only as an adapter to that
result; it does not invent a competing threshold/charge contract.

**Integration touch-up list (exclusive, no implicit shared ownership):**
`ProtocolBlocks/Lemmas/{AC,Compose,FinalWindow,Outage,Common,Frame,Arithmetic,Model}/**`,
`ProtocolBlocks/Proofs/ComposeAnyAC.lean`, `ProtocolBlocks/Milestones/Statements/**`,
`Instances/Goldilocks/Lemmas/{AC,Compose,Common}/**`,
`Instances/Goldilocks/Lemmas/Growing/{AC,Compose,Optimistic,Run}/**`,
`Instances/Goldilocks/{Milestones,Results}/**`, `Instances/Goldilocks/Proofs/ACBase.lean`,
`ConsensusLean.lean`, `ConsensusLeanTest.lean`, `ConsensusLeanWitness.lean`,
`scripts/boundaries.toml` and all final pins/snapshots/Challenge/Solution glue.
The three roots and `scripts/boundaries.toml` are repository-relative paths,
unlike the `ConsensusLean/`-relative module paths above. Specific trusted assignments
to S-L0/S-FG below override integration's residual ownership; integration applies
the final combined snapshots and roots, rather than editing them concurrently.
For `Milestones/Spec` changes required by S-FG, integration assigns the exact
files to S-FG before fan-out; all other touch-ups remain integration's work.

`CountedOnStoreChain` in the cache signature is a required S-FG declaration:
it exhibits a reachable parent-linked store chain, the replayed pre-cfg and the
counted certificate naming X. PB-healing must return this witness, not merely
the existence of some all-one-compatible or arbitrary cfg. This output is consumed
by SleepyFG, Outage/S5Walk and Healing/Frontier/Rows in other lanes.

**Fan-out gate and critical path:** S-FG first publishes all lane output
declarations as `sorry` stubs **under Lemmas/**, with the appropriate sorry-enabled
layers and generated roots. No stubs enter trusted Spec/Statements. Integration
applies the roots/layer changes during this gate and keeps unfinished closures
out of Main/Solution. Then all proof lanes start against frozen statements:
S-FG → max(port, coverage, growing healing) → endpoint/obligations → integration/full.yml.
Right after S-L0, start L-generic, the unit L0 regime bridges and the ePBS stock pin.
The witness lane supplies S-FG's nonconstant-run delivery through two handoffs;
this is an explicit required pre-freeze join, not a reason to block other proofs.

### Trusted-Spec ownership and joint contracts

These are exact initial edit sets (paths relative to `ConsensusLean/`), not blanket
permission to change every Spec module. Additional files require an integration assignment.
Exceptions: `Challenge.lean`, `ConsensusLeanTest/Index.lean` and
`scripts/spec-snapshot.txt` below are repository-relative paths.

- **S-L0:** `Spec/Problem/{Basic,Properties,Regimes,CorrectProtocol}.lean`,
  `Spec/Model/{Protocol,System}.lean`,
  `Spec/Shape/{Shape,Compile,Claims,Obligations,OnRuns}.lean`,
  `Statements/Review.lean`, `Challenge.lean`, `ConsensusLeanTest/Index.lean` and
  `scripts/spec-snapshot.txt`. Owns the one weights field, no new mono/binding laws,
  and same-prefix preservation. Root/pin edits are applied by integration at the gate.
- **S-FG:** `Instances/Goldilocks/Spec/FG/{State,Client}.lean`,
  `Instances/Goldilocks/Spec/FG/Store/{Handlers,Label,Sigma,View,Duties}.lean`,
  `Instances/Goldilocks/Spec/Common/{Block,Params,Tree}.lean`,
  `Instances/Goldilocks/Spec/Node/{State,Handlers}.lean`,
  `Instances/Goldilocks/Spec/Frame.lean`, `Instances/Goldilocks/Spec/Run/Goldilocks.lean`,
  `Instances/Goldilocks/{AsChainShape,NodeAsChainShape}.lean`,
  `Instances/Goldilocks/Statements/Obligations.lean`.
  Owns deterministic registry/replay, concrete certificate binding and registry-indexed node.
  Changes to the corresponding `Milestones/Spec` modules, AC constructors and ePBS adapters
  must be separately assigned before edits; they are not silently shared with proof lanes.
- **Joint `NodeReplayObservations`:** S-FG supplies trusted concrete `observe`:
  read history = authentic seed plus Uses-snapshots of all Counted certificates on
  the chain certifying the final read, computed from the same state as the read;
  uses = pairs consumed at this cut, including validated cache chains. State metadata
  must include prev/current whenever an honest FG quorum test uses them, **even when
  the test fails**: Healthy's horizon β budget charges these tests as well as successful
  certificates, so a faulty-heavy pair cannot stall without being observed.
  State metadata
  must distinguish consumption on repeated/no-op/restart cuts. S-L0 supplies the adapter.
  Store/simulation proves correspondence to accepted histories, evidence and same-prefix
  transport. No `read_exact`/`use_exact` fields are reintroduced.
- **Joint `EarlyLateAuthenticatedCoverage`:** S-FG supplies the concrete interpretation
  of `CoverageInterface`, `OuterAuthenticated`, `Counted` and `EvidenceAt`. FGChain/store
  and simulation supply the seed/handoff/first-divergence/late-cache induction and evidence.
  The critical chain port proves `ChainAccountability` for the **stock justification guard,
  window 1 and outer-root provenance**; stage 0 is an input theorem to port, not a direct import
  that discharges those differences. `capture_replay_identity` is only the deterministic join.
  S-FG must instantiate the port with stage 0's `RootsInjectiveOn`, `Conflict` and
  `EvidenceAt`, in both orientations, preserving `E ⊆ qa ∩ qb`. Draft `OuterAuthenticated`
  includes within-chain as well as cross-chain root injectivity and excludes the genesis
  root from non-genesis blocks. Draft `Conflict`/`EvidenceAt` are explicit root/Prop
  forms of those predicates, not arbitrary parameters. The adapter prepends stage 0's
  explicit genesis to our list (which omits it) and proves equivalence; no off-by-one
  certificate/history shift may be assumed away.
- **Joint `ConcreteUnitTransport`:** S-FG exposes the projection of extended state, runs
  and replay to stock; store/simulation supplies coverage/evidence transport; the unit lane
  proves `UnitTransport`, `UnitEndpointParts`, `GoldilocksUnitBridge` and `EpbsUnitBridge`.
  `unit_endpoint_iff` then assembles the endpoint. Structural/binding-failure predicates
  must also be transported for the explicit-excuses endpoint.
- The witness lane owns the genuinely nonconstant rotating run and its admissibility
  proof. Integration alone owns generated roots, snapshots, `Main`, `Solution`, comparator
  pins, fidelity read-back and full CI. AC/Compose constructor touch-ups remain explicit
  integration assignments, not implicit permission for every lane.

### S-L0 deliverable list

- One `System.weights` field, default unit; no extra observed binding fields or mono laws.
- Weighted AccountablySafe, StakeHealthy, per-cut SafeWeights, Healthy/Sleepy/Outage,
  prefixClosed + weights, same-witness Realizable/RealizableActive,
  CorrectProtocol (+Excuses, +On), ShapeRows and ShapeObligations (+On).
- ObligationsSufficient(On), RegimesRealizable with UnitWeights, Challenge and Index
  updates, and an old → new table covering **every** Challenge statement.
- Proved UnitWeights lemmas and non-vacuity theorems: a 3-validator weighted run
  excluding the forgery counterexample under SafeWeights, plus a reachable accountable
  disjunct. These are S-L0 deliverables, not claims that C0 already proves them.
- Regenerated `spec-snapshot.txt` and a prose read-back of each changed definition.

### S-FG deliverable list

- App/Registry/WitnessNoop/Registries/Cfg/dualQuorum/rotation/transition/initial,
  honest block input rule, rollover-gate decision, cfg per store block and cache validation,
  and actual registry-indexed node/shape family.
- Trusted concrete observe with seed + Counted read history from the same state as the
  read, and **per-cut** consumed pairs including validated caches (subject to pending scope).
- Actual MeetsObligations/GoldilocksCorrect(+Excuses) quantifying `∀ S A R`, **without I**;
  C0's temporary implementation parameter is removed only when that family exists.
- Fully instantiated ChainAccountability; unit quorum/transition and zero-path bridges;
  a decide/#eval nonconstant-weight run through **at least two handoffs**, supplied jointly
  by the witness lane, not only a fixed-seed path.
- `instance-spec-snapshot.txt`, fidelity read-back against the reference and dynasty model,
  explicitly including the omitted rollover gate; all frozen lane stubs/layers/roots.
- Decide ePBS stock-versus-shared node: recommend keep ePBS on stock (cheap default pin);
  a shared extended node requires the same correspondence as Goldilocks, not equality.
- Send both snapshot diffs and headline old → new/read-back for the pending owner decisions,
  one at a time: scopes/charges, witness-noop class, seed/α freedom, rollover gate.

## Open join checks (not claims of completion)

1. Replace the implementation parameter with a concrete registry-indexed node. Bind snapshot
   observations to authenticated replay/certificates, not only to arbitrary state fields.
2. `Registry.WitnessNoop` covers the whole zero-input handoff cycle, including popped
   capture. `Registry.zeroPath_capture` proves fixed seed weights on `ZeroPath` under that
   explicit stronger witness condition. Unit satisfies it. A nonconstant witness must
   establish the admitted registry laws, or motivate a weaker actual-path witness law;
   the stronger condition is not needed by chain safety. No NoWhale premise is introduced.
3. Port coverage to actual accepted histories, including first divergent handoff and late cache
   adoption. No arbitrary next/off-branch vector is admitted by the intended semantics.
4. Prove all unit regime/activity/witness equivalences. The generic admissibility range remains
   unchanged; below θ = 1/2 the stock bridge is not asserted.
5. A nonconstant rotating witness, complete unit family/ePBS bridges, stage-0 no-drop proof in
   both orientations, snapshot regeneration, fidelity read-back and full certification gate the
   binding text. Typechecking this draft is none of those gates.

## Reproduction

```sh
lake build ConsensusLean.Instances.Goldilocks.Statements.Obligations Mathlib.Tactic.Linarith
python3 drafts/check-dynasty.py
python3 -I scripts/check-boundaries.py
```

The Python checker only reconstructs Lean's module setup from Lake's cached imports and runs
`lake env lean` with warnings as errors; no local `.olean` copies or new library inventory are
needed. Default trusted/library roots stay unchanged. No `sorry` or axiom exists in this draft.
