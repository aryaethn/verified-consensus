# Dynasty contract draft

Status: early, non-binding envelope. No certified definition or default build is changed.
The executable text is `drafts/DynastyContract.lean`, namespace
`Consensus.Draft.Dynasty`. It is outside all Lake libraries and generated roots.
Open targets are definitions of propositions, not axioms, theorems or `sorry` proofs.

## Decisions and limits

- **Weight rule:** weights from the dynasty table are frozen and undiscounted, with inactivity
  scores frozen at capture. This is the intended matching reference-spec change. Do not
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
- The headline quantifies over positive registries for nonempty populations, not UnitStake.
  The empty population remains in all headline quantifiers; positivity is not demanded of its
  impossible FG. Reusable witness proofs may be UnitStake-restricted. No NoWhale premise has
  been placed on Behaviour, Adequate or the headline.
- `GoldilocksImplementation` is an explicit temporary parameter: the trusted FG lane must
  supply the actual extended node/shape family. A typechecked statement over this parameter is
  **not** an implementation or proof of dynasty Goldilocks. The draft's abstract certificate
  predicates likewise require concrete authenticated-replay definitions before freeze.

## Exact old → new: top-level semantics

These are additive sibling declarations during C0. Old refers to the current certified source;
new refers to the named draft declaration, whose complete Lean text is the authoritative proposed
body. Existing timing constants, schemas, PKI, selection and external inputs are unchanged.

| Current definition | Exact proposed replacement contract |
|---|---|
| `System` fields end at `Excuse` | Draft `System` extends it with `weights : Run → V → Nat → Observations V schema.Id`, `countedRead`, and `validationUse`, all defaulting to the unit snapshot. |
| `System.Laws` = trace laws + conviction monotonicity + view monotonicity | Draft `System.Laws` retains `base` and adds `read_exact`, `use_exact`, `read_mono`, `use_mono`. Exactness prevents omitted validation-use pairs. |
| `Protocol` and `ChainShape` have no weight observation | Draft siblings add `weights : StateWeights (Fin pub.n) Out State := {}`. `sysOf` observes `stateBefore i v`, reindexing through `key.symm`; `Family.compiledWeights` observes the compiled state's shape component. |
| `Trace.AccountablySafe`: `Compatible … ∨ (card V : ℚ) * α ≤ (convicted …).card` | Draft `System.AccountablySafe`: `Compatible … ∨ ∃ p, p ∈ (weights r u i).readSnapshots g ∧ p ∈ (weights r v j).readSnapshots g ∧ 0 < total p.weights ∧ α * (total p.weights : ℚ) ≤ mass p.weights (convicted (convicts r) (view r u i ∪ view r v j))`. Same cuts, honesty and evidence union. |
| `System.Healthy X K g r` | `S.toSystem.Healthy X K g r ∧ S.StakeHealthy K.params.β r`. This retains the counted HealthyOn and all old conjuncts. |
| `System.Sleepy X K r` | `S.toSystem.Sleepy X K r ∧ S.SafeWeights r`. |
| `System.Outage X K T b₀ b₁ r` | `S.toSystem.Outage X K T b₀ b₁ r ∧ S.SafeWeights r`. |
| `System.Adequate.prefixClosed` preserves reads, views, log, progress, selection, excuse | Draft `System.Adequate.prefixClosed` preserves all of these on **one and the same prefix witness**, plus equality of `weights` and equivalence of both certificate/use bindings at every retained cut. |
| `Behaviour` and `ShapeClaimsAt` use counted accountability and old regimes | Draft `BehaviourRows` and `ShapeRows` instantiate `Rows` with the weighted predicates. Every unchanged table row has the old quantifier structure, progress window, output scope and collision behavior. Shape claims retain output validity separately. |
| `Realizable` has seven witness clauses | Draft `Realizable` retains all seven clauses, replacing the regime on the **same witness**, with optional activity on that witness. Draft `RealizableActive` instantiates activity with `ProgressActive` and retains weighted `badProposer`. |
| `ShapeObligations` derives realizability generically | Draft `ShapeObligations.realizable : ∀ (V : Type) [Fintype V] [DecidableEq V], K.params.Room (Fintype.card V) → RealizableActive F K V`. Other fields retained; draft laws are explicit. |
| `CorrectProtocol` | Draft `CorrectProtocol` has the same three fields, with weighted `Behaviour`, observation-preserving `Adequate`, and weighted `Realizable`. Room is still counted. |
| `CorrectProtocolWithExcuses` | Same structural/binding-failure disjunction, preserving the original collision exception inside Holds rows only, now over weighted Behaviour and the weighted witnesses. |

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

`RegimesRealizable` adds `∀ V, UnitStake (F.system V)` before the old admissibility,
fit and tolerance premises, and returns weighted `RealizableActive`. The general headline
does not add that premise.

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
`GoldilocksUnitBridge` states actual stock-system equality and `UnitStake` for the
future family's unit specialization. It is not an all-registries equivalence.
This target and the ePBS family/unit equivalence still need implementation-side proofs.

## Proof fan-out: disjoint ownership

All inputs below are frozen only after the trusted-Spec stages and stage-0 join. Until then,
declaration names are proposed names. No proof lane edits statements or another lane's files.
Existing `Main`, `Solution`, snapshots, roots and test pins belong to integration exclusively.
All paths are relative to `ConsensusLean/`; specific exclusions override directory prefixes.

| Lane | Exclusive owned files | Input contract | Output declarations |
|---|---|---|---|
| FG accountability port (critical) | new `ProtocolBlocks/Lemmas/FGDynasty/**` | Stage-0 no-drop theorem in both orientations; deterministic registry; dual quorum; authenticated block prefixes; fork-local popped capture | `Dynasty.chain_accountable`, `Dynasty.shared_snapshot`, `Dynasty.quorum_mono`, `Dynasty.honest_quorum`, `Dynasty.margin` with one shared positive indexed historical snapshot and exact integer evidence bound |
| FGChain invariants + store | `ProtocolBlocks/Lemmas/{FGChain,FGStore}/**`, `ProtocolBlocks/Proofs/{FGSafety,FGStore}/**`, `Instances/Goldilocks/Lemmas/{FGChain,FGStore}/**`; new `Instances/Goldilocks/Lemmas/Dynasty/Run/**` | Extended transition; chain accountability contract; observation semantics | characterising transition lemmas; `Dynasty.Run.coverage`, `authenticated_prefix`, `first_divergent_handoff`, `late_adoption`, `compatible_configs`; coverage proved by seed/handoff induction, not assumed honest finality |
| ProtocolBlocks healing/growing FG | `ProtocolBlocks/Lemmas/{Healing,Growing}/**`, `ProtocolBlocks/Proofs/Growing/**` | Weighted honest-quorum/margin; run compatibility; budget charges | existing component healing/growing endpoint declarations restored at registry-generic types |
| Goldilocks generic/healing | `Instances/Goldilocks/Lemmas/{Generic,Healing}/**` | Counted AC premises plus weighted β, shared-snapshot margin | existing generic and healing declarations; explicit two-height audit for every margin use |
| Goldilocks growing healing | `Instances/Goldilocks/Lemmas/Growing/Healing/**` | prior lane's generic results; coverage and horizon budget | existing growing healing declarations, including historical cache acceptance; report and non-report subtrees can be subdivided later without overlap |
| Obligations/healthy + sleepy/outage | `Instances/Goldilocks/Lemmas/Growing/{Obligations,Continuation,Sleepy,Outage}/**`, `Instances/Goldilocks/Lemmas/Obligations/**`, `Instances/Goldilocks/Proofs/Growing/**`; excluding `Dynasty/Realizable` | Exact regimes; `Premises.stakeFaults`; minimal pair-wise honest-row budget; weighted healthy funnel | concrete finite suppliers, healthy/sleepy/outage claims and obligation assembly; no replacement of counted AC rows |
| Simulation + ePBS | `Instances/Goldilocks/Lemmas/Growing/Simulation/**` **except** `Endpoint/Accountable.lean`; `Instances/Goldilocks/Lemmas/Simulation/**`; `Instances/EpbsGoldilocks/{Lemmas,Proofs}/**` | Concrete dynasty states and reads; shared observation/prefix contracts; ePBS unit pin | weighted observation transport, authenticated read/evidence binding, current simulation endpoints; ePBS results at unit registry |
| Realizability witnesses | new `Instances/Goldilocks/Lemmas/Dynasty/Realizable/**`; new witness tests under `ConsensusLeanTest/Goldilocks/Dynasty/Witnesses/**` | Room, registry admissibility and no-op law; weighted RealizableActive clauses | `Dynasty.realizable` per admitted registry, fixed-seed path; separate `Dynasty.rotating_witness` with genuinely nonconstant installed weights; any obstruction reported before adding NoWhale |
| Weighted endpoint | `Instances/Goldilocks/Lemmas/Growing/Simulation/Endpoint/Accountable.lean`; new `Instances/Goldilocks/Lemmas/Dynasty/Endpoint/**` | chain accountability; coverage/authentication; actual view evidence and read-certificate snapshots | `Dynasty.final_accountable`, α ≥ 1/3 in one common positive indexed snapshot; registry-generic endpoint/headline assembly helpers |
| Unit bridges | new `Lemmas/Dynasty/Unit/**`; new `Instances/Goldilocks/Lemmas/Dynasty/Unit/**`; new `Instances/EpbsGoldilocks/Lemmas/DynastyUnit.lean` (excluded from simulation lane) | C0 cheap bridges; frozen concrete family and cfg | regime/accountability/witness iff bridges; concrete transition/read/evidence iff bridges; `goldilocks_unit`, `epbs_unit`; unit specialization of headline iff current headline |

Trusted-Spec lanes own `Spec/{Problem,Model,Shape}/**`, generic review statements and all instance
Spec/AsChainShape/Statements changes before fan-out. Proof-side AC/Compose constructor touch-ups
are assigned by integration explicitly; they are not implicit permission for every lane to edit them.

## Open join checks (not claims of completion)

1. Replace the implementation parameter with a concrete registry-indexed node. Bind snapshot
   observations to authenticated replay/certificates, not only to arbitrary state fields.
2. The registry condition now covers the whole zero-input handoff cycle. `ZeroPath` starts at
   the seed and is closed under nonrotating `update 0` and rotating
   `activate (pop (update a 0)) index`. `Registry.noop` requires capture equality at update,
   pop, and the complete cycle on that set. `Registry.zeroPath_capture` proves directly that
   seed-reachable zero-input states keep the seed weights. The popped capture phase is included
   because complete-cycle equality alone would not constrain the earlier capture in `rotate`.
   Unit satisfies this trivially. This is why the fixed-seed path is witness-friendly; a genuinely
   nonconstant rotating witness uses nonzero inputs and must still prove this registry condition
   on its zero-input paths. No NoWhale premise is introduced.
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
