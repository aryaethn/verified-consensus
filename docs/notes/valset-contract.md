# Optional validator-set correctness contract

**WIP revision: NOT FOR REVIEW or promotion.** The draft is outside every library and generated root. No trusted declarations, snapshots, stock statements or implementations change. The review map below deliberately distinguishes implemented definitions from unresolved certification targets. Run `python3 drafts/check-valset.py` after building the imports.

## Read-back

`Claim` is a sum: static system/progress, or a supported policy class with its implementation. `CorrectProtocol` uses a problem-owned `CapabilityContract`, containing the stock contract and public service timing. The static branch is exactly `UnitWeights ∧ Consensus.CorrectProtocol`; constant nonuniform weights do not count as static. A dynamic claim quantifies over each policy in the fixed, nonempty advertised class. A policy's authorized-request-sensitive nonconstancy witness excludes an empty authorized alphabet and clock-only changes.

Membership is a problem-fixed replay of **committed inputs**, not merely the plain request ledger. Entries are requests with inclusion epochs and handoffs with current/finalized epochs. Requests precede their block's handoff. This addresses the refinement counterexample in which sibling handoffs with the same request ledger capture different weights. `FGPolicy` is a list-valued decoder interface; the implementation must prove that policy-built registry update/pop/capture/activate is exactly the committed-input replay. Additional necessary inputs must become committed entries, not an arbitrary state callback.

`Policy.step` keys replay protection by `(owner, nonce)`, where owner is `Option V`. Unauthorized/replayed requests leave state and replay protection unchanged. `ExecutionBinding` requires consent for debits and backing or consent for deposits; relays are permitted. Its honest-owner row requires `SubmittedToSome` by actual inclusion time on actual blocks of valid runs, not on arbitrary syntactic decoder inputs. `ExecutionData` fixes the concrete model readers separately; `DynamicExtractionFaithful` certifies those very readers. These predicates need instance soundness proofs: calling a predicate `authorized` does not prove a signature valid. Ordinary transaction liveness still gives inclusion only.

`Source.chain` is the candidate certified/validated, `ledger` its capture-source block prefix, and `log` the exact committed extraction of that prefix. `Bound` authenticates the source, root, index, weights and positive total. `Policy.installed` determines which source logs govern a candidate; `Installed` rejects an old table attached cosmetically to a newer candidate. Bind requires tested sources to be installed for their common candidate, **not ancestors of the node's own final read**. An actual old certificate on an incompatible candidate remains testable.

Governing tables are current installed tables, not staged-next or archived certificate history. They are nonempty, tied to the read chain, and their log projection is exactly the policy's installed list. Tested pairs are all eligible safety-relevant quorum checks, pass or fail, including catch-up re-verification. S-L0 `uses` is exactly their snapshot projection. Eligible checks exclude failures before authentication, not failed authenticated quorums. `DynamicExtractionFaithful` is the new model-level certification target. Its current abstract eligible-test predicate still needs concrete engine identification; an engine quorum-test primitive is the stronger alternative, not implemented here.

Adoption is universal and independent of tests. One honest final read containing a fresh request starts the clock. Every governing source of a ready honest reader after the deadline must contain the request, even if a later request supersedes its effect. Unsuperseded requests additionally satisfy structural `Processed`: the source log contains the request and a first assigned handoff with the required current/finalized epoch gates. `processed_effect` derives semantic reflection, with explicit no-supersession premises before and after that handoff. Supersession witnesses a fresh, conflicting, same-owner request with a distinct nonce in the actual suffix.

`ServiceBinding` describes a unit-cost no-accrual FIFO queue: empty initially, fresh requests appended, only an ordered prefix popped at handoff, the queue shortened by exactly that prefix, and one shared capacity bound per actual pop. Backlog equals the pending queue length, whose entries are fresh occurrences of earlier requests. Assignment is tied to actual pop membership, not a reservation at inclusion. Work conservation uses the eligible queue prefix; eligibility is required once the request gates hold. Variable-balance churn, rewards, leak, ejections and per-epoch deposit admission are **not** implemented: this is a Lite profile, not full EIP economics.

The public deadline starts at max(inclusion cut, healing cut), includes a whole epoch for epoch-clock rounding, `(backlog + churn) / churn` handoff intervals for FIFO service, at least three further handoffs for capture/install/retirement of `{previous,current}`, and catch-up. `epoch_clock` proves the rounding conversion. `HandoffLive` requires actual marker time at or after the named cut, exact committed finalized epoch, and finalized-epoch progress by the interval. **The complete deadline derivation from queue and turnover is still open**, not hidden in a proof claim. In particular, head-of-line gates for earlier pending requests need a bound relative to the target request; queue order and capacity alone do not supply it. The immediate `popEffect` service profile also needs refinement for a policy that stages a table before activation. These are definition-level integration questions, not just missing Lean tactics. No archived table is asked to change.

Healthy charges `< 1/3` faulty weight at the horizon in both members of every historical honest tested pair, including failed/pre-GST tests. This is stronger than pointwise charging. `FGObservationBudget` additionally covers governing/read-path snapshots at cuts with no tests, closing that agreement gap. The threshold is explicitly FG-specific, not an alleged generic `K.params.β` theorem. Sleepy/Outage charge `< 2/3` in one pair member at consumption with contract look-ahead. All counted AC rows remain: suitable for FG-only dynasties, too strong as a claimed generic weighted-AC churn contract.

Accountability is unconditional on regimes. Conflicting honest reads require one common full positive authenticated indexed snapshot, the same capture ledger, provenance on both exact read chains, and evidence in the views at the two read cuts. Equal vectors alone do not suffice. Earlier triggers are permitted. Stage-zero rotation captures at the trigger block and rotates previous/current/next, but does **not yet establish** a certificate for a non-shared block on both read paths. That stronger non-shared-certificate provenance remains an explicit integration limitation.

All seven activity/growth witness rows keep their weighted budgets on the very same run. `Changes` orders before/inclusion/after cuts and requires counterfactual request-caused weight change when that request is removed from replay. `DynamicActive` adds same-run L2 progress activity and a budget-bearing bad-proposer witness. Full all-environment dynamic non-vacuity is still open; the finite controls below are not a correct dynamic implementation.

## S-L0 disposition

Reuse unchanged: `Weight`, `mass`, `total`, `Snapshot`, all reindexing, `Observations`, `StateWeights`, `System.weights`, `UnitWeights`, counted regimes and static bridges. `uses` remains exact per-cut pairs. `readSnapshots` remains certificate provenance, **not governing tables**. New authenticated source/extraction and governing fields sit alongside them. No coordinate hull, arbitrary dynamic accountability seed or default churn/decay slack is added. A future decaying-safety profile needs conservation/budget, queue order and proved slack.

## Exact old → new Challenge inventory

The absent-capability branch preserves **all eight stock statement types verbatim** through aliases below. No quantifier, activity clause, profile or engine failure is replaced by packaging. Optional correctness adds a dynamic branch; separate dynamic targets supplement rather than weaken the static statements.

| Existing Challenge statement | Absent: exact old → new | Additional dynamic target |
|---|---|---|
| `Review.obligationsSufficient` | `Review.ObligationsSufficient` → same type | `DynamicObligationsSufficient C F K`: named weighted proposal-level claims/fit/tolerance/guard, binding/fidelity/service/adoption/activity obligations imply dynamic correctness of that compiled shape. Proof remains open. |
| `Review.obligationsSufficientOn` | `Review.ObligationsSufficientOn` → same type | `DynamicObligationsSufficientOn C F K R`: restricts chain claims to `R`; concludes `DynamicCorrectOn`, keeping clean witnesses and adequacy global. Its binding/service obligations are deliberately stronger, global premises. Proof remains open. |
| `Review.regimesRealizable` | `Review.RegimesRealizable` → same type | `DynamicRegimesRealizable` separately requires `DynamicActive`, including budget-bearing bad proposer on the same run. It is not asserted to follow from stock fit/tolerance alone; `dynamic_regimes_of_obligations` projects the explicitly required activity. |
| `Review.logFaithful` | `Review.LogFaithful` → same type | `DynamicExtractionFaithful`: committed requests/handoffs, roots, stamps and actual eligible tests. Concrete model identification remains open. |
| `Review.heldIffServed` | `Review.HeldIffServed` → same type | No change; neither authentication nor adoption is inferred from held/served. |
| `Goldilocks.meetsObligations` | `Goldilocks.MeetsObligations` → same type | `DynamicShapeObligations` is the proposed obligation record; a concrete policy-built Goldilocks `Meets` endpoint/profile identification is still missing. |
| `Goldilocks.goldilocksCorrect` | `Goldilocks.GoldilocksCorrect` → same type | `DynamicGoldilocksCorrect` fixes class, shape/progress and public Service in the type, with the original optimality conjunct; identification with the actual policy-built FG family remains unfinished. |
| `Goldilocks.goldilocksCorrectWithExcuses` | `Goldilocks.GoldilocksCorrectWithExcuses` → same type | `DynamicGoldilocksCorrectWithExcuses` uses actual compiled `StructuralValid`/`BindingFailure`, never caller-supplied `True`, and retains global laws; concrete policy identity still needs completion. |

`PackagingExperiment` is retained only to make the earlier experiment inspectable and preserve its static controls. Its packaging/projection lemmas are **not** L2 sufficiency or new Challenge statements. Its implementation-owned Service and freely supplied failure predicates are not the current headline contract.

## Per-review map

Status means implemented definition/control, **not** protocol proof or reviewer approval.

| Review item | Implementation and remaining issue |
|---|---|
| Astra 1 | At least three handoffs, full-epoch slack, actual marker inclusion/finalized stamps; `epoch_clock` proved. Full queue/turnover deadline derivation open. |
| Astra 2 | Unconditional prefix, semantic conflicts, actual suffix, queue append/pop/rank/capacity/work conservation, ordered causal Changes, structural Processed. Concrete FIFO policy inhabitant and deadline proof open. |
| Astra 3 | Approved list decoder (root lookup depends on the run's fixed hash), same-block ordering, parent-linked candidate/read blocks, exact entry time/finality, same candidate test pair, P0/P1 provenance alternatives, prefix extraction scoped to retained chains. Concrete engine extraction and precise P0/P1 capture-index mapping open. |
| Astra 4 | Owner consent/backing and owner/nonce scope; unauthorized/replay no-op; eligible authenticated tests include failures. Concrete soundness/model test identification open. |
| Astra 5 | Explicit FG thresholds, named class, compiled shape/progress and stock aliases, separate weighted L2 targets; Lite economics only. Actual policy-built Goldilocks endpoint still open. |
| Neon 1 | Backlog tied to queue length, queue generated by fresh earlier requests and only shortened by ordered pops. Full queue inhabitant open. |
| Neon 2 | Both accountability source chains equal exact `readChain`s; `PathBinding` has the same tie. |
| Neon 3 | Governing exact installed-log image and extra horizon budget on governing/read-path sources; tests share candidate and exact `uses`. Model extraction prevents poisoned/empty tests only after concrete certification. |
| Neon 4 | `FGPolicy.decode : Nat → List Tx`. |
| Neon 5 | Explicit handoff count ≥3 and epoch slack; actual marker-time/finality row. Complete timing proof open. |
| Neon 6 | Sum `Claim` removes unused static/dynamic branch arguments; static eight aliases unchanged; Service belongs to `CapabilityContract`. Historical packaging isolated. |
| Opus F1 | `Policy.installed`, `Installed`, Bind source selection, governing exactness, removed free `adopted`; `Control.stale_not_installed` rejects cosmetic genesis; failed-fork control retained. Concrete policy selection proof open. |
| Opus F2 | Exact `requestProjection` plus decoder/read binding. Erasing included requests now violates execution binding. |
| Opus F3 | Queue-defined rank through exact init/append/drop equations and fresh occurrence provenance; Adoption/Changes use structural Processed, with semantic `processed_effect`. Concrete FIFO instance open. |
| Opus F4 | Request prefix unconditional; supersession excuses only processing/effect. |
| Opus F5 | `owner : Tx → Option V`, replay key `(owner,nonce)`, honest-owner `SubmittedToSome`; `Control.cross_owner_fresh` disproves cross-owner burning. |
| Opus F6 | Separate `DynamicExtractionFaithful` certification target. Engine primitive documented alternative. Abstract eligible-test/source predicates still need concrete model definitions before certification. |
| Opus F7 | Eight stock types unchanged; contract Service, named class/compiled progress, genuine proposal-level weighted targets including On, actual engine excuses, optimality and global laws. Actual dynamic FG identification and sufficiency proofs remain incomplete. |
| Opus F8 | Same source ledger, full snapshot equality, root equals capture-prefix last block. Stage-zero capture supports trigger identity, not yet non-shared certified-block provenance; documented limitation. |
| Opus F9 | Actual marker-time/finalized epoch; full epoch clock allowance; assignment tied to handoff pop, not inclusion reservation; FIFO backlog wait uses handoff intervals. Full gate/turnover proof open. |
| Opus F10 | `CapabilityContract.service`, not implementation timing, governs current headline/targets. Counted-AC scope explicitly FG-only. Historical packaging not a replacement. |

## Proved controls and validation

- New-headline `static_iff`, `static_on_iff`, `goldilocks_static`, `epbs_static`: actual stock systems reduce under unit observations. Historical `PackagingExperiment` also contains the old generic On/excuses controls, not proofs of stock correctness itself.
- Generic `unauthorized_inert`, `replay_inert`, `unit_snapshot`, `epoch_clock`, `processed_effect`; `dynamic_regimes_of_obligations` is explicitly only a projection, not a witness construction.
- Finite controls: admitted nonconstant policy `(1,0) → (1,1)`, exact Bind/read/path, budgets, every later governing source contains and reflects the request, incompatible failed-fork test, invalid/replayed requests inert, stale-source rejection and cross-owner freshness.
- These controls do not establish full `DynamicCorrect`, service binding or all weighted activity families. No `sorry` or axiom is used to conceal the open targets.
- Changed-mode gate against `d90944272c` passed with 35 skipped steps and an incomplete report-only sorry inventory (its target was not built). It builds no library module for this isolated draft. No CI checks ran for the WIP checkpoint; full certification has not run. The isolated draft must always be checked directly; library changed-mode checks deliberately skip it.
