# Goldilocks mapping

From the Goldilocks references to the Lean definitions, milestones and names (one mapping
file per instance). Every Lean name here is fully qualified (namespace `Consensus`) and must be listed in
`ConsensusLeanTest/Index.lean`, whose build checks that it exists (check.sh step 12).

## Review path

To check a claim: find its node in CLAIMS (its §"Lean status" names the Lean statement and its status), read the
statement, then its row and modelling notes in the section below. Challenge certifies three Goldilocks statements,
the endpoint `MeetsObligations`, headline `GoldilocksCorrect`, its additive explicit-excuse form
`GoldilocksCorrectWithExcuses`, all at every vote binding, including the endpoint's outage and sleepy claims
(`ConsensusLean/Instances/Goldilocks/Statements/Obligations`, trusted surface, protected snapshot).
The comparator checks that `Solution.lean` proves them, by `Proofs/Growing/Obligations/Main.lean`,
`ShapeObligations.correct` and the validity-split corollary in `Lemmas/Model/Excuses.lean`.
The other finished milestones are proved lemmas (`docs/decisions.md` §"Trusted surface and Challenge scope"):
their statements are under `ConsensusLean/Instances/Goldilocks/Milestones/Statements/` or, for the shared
FG and Compose/AnyAC blocks, `ConsensusLean/ProtocolBlocks/Milestones/Statements/` (not on the trusted surface), and
`ConsensusLeanTest/MilestoneAxioms.lean` proves each by its `Proofs/<M>/Main.lean` and pins its axioms. Every other
statement (including the refinement interface) has its status in `docs/roadmap.md`.
Common and Frame claims are proof-side definitions in `Lemmas/Common/Claims` and
`Lemmas/AC/FrameClaims`, outside the trusted surface and `Challenge`; their names and meanings
are unchanged. The latter also owns the frame-sequence vocabulary, not needed by any milestone statement.

| Statement | Module | CLAIMS nodes | Section | Status |
|---|---|---|---|---|
| `Consensus.Goldilocks.FG.FGSafety` | `ProtocolBlocks/Milestones/Statements/FGSafety` | G0.2 (part), G0.5, G0.7 (c), G0.8–G0.10, G1.1, G1.3 | First slice | proved (lemma) |
| `Consensus.Goldilocks.Store.FGStoreLocal` | `ProtocolBlocks/Milestones/Statements/FGStore/Local` | F.2 (store), G0.1 (store), G0.2 (c), (h), G0.3, G0.3 (frame) at the store, G0.4 (height), C0.2 (`Σ`) | FGStore | proved (lemma) |
| `Consensus.Goldilocks.Store.Growing.FGStoreTrace` | `ProtocolBlocks/Milestones/Statements/FGStore/Growing` | G1.4, G1.10 (core), under growing faults (the static bundle is retired, owner decision) | FGStore | proved (lemma) |
| `Consensus.Goldilocks.Store.Growing.FGStoreService` | `ProtocolBlocks/Milestones/Statements/FGStore/Growing` | G1.6, G1.7, G1.8 under growing faults (the static bundle is retired, owner decision; G1.9 (a)'s lemma stays, G1.9 (b) is `Healing.Growing.CacheAcceptance`) | FGStore | proved (lemma) |
| `Consensus.Goldilocks.AC.ACBase`, `Consensus.Goldilocks.LocalRunReachable` | `Milestones/Statements/AC/Base` | F.1, A0.1–A0.9 (the trace contract is not a node) | ACBase | proved (lemma) |
| `Consensus.Goldilocks.AC.Growing.ACSteps` | `Milestones/Statements/AC/Growing` | A1.1–A1.5, A1.8 | ACSteps (growing) | proved (lemma) |
| `Consensus.Goldilocks.Compose.ComposeInterfaceStatements` | `ProtocolBlocks/Milestones/Statements/Compose/Interface` | C0.1 at the AC; A0.6, A0.9 consequences; C0.5 (c) | Compose/AnyAC | proved (lemma) |
| `Consensus.Goldilocks.Compose.ComposeNodeStatements` | `ProtocolBlocks/Milestones/Statements/Compose/Node` | C0.1–C0.5 at the node | Compose/AnyAC | proved (lemma) |
| `Consensus.Goldilocks.Compose.EventOrder`, `Consensus.Goldilocks.Compose.ReadyImpliesJoined` and the six other run statements (the projections) | `Milestones/Statements/Compose/Run` | F.5 (run), F.4, C0.5 | Persist | proved (lemma) |
| `Consensus.Goldilocks.Regimes.Growing.always_statements` (the six growing rows of `Milestones/Statements/Regimes/Growing`; the static rows of `Regimes/Always` are retired, owner decision) | `Milestones/Statements/Regimes/Growing` | R.7, R.8 | Regimes | proved (lemma) |
| `Consensus.Goldilocks.Regimes.Growing.GrowSleepy` | `Results/Statements/SleepyGrowth` | R.2, strict growth under growing faults at a committee (R.2's inclusion `Regimes.Growing.IncludeSleepy` is a lemma it reads; R.1 is retired) | Regimes | proved (lemma) |
| `Consensus.Goldilocks.Regimes.Growing.OptimisticInclusion` | `Results/Statements/OptimisticInclusion` | OI, optimistic inclusion at a committee with an adversary of at most a quarter (internal; not a target row, not in Challenge, Solution or the obligations; proof `Regimes.Growing.optimistic_inclusion` in `Proofs/Growing/OptimisticInclusion/Main`) | Regimes | proved (lemma) |
| `Consensus.Goldilocks.Regimes.Growing.OptimisticInclusionForwardSecure` | `Results/Statements/OptimisticInclusionForwardSecure` | OI with forward-secure vote keys (`Consensus.Goldilocks.Growing.ForwardSecureVotes`): members counted honest at `t_p + Δ` (internal; not a target row, not in Challenge, Solution or the obligations; proof `Regimes.Growing.optimistic_inclusion_forward_secure` in `Proofs/Growing/ForwardSecure/OptimisticInclusion`, through the genuine-quorum forms of the optimistic lemmas that `optimistic_inclusion` also uses) | Regimes | proved (lemma) |
| `Consensus.Goldilocks.Regimes.Growing.HonestVotesByDeadline` | `Results/Statements/OptimisticInclusionForwardSecure` | the honest side of the forward-secure law: votes emitted by their deadline `t_s + Δ` (internal; proof `Regimes.Growing.honest_votes_by_deadline` in `Proofs/Growing/ForwardSecure/VoteDeadline`) | Regimes | proved (lemma) |
| `Consensus.Goldilocks.ForwardSecure.ForwardSecureVotesOfModel` | `Results/Statements/ForwardSecureModel` | forward-secure vote keys in the execution model (`Consensus.Model.Run.ForwardUnforgeable` at `Consensus.Goldilocks.ForwardSecure.voteRoleDeadline`): at a committee vote binding the model condition gives the node-level law on the canonical node trace (internal; not in Challenge, Solution or the obligations; proof `Consensus.Goldilocks.ForwardSecure.forward_secure_votes_of_model` in `Proofs/Growing/ForwardSecureModel/Bridge`, an unfinished milestone) | AsChainShape, Simulation and Obligations | proved (lemma) |
| `Consensus.Goldilocks.ForwardSecure.GoldilocksSignsByDeadline` | `Results/Statements/ForwardSecureModel` | the honest side in the execution model (`Consensus.Model.Run.SignsByDeadline` at the vote-role deadlines): honest Goldilocks signing in a committee vote role of slot `s` is by `t_s + ΔAC` on every valid run (internal) | AsChainShape, Simulation and Obligations | stated (proof open) |
| `Consensus.Goldilocks.MeetsObligations` (Ebb-and-Flow obligations) | `Statements/Obligations` | CLAIMS §"The obligations endpoint" | Obligations | proved in Solution |
| `Consensus.Goldilocks.GoldilocksCorrect` (`CorrectProtocol`) | `Statements/Obligations` | CLAIMS §"The obligations endpoint" with `ObligationsSufficient` | Obligations | proved in Solution |
| `Consensus.Goldilocks.GoldilocksCorrectWithExcuses` (the same per-run table, or an explicit binding failure) | `Statements/Obligations` | CLAIMS §"The obligations endpoint", restated on structural runs | Obligations | proved in Solution |

The additive headline `Consensus.Goldilocks.GoldilocksCorrectWithExcuses` keeps schedule and sleep as
run premises. On each such run, the complete behaviour table holds on that single run, or there is
a signature forgery, a credential failure, or an inadmissible selection. An observed hash collision
excuses only `Holds` rows, never `HoldsAlways` rows (non-framing, nesting and final monotonicity).
The laws `convicts_mono` and `view_mono` remain global over all runs. Selection admissibility is a
deployment binding, not itself a cryptographic claim: `SelValid` checks every selection role,
including slots beyond the horizon. Selection is external data fixed before execution; its failure
is a concrete fact about run data, not necessarily an observed event.
The network regimes, timing bounds and progress requirements of each row are
unchanged; so are the original adequacy and realizability requirements. This is a deterministic,
run-wide disjunction, not a probability bound or a proof of concrete cryptographic security.

Changes to a transcribed claim are recorded in the rows they change and in `docs/decisions.md`
§"Goldilocks model choices".

## References

The live spec is in this repository at [`specs/goldilocks/tex/`](../specs/goldilocks/tex/), edited here; it
is the reference for every section below. File names below (`shared/fg.tex`, `composition.tex`, …) are relative to that folder.

| Id | Document | Role |
|---|---|---|
| SPEC | [`goldilocks-spec.tex`](../specs/goldilocks/tex/goldilocks-spec.tex) (formerly `fgsa-spec.tex`) | the current Goldilocks spec (with loose BJ and weakened E1) |
| CLAIMS | [`goldilocks-claims.tex`](../specs/goldilocks/tex/goldilocks-claims.tex) | the claims and proof DAG that the instance statements transcribe; §"Lean status" lists every node's statement and status |

## Baseline (archived)

The pre-foundation pinned numbers (the archived `Shape.goldilocksContract` at `FGSAParams`) and the properties sheet
(`GoldilocksTarget`, `GoldilocksExtraAt`) are archived in [`archive/consensus-lean-baseline`](https://github.com/ethlabs-org/verified-consensus/tree/79cdddc8e8e4c981211076da0ab1e7ee0bac1a25/archive/consensus-lean-baseline) (at `79cdddc8`), with their
tests. No statement, proof or milestone of this library depends on them.

## First slice

Milestone `M₁` (FG safety) is about the pure FG: chains, chain
states and the client. Its run-level nodes are in later sections (G0.3, G0.4 (height), G1.4: FGStore; C0.2: FGStore and
Compose/AnyAC; G0.6 is now C0.3: Compose/AnyAC; G1.5: Simulation).

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | SPEC `shared/fg.tex` §Attestations and chain state; parameters | FG parameters, quorum `q = ⌈2n/3⌉`, `K_W = 1` | — | `Consensus.Goldilocks.FG.FGParams`, `Consensus.Goldilocks.FG.FGParams.q` |
| — | SPEC `shared/fg.tex` attestation, chain state, `previous_height_justified` | attestation, FG view of a block, chain state | — | `Consensus.Goldilocks.FG.Att`, `Consensus.Goldilocks.FG.FGBlock`, `Consensus.Goldilocks.FG.ChainState`, `Consensus.Goldilocks.FG.ChainState.previousHeightJustified` |
| — | SPEC `shared/fg.tex` Figure "FG: state transition" (loose BJ gate) | `valid_attestation`, `process_attestation`, `process_height_events`, `state_transition` (without SPEC's `assert B.proposer = proposer(B.slot)`: the proposer is the run law `LocalRun.proposerCredential`, see F.3 below and the C0.5 (b) and Admissibility notes), the chain fold | — | `Consensus.Goldilocks.FG.Att.WellFormed`, `Consensus.Goldilocks.FG.ChainState.validAtt`, `Consensus.Goldilocks.FG.ChainState.processAtt`, `Consensus.Goldilocks.FG.FGParams.heightEvents`, `Consensus.Goldilocks.FG.FGParams.stateTransition`, `Consensus.Goldilocks.FG.FGParams.chainState` |
| — | SPEC `shared/fg.tex` §Validator client (entry-state read, set-valued timeouts, lock-first `height_pair`) | record, `permits`, `finality_pair`, `height_pair`, `create_attestation`, a client run | — | `Consensus.Goldilocks.FG.Record`, `Consensus.Goldilocks.FG.Record.createAtt`, `Consensus.Goldilocks.FG.Record.run` |
| — | SPEC `shared/fg.tex` §Slashing conditions (weakened E1) | E1, E2, slashable | — | `Consensus.Goldilocks.FG.slashable` |
| G1.1 | CLAIMS G1.1 | quorum intersection | `M₁` | `Consensus.Goldilocks.FG.QuorumIntersection` |
| G0.2 | CLAIMS G0.2 (a), (c) part, (d) without the entry blocks, (e) | chain-state invariants | `M₁` | `Consensus.Goldilocks.FG.ChainInvariants` |
| G0.2 | CLAIMS G0.2 (b), (h), (i) | height step, entry constancy | `M₁` | `Consensus.Goldilocks.FG.HeightStep` |
| G0.7 | CLAIMS G0.7 (c) | gated consumption (I7 restated) | `M₁` | `Consensus.Goldilocks.FG.GatedConsumption` |
| G0.8 | CLAIMS G0.8 | finality before the gate | `M₁` | `Consensus.Goldilocks.FG.FinalityBeforeGate` |
| G0.9 | CLAIMS G0.9 | retention | `M₁` | `Consensus.Goldilocks.FG.Retention` |
| G0.10 | CLAIMS G0.10 | aggregation at an entry whose previous height is justified | `M₁` | `Consensus.Goldilocks.FG.Aggregation` |
| G0.5 | CLAIMS G0.5 | client safety | `M₁` | `Consensus.Goldilocks.FG.ClientSafety` |
| G1.3 | CLAIMS G1.3 (G1.2 is its proof's core lemma) | accountable safety, chain level | `M₁` | `Consensus.Goldilocks.FG.AccountableSafety` |
| — | the milestone | all of the above | `M₁` | `Consensus.Goldilocks.FG.FGSafety` |

Not transcribed in `M₁`: G0.2 (f), (g) (quorum witnesses on the chain; used inside the G1.3 proof) and (c)'s
`F ⪯ J ⪯ T_h ⪯ L` with the entry blocks (they need parent links, which `FGBlock` lists leave implicit), G0.7 (a)
(it restates the definition) and (b) (target bits persist while the height is current: not covered, `HeightStep` says nothing of the
target bits; deferred), F.1–F.4 (schedule,
tree, digests, readiness: run-level or generic). Witnesses in `ConsensusLeanTest/Goldilocks/FG/Statements.lean`, labelled by kind there: (a) `conflicting_finalizations`; (b)
`oneValidator_finalizes`, `previousHeightJustified_entry_after_justification`, `gate_keeps_target_quorum`; and the retention limit
witness `window_drops_unfinalized` (the window drops an unfinalized pair).

Simulation obligations recorded for the run-level milestone: the client's input `(h_c, T_c)` is read as `(σe.h,
σe.Th)` of the entry state `σe = Σ.σ[T_c]` (true because the entry block's own state has `Th = T_c`,
`HeightStep`); `h_c = ⊥` (no source) is modelled by omitting the input; `Att.WellFormed` (`h ≥ 1`; a finality pair
has `h_f < h`) is the form that fg.tex §Attestations gives every attestation, which composition §Blocks checks on
the wire for every attestation a block carries, folded into `stateTransition`; `valid_attestation` alone does not
imply it (an attestation that names the chain's own entry with a finality pair at `h_f ≥ h` passes its first
branch), and a block that fails it is refused here where the node drops it before `fg_on_block`, the same outcome
(the run level shows that the handlers' checks give it); the fold has no duplicate-root check (`fg_on_block`), so
roots of a chain need not be distinct at this level; digests map to roots (NoColl).

## Common and Frame (shared base of FGStore and ACBase)

One section per Goldilocks milestone follows (Common/Frame, then FGStore, ACBase, ACSteps, Compose/AnyAC, Persist,
Service, Healing, Regimes, AsChainShape/Simulation/Obligations); a milestone's statements change edits only its own section, so parallel changes do
not collide.

The statements are not a milestone of their
own: `FGStore` and `ACBase` use the underlying Spec mathematics. Their claim aliases and bundles
live in `Lemmas/Common/Claims` and `Lemmas/AC/FrameClaims`, not the protected statement inventory.

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | SPEC `shared/composition.tex` §Blocks | block (parametric in the FG and AC payloads), digest, root check | — | `Consensus.Goldilocks.Block`, `Consensus.Goldilocks.Digest`, `Consensus.Goldilocks.Block.RootOk` |
| — | SPEC `shared/composition.tex` §Blocks (tree, `⪯`, compatible) | ancestry inside a set of blocks; coherent set (F.2, F.3 on a set) | — | `Consensus.Goldilocks.ParentIn`, `Consensus.Goldilocks.Anc`, `Consensus.Goldilocks.Compatible`, `Consensus.Goldilocks.Coherent` |
| — | SPEC `shared/composition.tex` §Model; `shared/fg.tex` `δ_t` | shared parameters (the two delay bounds `Δ` and `Δ_F > 0` are not ordered: two-bound network, `docs/decisions.md` §"Network and delivery"), quorum, public time, `slot(t)` | — | `Consensus.Goldilocks.Params`, `Consensus.Goldilocks.Params.q`, `Consensus.Goldilocks.Params.IsPublic`, `Consensus.Goldilocks.Params.slotOf` |
| — | SPEC `shared/composition.tex` §"The FG frame"; `goldilocks-spec.tex` `viable_ancestor` | frame, viable tree, viable ancestor, rooted tree | — | `Consensus.Goldilocks.Frame`, `Consensus.Goldilocks.Frame.viableTree`, `Consensus.Goldilocks.Frame.IsViableAncestor`, `Consensus.Goldilocks.Frame.viableAncestor`, `Consensus.Goldilocks.Frame.Rooted` |
| G0.4 (frame) | CLAIMS G0.4 (frame) | a well-formed frame | — | `Consensus.Goldilocks.FrameOK` |
| G0.3 (frame) | CLAIMS G0.3 (frame) | a frame step `⊑_B` (Spec), a frame sequence (`Lemmas/AC/FrameClaims`) | — | `Consensus.Goldilocks.FrameStep`, `Consensus.Goldilocks.FrameSeq`, `Consensus.Goldilocks.FrameSeqIn` |
| F.2 | CLAIMS F.2 (tree mathematics) | antisymmetry, ancestors form a chain, deepest common ancestor | Common | `Consensus.Goldilocks.AncAntisymm`, `Consensus.Goldilocks.AncTotal`, `Consensus.Goldilocks.DeepestCommonAncestor` |
| F.3 | CLAIMS F.3 | a collision-free digest determines the block | Common | `Consensus.Goldilocks.DigestDeterminesBlock` |
| — | SPEC `shared/composition.tex` §Model (`slot(t)`) | the slot of a time | Common | `Consensus.Goldilocks.SlotOfSpec` |
| G0.4 (frame) | CLAIMS G0.4 (frame), consequences | viable ancestor exists, is unique, is a candidate itself; viable tree ancestor-closed; tree parent-closed | Frame | `Consensus.Goldilocks.ViableAncestorExists`, `Consensus.Goldilocks.ViableAncestorSelf`, `Consensus.Goldilocks.ViableTreeAncestorClosed`, `Consensus.Goldilocks.FrameParentClosed` |
| G0.3 (frame) | CLAIMS G0.3 (frame), consequences | a step adds exactly `B`; retention; never returns; enters once | Frame | `Consensus.Goldilocks.FrameStepAddsBlock`, `Consensus.Goldilocks.FrameRetention`, `Consensus.Goldilocks.FrameNeverReturns`, `Consensus.Goldilocks.FrameEntersOnce` |
| — | the bundles | all of the above | Common, Frame | `Consensus.Goldilocks.CommonStatements`, `Consensus.Goldilocks.FrameStatements` |

Not transcribed: F.5 (schema), which is Mathlib's `WellFounded.induction`; F.2's "deepest, ties by root order"
(the AC's fork choice defines it where it is used); F.3's "a root determines the whole chain of its block" (a
consequence of `DigestDeterminesBlock` along parent edges, stated where a store needs it). F.3 needs valid roots and
`B.proposer = C.proposer` (the claims state both), because composition.tex
digests `(parent root, slot, attestations, AC payload)` without the proposer (in a run, a block delivered to an honest node has its slot's proposer by the run law
`LocalRun.proposerCredential`; the model's `state_transition` does not assert it, `docs/decisions.md`
§"Goldilocks model choices"); its collision-freedom is about the two blocks' contents, not the whole digest. `Block.input : Nat` is the engine's header input
(`encodeTxs mempool`), which the spec folds into the AC payload (the AC fixes its payload's encoding): it is
digested, compared by F.3 and `NoCollOn`, written by the proposer's tick and read by no handler
(`docs/decisions.md` §"Goldilocks model choices"). `Frame` and composition.tex both carry `F` in the frame
tuple as its sole root. `FrameOK` adds "roots injective on the tree", which
`fg_on_block`'s duplicate-root test gives. The sequence statements of G0.3 (frame) assume that the trees lie in
one coherent set `U` (at a node, the accepted tree): frames alone allow a block that left the tree to come back
under a reused root. Witnesses in `ConsensusLeanTest/Goldilocks/Frame/Statements.lean`,
all kind (a): `frameOK_Φ₀`, `step_Φ₀_Φ₁`, `step_Φ₁_Φ₂`, `seq_hyps`.

## FGStore

Part 1 (`FGStoreLocal`) is
about the FG states that the handlers reach, at one node; parts 2 (G1.4, the core of G1.10) and 3 (G1.6–G1.8,
G1.9 (a)) are over FG traces, their rows stated here. Under growing faults, `Store.Growing.FGStoreTrace` bundles
G1.4 and G1.10 (core) and `Store.Growing.FGStoreService` bundles G1.6–G1.8; G1.9 (a) remains a separate per-call
lemma (`Store.CacheAcceptance`, `Store.cache_acceptance`). The static bundles are retired (owner decision).

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | SPEC `shared/fg.tex` §Attestations (`δ_t`, proposer, genesis) | FG parameters from the shared ones; node block; FG view; genesis | — | `Consensus.Goldilocks.Params.fg`, `Consensus.Goldilocks.NodeBlock`, `Consensus.Goldilocks.Block.fgView`, `Consensus.Goldilocks.Params.genesisBlock` |
| — | SPEC `shared/composition.tex` §State | `Σ` (tree and chain states by root), its tree, ancestry, initial state | — | `Consensus.Goldilocks.Store`, `Consensus.Goldilocks.Store.tree`, `Consensus.Goldilocks.Store.Anc`, `Consensus.Goldilocks.Store.init` |
| — | SPEC `shared/fg.tex` §Finality caches and frame | `is_viable`, `has_viable_descendant`, `fg_to_ac` (sole root `Σ.F`) | — | `Consensus.Goldilocks.Store.IsViable`, `Consensus.Goldilocks.Store.HasViableDescendant`, `Consensus.Goldilocks.Store.toFrame` |
| — | SPEC `shared/fg.tex` Figure "FG: handlers, finality caches and frame" | `fg_on_attestation`, `update_finality`, `fg_on_block`; store steps; reachable states | — | `Consensus.Goldilocks.Store.onAttestation`, `Consensus.Goldilocks.Store.addAtts`, `Consensus.Goldilocks.Store.LexLt`, `Consensus.Goldilocks.Store.updateFinality`, `Consensus.Goldilocks.Store.onBlock`, `Consensus.Goldilocks.Store.Step`, `Consensus.Goldilocks.Store.Reachable` |
| — | SPEC `shared/fg.tex` Figure "FG: handlers, finality caches and frame" | `fg_attest`, `proposal_attestations` | — | `Consensus.Goldilocks.Store.attest`, `Consensus.Goldilocks.Store.OnChain`, `Consensus.Goldilocks.Store.proposalAttestations` |
| G0.1 (store) | CLAIMS G0.1 (store) | `Σ.σ[B]` is the fold over `B`'s chain | FGStore | `Consensus.Goldilocks.Store.LinkedFromGenesis`, `Consensus.Goldilocks.Store.ChainStateOfChain` |
| F.2 | CLAIMS F.2 (at the store) | the accepted tree is coherent and rooted at genesis; it only grows | FGStore | `Consensus.Goldilocks.Store.AcceptedTree`, `Consensus.Goldilocks.Store.TreeGrows` |
| G0.3 | CLAIMS G0.3 | cache invariants | FGStore | `Consensus.Goldilocks.Store.CacheInvariants` |
| C0.2 | CLAIMS C0.2 (the `Σ` half) | the finalized tip moves only to descendants; not certified on its own: it follows from `AcceptIsFrameStep` and `TreeGrows`, and the definition is in `Lemmas/FGStore/Frame` | FGStore | `Consensus.Goldilocks.Store.FinalizedMonotone` |
| G0.3 (frame) | CLAIMS G0.3 (frame) | an acceptance is a frame step | FGStore | `Consensus.Goldilocks.Store.AcceptIsFrameStep` |
| G0.4 (height) | CLAIMS G0.4 (height) | `fg_to_ac(Σ)` is well formed | FGStore | `Consensus.Goldilocks.Store.FrameRealization` |
| G0.2 (c), (h) | CLAIMS G0.2 (c), (h) at the store; the `M₁` refinement obligation on `(h_c, T_c)` | the entry, finalized and justified roots of `σ[B]` name accepted ancestors; the entry state has `B`'s height and entry | FGStore | `Consensus.Goldilocks.Store.EntryStateOfSource` |
| — | the bundle | all of the above | FGStore | `Consensus.Goldilocks.Store.FGStoreLocalAt`, `Consensus.Goldilocks.Store.FGStoreLocal` |
| — | CLAIMS C0.4, C0.5 (c) | FG state with the record; the execution law of an FG call; an FG trace; the FG trace contract (initial state, execution, trees in `U`, time order, signing at public times, own proposal first and from the pool, attest before receipts, unforgeability) | — | `Consensus.Goldilocks.FGState`, `Consensus.Goldilocks.FGLabel.Step`, `Consensus.Goldilocks.FGLabel.processed`, `Consensus.Goldilocks.FGTrace`, `Consensus.Goldilocks.FGTrace.SignAt`, `Consensus.Goldilocks.FGTrace.AcceptAt`, `Consensus.Goldilocks.FGTrace.ProcessAt`, `Consensus.Goldilocks.FGLocalRun` |
| G1.4 | CLAIMS G1.4 | finalized safety over FG traces | FGStore (part 2) | `Consensus.Goldilocks.Store.FinalizedSafety` |
| G1.10 | CLAIMS G1.10 (the core, with the own proposal) | quorum-free entries | FGStore (part 2) | `Consensus.Goldilocks.Store.namers`, `Consensus.Goldilocks.Store.QuorumFreeEntries` |
| — | the part-2 bundle, under growing faults (the static bundle is retired, owner decision) | the above, at one and at every parameter set | FGStore (part 2) | `Consensus.Goldilocks.Store.Growing.FGStoreTraceAt`, `Consensus.Goldilocks.Store.Growing.FGStoreTrace` |
| — | CLAIMS §"L1: components / Finality gadget" (notation: entry, window, `D`) | an entry block; an honest proposal (P5's inclusion rule, **weaker than CLAIMS**: only the pooled attestations for the parent's current entry, target or timeout, not every one valid against the parent's state; docs/decisions.md "Final liveness"); the good window `GW(E, a, k_F)` (P1–P6; P7 is `FGLocalRun`); a block that justifies an entry without leaving its height first | FGStore (part 3) | `Consensus.Goldilocks.Store.IsEntry`, `Consensus.Goldilocks.Store.HonestProposal`, `Consensus.Goldilocks.Store.GoodWindow`, `Consensus.Goldilocks.Store.JustifiesEntry` |
| G1.6 | CLAIMS G1.6 (theorem A) | entry whose previous height is justified | FGStore (part 3) | `Consensus.Goldilocks.Store.PreviousHeightJustifiedEntry` |
| G1.7 | CLAIMS G1.7 (theorem B) | entry whose previous height is not justified, two windows | FGStore (part 3) | `Consensus.Goldilocks.Store.PreviousHeightNotJustifiedEntry` |
| G1.8 | CLAIMS G1.8 (corollary C) | (a) crossing bound; (b) coverage after failed entries, by slot `T.slot + D₀ + D₁` (stronger than CLAIMS: `T₁` is any ancestor of `T`, not an entry strictly below it, and without the premise that the entries after `T₁` cross by timeout; the proof uses neither) | FGStore (part 3) | `Consensus.Goldilocks.Store.Crossing`, `Consensus.Goldilocks.Store.Coverage` |
| G1.9 (a) | CLAIMS G1.9 (a) | cache acceptance per `update_finality` call | FGStore (part 3) | `Consensus.Goldilocks.Store.afterJustification`, `Consensus.Goldilocks.Store.CacheAcceptance` |
| — | the part-3 bundle, under growing faults: G1.6–G1.8 (G1.9 (a) remains a separate per-call lemma, `Store.cache_acceptance`; the static bundle is retired, owner decision) | G1.6–G1.8, at one and at every parameter set | FGStore (part 3) | `Consensus.Goldilocks.Store.Growing.FGStoreServiceAt`, `Consensus.Goldilocks.Store.Growing.FGStoreService` |

Modelling notes: `Σ.T` and `Σ.σ` are kept by root (the store's duplicate test is by root, so a held root names one
block); genesis takes an AC payload `acp₀` (never read). Restart keeps `Σ`, so it is no store step. Not yet
stated: G0.3's "a block that leaves `Φ.tree` never returns" (it is `FrameNeverReturns` along the frames of
`AcceptIsFrameStep`, with `U` the union of the trees, by `AcceptedTree`, `TreeGrows` and `FrameRealization`);
G0.1 (store)'s "does not depend on the node, the arrival order or the time" (it follows from `ChainStateOfChain`
under NoColl in F.3's form, and is stated with part 2, where two stores meet); G1.9 (b) (stated under growing faults as `Healing.Growing.CacheAcceptance`, Healing, at every acceptance by a node honest at its cut; the static HR.5 is retired); G1.10's C1.1 scope (a)–(c) (Compose), and `Sync` over FG traces (with the statements that need it).
Witnesses in `ConsensusLeanTest/Goldilocks/FGStore/Statements.lean`, kind (a): `init_reachable`, `accepts_b₁`, `idle_localRun`, `relay_localRun`.

## ACBase

SPEC: §"Available chain: Goldilocks". Milestone `ACBase` covers the AC module's L0 nodes:
the AC interface over frames, reachable AC states, the AC trace contract with `Sync_AC` and `Carry`, the
Goldilocks AC, and F.1, A0.1–A0.9. The A1 step lemmas are `ACSteps`.

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | `Spec/Trace` | the component trace carrier: cuts, events, positions, labels, structural stuttering, awake | — | `Consensus.Goldilocks.Trace`, `Consensus.Goldilocks.Trace.state`, `Consensus.Goldilocks.Trace.CallAt` |
| — | SPEC `shared/composition.tex` §"The available chain" | the AC interface (nine functions, executable), duty heads, emissions with their read point, calls | — | `Consensus.Goldilocks.ACInterface`, `Consensus.Goldilocks.DutyHead`, `Consensus.Goldilocks.Emission`, `Consensus.Goldilocks.ACInterface.Call`, `Consensus.Goldilocks.ACInterface.step` |
| C0.5 (a), (b); CLAIMS §"How to read the DAG" | reachability: the frame law, the input contract, one coherent set | initial frame, call law, reachable states | — | `Consensus.Goldilocks.ACInterface.InitialFrame`, `Consensus.Goldilocks.ACInterface.FrameIn`, `Consensus.Goldilocks.ACInterface.CallOK`, `Consensus.Goldilocks.ACInterface.CallStep`, `Consensus.Goldilocks.ACInterface.ReachableAt` |
| A0.6, A0.9 | SPEC `shared/composition.tex` requirements 1–3 and 5 | the interface requirements over reachable states | — | `Consensus.Goldilocks.ACInterface.HeadOK`, `Consensus.Goldilocks.ACInterface.AtReachable`, `Consensus.Goldilocks.ACInterface.ReqHeads`, `Consensus.Goldilocks.ACInterface.ReqSource`, `Consensus.Goldilocks.ACInterface.ReqOutputs`, `Consensus.Goldilocks.ACInterface.ReqPayload`, `Consensus.Goldilocks.ACInterface.Requirements` |
| C0.5 (a), (b); CLAIMS §Runs | the AC trace | labels (call, frame, emissions), the trace contract | — | `Consensus.Goldilocks.ACLabel`, `Consensus.Goldilocks.ACTrace`, `Consensus.Goldilocks.ACLocalRun` |
| — | CLAIMS §Premises `Sync[a,b]` (with acceptance relay) | `Sync` over an AC trace, wake-adjusted deadlines | — | `Consensus.Goldilocks.SyncAC`, `Consensus.Goldilocks.ACTrace.deadline`, `Consensus.Goldilocks.ACTrace.lastWake` |
| — | SPEC §"Schedule", §"State" | AC parameters (the lock window `k ≥ 2`, the fast-lock increment `c ≥ 2`, no `c ≤ k`), `t_s = 4Δs`, votes, payload, locks (block, slot, fast bit and the expiry fixed at the write), state, initial state, joined | — | `Consensus.Goldilocks.AC.ACParams`, `Consensus.Goldilocks.AC.ACParams.c`, `Consensus.Goldilocks.AC.ACParams.ts`, `Consensus.Goldilocks.AC.Vote`, `Consensus.Goldilocks.AC.Payload`, `Consensus.Goldilocks.AC.Lock`, `Consensus.Goldilocks.AC.ETime`, `Consensus.Goldilocks.AC.ACState`, `Consensus.Goldilocks.AC.ACState.initial`, `Consensus.Goldilocks.AC.joined` |
| — | SPEC §"Votes and views" | blocks by root, deepest (ties by root order), payload check, admission, resolution, views, merged view, counting, voter block tree, vote domain (SPEC's full-tree fallback, `docs/decisions.md` §"Goldilocks model choices": the voter block tree, or the whole tree when it has no viable block) | — | `Consensus.Goldilocks.AC.InTree`, `Consensus.Goldilocks.AC.lookup`, `Consensus.Goldilocks.AC.deepest`, `Consensus.Goldilocks.AC.validPayload`, `Consensus.Goldilocks.AC.admitVote`, `Consensus.Goldilocks.AC.resolutionTime`, `Consensus.Goldilocks.AC.voteView`, `Consensus.Goldilocks.AC.latestView`, `Consensus.Goldilocks.AC.mergedVoteView`, `Consensus.Goldilocks.AC.equivocators`, `Consensus.Goldilocks.AC.supporters`, `Consensus.Goldilocks.AC.voterBlockTree`, `Consensus.Goldilocks.AC.voteDomain` |
| — | SPEC §"Locks" | live locks (a lock is live at `t` while `slot(t) ≤ l.expiry`; every write sets an expiry between its slot `+ 2` and its slot `+ k`, so no written lock lives longer than `k` slots); the fast-lock expiry (`fastExpiry`: the latest expiry `E` of the live fast locks of earlier slots `l.slot < s` plus `c`, at least `s + 2`, at most `s + k`; `min(s + k, s + c)` when no live fast lock of an earlier slot remains; `E` is the node's local fast-lock history, not branch support: a lock moved back or unlocked to `Φ.F`, or on genesis or a common prefix, still counts); anchor, veto, add_locks, opponents, unlock (moving a lock back keeps its slot, fast bit and expiry) | — | `Consensus.Goldilocks.AC.Lock.LiveAt`, `Consensus.Goldilocks.AC.fastExpiry`, `Consensus.Goldilocks.AC.liveLocks`, `Consensus.Goldilocks.AC.getAnchor`, `Consensus.Goldilocks.AC.conflictsWithLock`, `Consensus.Goldilocks.AC.addLocks`, `Consensus.Goldilocks.AC.opponents`, `Consensus.Goldilocks.AC.unlock` |
| — | SPEC §"Fork choice", §"Confirmation" | score, eligibility, walk, head; the update (a veto stops only the record: over the blocks of the result's path that conflict with no live lock, a fast lock with `fastExpiry` on the deepest one that passes the fast test and, independently, a slow lock of expiry `s + k` on the deepest one that the `k − 1` previous saved results extend, each written when it exists), the optimistic confirmation (a fast lock with `fastExpiry`), the confirmed tip | — | `Consensus.Goldilocks.AC.headScore`, `Consensus.Goldilocks.AC.ghost`, `Consensus.Goldilocks.AC.getHead`, `Consensus.Goldilocks.AC.acHead`, `Consensus.Goldilocks.AC.updateConfirmation`, `Consensus.Goldilocks.AC.optimisticConfirmation`, `Consensus.Goldilocks.AC.acConfirmed` |
| — | SPEC §"Node actions", §"Joining and restart" | the vote (its head walks the vote domain, with SPEC's full-tree fallback, `docs/decisions.md` §"Goldilocks model choices"), the handlers, the proposal, the FG update, the restart; the Goldilocks AC | — | `Consensus.Goldilocks.AC.tryVote`, `Consensus.Goldilocks.AC.acOnMessage`, `Consensus.Goldilocks.AC.acOnBlock`, `Consensus.Goldilocks.AC.acOnTick`, `Consensus.Goldilocks.AC.acProposal`, `Consensus.Goldilocks.AC.acToFG`, `Consensus.Goldilocks.AC.acRestart`, `Consensus.Goldilocks.AC.goldilocksAC` |
| — | not in SPEC (its committee of every slot is `V`); `docs/decisions.md` §"Committee modelling" | the public committee size, the denominator of the fast, optimistic and unlock thresholds (`n` at the population binding); the own vote permission of each slot, installed at `init` and kept by the restart (`true` everywhere at the population binding; `tryVote` admits, emits and optimistically checks its own vote only when it holds, and records `votedSlot` either way) | — | `Consensus.Goldilocks.AC.ACParams.committeeSize`, `Consensus.Goldilocks.AC.ACState.mayVote` |
| — | CLAIMS `Carry` (before A1.1), `h_t` (§Runs), §Premises fault bound | over AC traces | — | `Consensus.Goldilocks.AC.GTrace`, `Consensus.Goldilocks.AC.CarryAt`, `Consensus.Goldilocks.AC.Carry`, `Consensus.Goldilocks.AC.JoinedAt`, `Consensus.Goldilocks.AC.FaultBound` |
| F.1 | CLAIMS F.1 (a), (b), (c) | slot arithmetic; lock expiry (the live locks are constant within a slot, since a lock is live while `slot(t) ≤ l.expiry`); joining | `ACBase` | `Consensus.Goldilocks.AC.SlotArithmetic`, `Consensus.Goldilocks.AC.LockExpiry`, `Consensus.Goldilocks.AC.JoinedFrom`, `Consensus.Goldilocks.AC.JoinedAwake` |
| A0.1 | CLAIMS A0.1 | pool capacity, admission slots, stamps, a block adds no vote but the node's own (its declared head votes are never admitted), stamps along parent edges. The block clause replaces the earlier carried-votes statement (a block vote absent from the pool after `ac_on_block` makes its validator an equivocator); it does not imply it and identifies no emitted head. **Stronger than CLAIMS**: admission slots holds for every call from every state and frame, and the block statement for every `ac_on_block` from every state and frame; CLAIMS states both for lawful calls from reachable states | `ACBase` | `Consensus.Goldilocks.AC.PoolCap`, `Consensus.Goldilocks.AC.AdmissionSlots`, `Consensus.Goldilocks.AC.StampStable`, `Consensus.Goldilocks.AC.BlockAddsOnlyOwnVote`, `Consensus.Goldilocks.AC.StampParent` |
| A0.2 | CLAIMS A0.2 | resolution is stable; support heads in the tree, opponents of `Φ.F` | `ACBase` | `Consensus.Goldilocks.AC.ResolutionStable`, `Consensus.Goldilocks.AC.SupportInTree` |
| A0.3 | CLAIMS A0.3 | supporters, opponents, majority chain, optimistic chain, merged-view opponents (reading: the claim's "slot-`(s+1)` voter" is a reachable state whose last call is in slot `σ + 1`; a declared head vote counts in the merged view only when the pool holds it or two distinct votes of its validator, so the statement has no acceptance-time premise) | `ACBase` | `Consensus.Goldilocks.AC.SupportersAntitone`, `Consensus.Goldilocks.AC.OpponentsMonotone`, `Consensus.Goldilocks.AC.MajorityChain`, `Consensus.Goldilocks.AC.OptimisticChain`, `Consensus.Goldilocks.AC.MergedOpponents` |
| A0.4 | CLAIMS A0.4 (a)–(f) | live locks on one chain and viable; locks move back; unlock idempotent; no fallback; FG candidates. **Stronger than CLAIMS**: (a), (b) and (f) hold at a reachable state at every time `t`, also before the state's last call `t₀` (CLAIMS' "at every time" reads the node's state at `t`, so `t₀ ≤ t`, the earlier Lean form; the proofs never used it) | `ACBase` | `Consensus.Goldilocks.AC.LiveLocksChain`, `Consensus.Goldilocks.AC.MovesBack`, `Consensus.Goldilocks.AC.LocksMoveBack`, `Consensus.Goldilocks.AC.UnlockIdempotent`, `Consensus.Goldilocks.AC.UnlockNoFallback`, `Consensus.Goldilocks.AC.CandidatesChain` |
| A0.5 | CLAIMS A0.5 | lock to tip. **Stronger than CLAIMS**: at a reachable state at every time `t`, also before the state's last call `t₀` (the unused `t₀ ≤ t` is dropped) | `ACBase` | `Consensus.Goldilocks.AC.LockToTip` |
| A0.6 | CLAIMS A0.6 | requirements 1–3 for the AC | `ACBase` | `Consensus.Goldilocks.AC.InterfaceRequirements` |
| A0.7 | CLAIMS A0.7 | the restart state (locks, `latest_confirmed` and `mayVote` kept; pools empty); a joined node erased no recent vote | `ACBase` | `Consensus.Goldilocks.AC.RestartState`, `Consensus.Goldilocks.AC.JoinedKeepsVotes` |
| A0.8 | CLAIMS A0.8 | one vote per slot, across restarts | `ACBase` | `Consensus.Goldilocks.AC.OneVotePerSlot` |
| A0.9 | CLAIMS A0.9 | requirement 5 for the AC | `ACBase` | `Consensus.Goldilocks.AC.ProposalPayloadValid` |
| — | not a claims node | the AC trace contract gives reachable states | `ACBase` | `Consensus.Goldilocks.LocalRunReachable` |
| — | the milestone | all of the above, at one and at every AC parameter set | `ACBase` | `Consensus.Goldilocks.AC.ACBaseAt`, `Consensus.Goldilocks.AC.ACBase` |

Modelling choices:

- **Signatures** are not modelled, as for the FG's attestations. The signer of a vote is its `val`,
  unforgeability is a run premise, and the payload check keeps only the slot clause and the support clause (A0.9's
  "valid seat signature" has no Lean counterpart). Committees enter the AC only as the public size
  `committeeSize` of its thresholds and the own permission `mayVote`; at the population binding every committee
  is `V`, as in SPEC.
- **Blocks by name.** The AC holds roots. "`H ∈ Φ.tree`" means the tree holds a block with that root.
- **Time.** Stamps live on `WithBot (WithTop Time)`, with `timestamp[genesis] = −∞`. A vote or block the AC never
  accepted reads `+∞`, which no rule reads at a reachable state.
- **"Deepest, ties by root order"** is defined in `AC` over the depth inside the frame tree, and the smaller root
  wins a tie; the same rule breaks the walk's score ties.
- **The walk** is bounded by the size of the frame tree (`FrameOK.finite`).
- **The restart** stamps every non-genesis root in the frame with its restart time, keeps genesis
  at `⊥` and roots outside the frame at `⊤`, and emits nothing. No replay order is a parameter.
  A restart keeps the locks, `latest_confirmed` and the vote permission `mayVote`; the pools are empty after it.
- **The own vote's re-entrant `try_vote`** is not unfolded: it returns at once because `voted_slot = s` is written
  first.
- **Placement.** The generic interface cannot name votes or joining, so `Carry`, `h_t` and the fault bound are in
  `Spec/AC/Premises`, not `Spec/AC/Trace`.
- **`Sync` over the AC trace**:
  - An honest node forwards an AC message when its AC admits it. A block's declared head votes are not admitted
    and not forwarded. A refused receipt is not forwarded.
  - So the message clause triggers on every honest send or admission in `[a, b]` (`ACInterface.holdsMsg`; for the
    AC, the vote is in its pool after the call and was not before). The restart's replay is excluded, because it
    re-processes blocks already accepted, admits no vote and sends nothing (A0.7).
  - The message must be processed at a time in `[τ, deadline)`. A processing before `τ` does not count.
  - The earlier "first receives … processed before" wording has counterexamples.
- **Reachability.** It starts at time `0`, with genesis as the slot-0 block with no parent and the AC's genesis
  payload (`InitialFrame`; for the AC, two empty lists).
- **Unforgeability.** The AC trace contract does not carry it; ACSteps adds it as a premise over AC traces, for
  A1.1, A1.8 and the honest non-equivocation that A1.2 and A1.3 use.
- **Proposal requirements** (`ReqHeads`' first clause, `ReqPayload`) are stated at slot starts,
  where the node calls `ac_proposal`. The other requirements hold at every later time.

Witnesses in `ConsensusLeanTest/Goldilocks/AC/Base.lean`, all of kind (a): `initial_reachable`, `proposal_at_slot_one` and
`localRun_one_tick`. The same file writes A1.3 per vote (a test of the AC trace contract,
not a milestone statement) as `CaseOneA13`: the premises of `NextTransfer`, over `ACLocalRun` instead of `ACRun` (no
`HonestObjects`).

## ACSteps

Milestone `AC.Growing.ACSteps` covers the AC module's L1 step lemmas over AC traces of the AC,
with honesty read at each event and counts charged at their consuming cuts. At a constant honest
set these specialize to the fixed-set rows; there is no separate static milestone:
A1.1, A1.2, A1.3, A1.4, A1.5 and A1.8. A1.2–A1.4 and A1.8 are per vote. A1.9 (per `ac_to_fg` call)
is retired as a milestone; only the source-case lemmas remain, not a joined stored-block theorem. A1.6 and
A1.7 are run-level (Service, retired as milestone statements).

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | SPEC §"Confirmation" (named parts of the update and the optimistic check) | the update's path, fast test, fast selection (the raw test, unfiltered; the update's fast lock is the deepest fast block of the unvetoed part of the path) and counted votes; the optimistic selection; the block receipt | — | `Consensus.Goldilocks.AC.confirmationPath`, `Consensus.Goldilocks.AC.FastTest`, `Consensus.Goldilocks.AC.fastSelect`, `Consensus.Goldilocks.AC.fastCounted`, `Consensus.Goldilocks.AC.optimisticSelect`, `Consensus.Goldilocks.AC.blockReceipt` |
| — | CLAIMS §"L1 / Available chain" (events of the step lemmas) | votes and their viability; updates, results, fast lock writes of either origin with counted votes; `ac_to_fg` returns; proposals | — | `Consensus.Goldilocks.AC.VoteExtends`, `Consensus.Goldilocks.AC.CastAt`, `Consensus.Goldilocks.AC.ViableAtVote`, `Consensus.Goldilocks.AC.EarlierVotesExtend`, `Consensus.Goldilocks.AC.UpdateAt`, `Consensus.Goldilocks.AC.ResultAt`, `Consensus.Goldilocks.AC.FastUpdateAt`, `Consensus.Goldilocks.AC.OptimisticPoint`, `Consensus.Goldilocks.AC.OptimisticLockAt`, `Consensus.Goldilocks.AC.FastLockAt`, `Consensus.Goldilocks.AC.ToFGAt`, `Consensus.Goldilocks.AC.ProposalAt` |
| — | CLAIMS §Runs (unforgeable signatures); FG acceptance (slot proposer) | honest objects over an AC trace (pool and received votes of honest validators were emitted; no fact about a block's declared head votes, which are not signed); the bundle with the trace contract | — | `Consensus.Goldilocks.AC.HonestObjects`, `Consensus.Goldilocks.AC.ACRun` |
| — | not a claims node (slot committees; `docs/decisions.md` §"Committee modelling") | a slot dictionary and its full form; over an AC trace, P (honest pools and optimistic-check states hold only signatures of the slot's committee), T (the merged-view votes of honest votes, counted declared head votes included, are by members of their slot's committee: membership only, not that a declared head was signed) and CS (fewer faulty members of the slot's committee than honest, awake and joined ones), with P and T under growing faults | — | `Consensus.Goldilocks.AC.CommitteeDict`, `Consensus.Goldilocks.AC.CommitteeDict.full`, `Consensus.Goldilocks.AC.CommitteeP`, `Consensus.Goldilocks.AC.CommitteeT`, `Consensus.Goldilocks.AC.FaultBoundK`, `Consensus.Goldilocks.AC.CommitteePAt`, `Consensus.Goldilocks.AC.CommitteeTAt` |
| A1.1 | CLAIMS A1.1 | opponents inclusion; early head = proposal; deadline agreement; proposer honest through the vote | `ACSteps` (growing) | `Consensus.Goldilocks.AC.Growing.ProposerVotersAgree` |
| A1.2 | CLAIMS A1.2 | first transfer, per vote | `ACSteps` (growing) | `Consensus.Goldilocks.AC.Growing.FirstTransfer` |
| A1.3 | CLAIMS A1.3 | next transfer, per vote. **Stronger than CLAIMS**: no `Sync[t_m, τ]` premise | `ACSteps` (growing) | `Consensus.Goldilocks.AC.Growing.NextTransfer` |
| A1.4 | CLAIMS A1.4 (a), (b) | optimistic is fast: the transfer (per vote), the next update. **Stronger than CLAIMS**: (a) has no `Sync` premise; (b) assumes neither the optimistic confirmation nor `Sync`: in their place only fewer than half of `K(s+1)` are faulty at `z`'s update cut (`f < n/2` at the population binding), and every slot-`(s+1)` vote cast while honest extends `B` (the premises about the updating node `z` are kept) | `ACSteps` (growing) | `Consensus.Goldilocks.AC.Growing.OptimisticTransfer`, `Consensus.Goldilocks.AC.Growing.OptimisticNextUpdate` |
| A1.5 | CLAIMS A1.5 | source age. **Stronger than CLAIMS** in form: over every AC trace with the local contract `Growing.ACLocalRun`, without honest-object facts (signature provenance, slot proposer). With deep sources on (`deepDepth = some D`) the returned block may instead, when there is no fast-lock candidate, be a deep candidate under the call's deep anchor, accepted by `t_{slot(t)−D}`, without requiring a post-τ fast-lock write (deep FG sources, decisions) | `ACSteps` (growing) | `Consensus.Goldilocks.AC.Growing.SourceAge` |
| A1.8 | CLAIMS A1.8 | result transfer, per vote | `ACSteps` (growing) | `Consensus.Goldilocks.AC.Growing.ResultTransfer` |
| A1.9 | CLAIMS A1.9 | **retired** as a milestone statement: source compatibility after the cut is no field of `ACSteps`. Its source cases remain lemmas (`Lemmas/AC/Steps/Compatible/{Same,Later,Unlocked}`); the joined stored-block form is not stated | `ACSteps` | — |
| — | the milestone | all of the above, at one and at every AC parameter set | `ACSteps` (growing) | `Consensus.Goldilocks.AC.Growing.ACStepsAt`, `Consensus.Goldilocks.AC.Growing.ACSteps` |

Modelling choices:

- **Unforgeability and FG acceptance** are premises over the AC trace (`HonestObjects`). Honest votes held by an honest node, in its pools or carried by its frame's blocks, were emitted earlier
  by their validator's node. Every frame block has its slot's proposer. An honest proposer has at most one block per
  slot. `Spec/Run` discharges them through the projection.
- **Committees.** A1.2–A1.4 count over a slot dictionary `K` of `committeeSize` members per slot whose
  members cast the votes the honest nodes hold and are the validators their merged views count (`CommitteePAt`,
  `CommitteeTAt` for the growing rows; T states membership only), with the fault bounds charged to the
  slot committees (`FaultBoundK`, `2·|K s ∖ H| < committeeSize`). At the full dictionary with `committeeSize = n`
  these are the population facts (`FaultBound`, `2f < n`).
- **Events inside a call** are named through the AC's own functions:
  - the update's fast selection, with the votes it counts, at the tick of `t_s + 6Δ`;
  - the optimistic check at its receipt states and after each own vote's admission (`OptimisticPoint`).
  "Writes a fast lock on `B`" means the update's fast write selects `B` (`FastUpdateAt`: the deepest block of the
  result's path that conflicts with no live lock and passes the fast test, vetoed or not), or the optimistic check
  selects it. The stored lock can be moved back, as the claims note.
- **Scope of the fast-lock statements** (graded fast locks, `docs/decisions.md` §"Goldilocks model choices"): since a veto stops only
  the record, `FastUpdateAt` and `FastLockAt` also cover the fast locks that vetoed updates write. A1.2
  (`FirstTransfer`), A1.5 (`SourceAge`) and A1.9
  keep their text and now also cover those locks; their arguments read the counted votes
  and `Carry`, not the record. A1.4 (b) (`OptimisticNextUpdate`) still names the raw `fastSelect` (the test).
- **The A1.5 conclusion** "is the block of a fast lock written after `τ`" reads: at or below the block of a fast
  lock of a slot `s'` with `slot(t) ≤ s' + 2` that the node wrote at a cut after `τ` (a lock moves only back).
- **A1.9** follows the claims. The calling node `x` either (i) cast its
  slot-`(s+1)` vote before the call, with `Φ.F` compatible with `B` at that vote's call (its unlocking),
  or (ii) restarted after `t_s`. C1.1 discharges the disjunction by C0.4.
- **A1.2** follows the claims' text without a writer-pool hypothesis. That condition (A1.8 (d)) follows from
  `Sync`: a declared head vote counts at the voter only when its pool holds the vote or two distinct votes of
  its validator, and every vote a node admits is forwarded.

Witness in `ConsensusLeanTest/Goldilocks/AC/Base.lean`, kind (a): `acRun_one_tick` (the hypothesis `ACRun` is
satisfiable).

## Compose/AnyAC

SPEC: `shared/composition.tex` (§"State", §"Node", Figure "Node: handlers and duties"). Milestone `Compose/AnyAC`
covers the node parametric in the AC (`Spec/Node`) and the composition nodes C0.1–C0.5 stated at one node for **any**
AC meeting requirements 1–3 and 5 (`ACInterface.Requirements`); no AC, no run, no engine. The AC-only interface
consequences are stronger than that bundled premise: tips need only requirement 3 (`ReqOutputs`), proposal
parents and duty heads only requirement 1 (`ReqHeads`), and sources only requirement 2 (`ReqSource`).
The run-level composition (C1.1, Service, Healing, Regimes) is over `Spec/Run`, later.

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | SPEC `shared/composition.tex` §State | the node state `(Σ, 𝒜, Λ)` for an AC whose blocks carry attestation lists; its initial state; the frame `fg_to_ac(Σ)` | — | `Consensus.Goldilocks.NodeAC`, `Consensus.Goldilocks.NodeState`, `Consensus.Goldilocks.Node.init`, `Consensus.Goldilocks.Node.frame` |
| — | CLAIMS C0.5 | the cuts: an FG call with its observations (`FGLabel`, in `Spec/FG/Store/Label` so that FG traces share it), an AC call with its `ACLabel`; the AC calls with the frame recomputed | — | `Consensus.Goldilocks.FGLabel`, `Consensus.Goldilocks.Cut`, `Consensus.Goldilocks.Node.acCall`, `Consensus.Goldilocks.Node.acProposal`, `Consensus.Goldilocks.Node.acToFG` |
| — | SPEC `shared/composition.tex` Figure "Node: handlers and duties" | the handlers: `on_block`, `on_ac_message`, `on_attestation`, a restart, `propose_block` (the block it makes), `attest` | — | `Consensus.Goldilocks.Node.onBlock`, `Consensus.Goldilocks.Node.onMessage`, `Consensus.Goldilocks.Node.onAttestation`, `Consensus.Goldilocks.Node.restart`, `Consensus.Goldilocks.Node.mkBlock`, `Consensus.Goldilocks.Node.proposeBlock`, `Consensus.Goldilocks.Node.attest` |
| C0.4 | SPEC §Node (`on_tick`); CLAIMS C0.4 | the tick steps as data, their order, the proposer test, one step, the fold, `on_tick` | — | `Consensus.Goldilocks.Node.TickStep`, `Consensus.Goldilocks.Node.tickSteps`, `Consensus.Goldilocks.Node.Proposes`, `Consensus.Goldilocks.Node.tickStep`, `Consensus.Goldilocks.Node.runSteps`, `Consensus.Goldilocks.Node.onTick` |
| — | SPEC §Model, §Node, §Blocks (wire checks) | top-level events and their handler; the wire checks of a delivery | — | `Consensus.Goldilocks.Node.Event`, `Consensus.Goldilocks.Node.exec`, `Consensus.Goldilocks.Node.WireOK` |
| C0.4 | SPEC §Model, §Node (restart, tick, then the objects of a time) | the phase of a node in a time; configurations; when an event may run; one event; reachable configurations | — | `Consensus.Goldilocks.Node.Phase`, `Consensus.Goldilocks.Node.Phase.at`, `Consensus.Goldilocks.Node.Config`, `Consensus.Goldilocks.Node.Config.init`, `Consensus.Goldilocks.Node.EventOK`, `Consensus.Goldilocks.Node.Event.phaseAfter`, `Consensus.Goldilocks.Node.Step`, `Consensus.Goldilocks.Node.Reaches`, `Consensus.Goldilocks.Node.Reachable` |
| C0.5 | CLAIMS C0.5 | the law of one cut; a chain of cuts | — | `Consensus.Goldilocks.Node.CutStep`, `Consensus.Goldilocks.Node.CutChain` |
| A0.6, A0.9 | CLAIMS A0.6, A0.9 (consequences); C0.1 at the AC; C0.5 (c) | stronger than assuming requirements 1–3 and 5: tips are nested from `ReqOutputs` alone; the proposal parent and every duty head are held and extend `Φ.F` from `ReqHeads` alone; the source is held and extends `Φ.F` from `ReqSource` alone | Compose/AnyAC | `Consensus.Goldilocks.Compose.TipsNested`, `Consensus.Goldilocks.Compose.ProposalParentHeld`, `Consensus.Goldilocks.Compose.SourceHeld`, `Consensus.Goldilocks.Compose.DutyHeadsHeld`, `Consensus.Goldilocks.Compose.InterfaceStatements`, `Consensus.Goldilocks.Compose.ComposeInterfaceStatements` |
| C0.1 | CLAIMS C0.1 | three tips on one chain at the node: `TipsNested` (Compose/Interface) at the node's reachable AC states (`ACStatesReachable`) inside the accepted tree (`Store.AcceptedTree`); no separate statement | Compose/AnyAC | `Consensus.Goldilocks.Compose.TipsNested`, `Consensus.Goldilocks.Compose.ACStatesReachable` |
| C0.2 | CLAIMS C0.2 (both halves) | finalized monotone along reachable configurations, across restarts; a restart keeps `Σ` and `Λ` | Compose/AnyAC | `Consensus.Goldilocks.Compose.FinalizedMonotone`, `Consensus.Goldilocks.Compose.RestartKeepsFG` |
| C0.3 | CLAIMS C0.3 | honest blocks are accepted (with `NoColl` on the tree with the block) | Compose/AnyAC | `Consensus.Goldilocks.Compose.NoCollOn`, `Consensus.Goldilocks.Compose.HonestBlockAccepted` |
| C0.4 | CLAIMS C0.4 | the shape of a tick's cuts | Compose/AnyAC | `Consensus.Goldilocks.Compose.ProposalCuts`, `Consensus.Goldilocks.Compose.UpdateCuts`, `Consensus.Goldilocks.Compose.TickShape`, `Consensus.Goldilocks.Compose.TickOrder` |
| C0.5 (b) | CLAIMS C0.5 (b) | the AC sees only blocks the FG accepted: an `ac_on_block(B)` cut comes right after the FG cut accepting `B`, `B` is not of a future slot, its root is new, its full parent is held, it extends `Σ.F` and `state_transition` passes from the parent's state | Compose/AnyAC | `Consensus.Goldilocks.Compose.ACSeesAcceptedBlocks` |
| C0.5 | CLAIMS C0.5 (a), (b), (c) | every handler's cuts obey the cut law; the AC's states are reachable AC states inside the accepted tree; the FG's states are reachable; the record is a client run; the sources are held; attestations signed only in ticks | Compose/AnyAC | `Consensus.Goldilocks.Compose.ExecIsCutChain`, `Consensus.Goldilocks.Compose.ACStatesReachable`, `Consensus.Goldilocks.Compose.FGStatesReachable`, `Consensus.Goldilocks.Compose.RecordIsClientRun`, `Consensus.Goldilocks.Compose.SourcesHeld`, `Consensus.Goldilocks.Compose.SignedOnlyInTicks` |
| — | the bundles | all of the above | Compose/AnyAC | `Consensus.Goldilocks.Compose.NodeStatements`, `Consensus.Goldilocks.Compose.ComposeNodeStatements` |

Modelling choices:

- **The node is parametric in the AC and the digest.** `NodeAC P := ACInterface P (List (FG.Att P.n))`; the
  digest `dg` and the validator `self` are arguments. `Spec/Node` does not import the AC; `Spec/Run` plugs in
  `goldilocksAC`. The clock is not a field of the node state: every handler takes the time,
  and `Node.Config` carries it with the phase.
- **Cuts are component calls.** Every handler returns its cuts in order; an AC cut carries the
  call, the frame `fg_to_ac(Σ)` recomputed before it, and the emissions (`ACLabel`, shared with `Spec/AC/Trace`);
  `ac_proposal` and `ac_to_fg` are cuts with no emissions and their returned value is used by the node. An FG cut
  carries its observations (`FGLabel`): the block and whether it was accepted, the attestation processed, the
  source and the attestation signed. A refused `fg_on_block` is a cut (a call with no write); a dropped future-slot
  block is no cut (no call). The broadcast of an own object is not a cut: a run observes it as the acceptance (own
  block) or the signing (own attestation).
- **The tick carries the input** (`Node.Event.tick x`): the engine's header input that `mkBlock` writes into the
  proposal's `Block.input` and that no handler reads. Statements over a tick quantify over it (`Step … (.tick x)`);
  `RunTrace.TickAt` hides it (`∃ x`).
- **`Node.Reachable` over-approximates a run.** `Node.Step` enforces composition.tex's order within a time (a
  restart in phase `pre`; the tick at a public time in phase `pre`, leaving `post`; a delivery at a public time
  only in `post`) and the wire checks. Three obligations are left to `Spec/Run`: (i) an awake node ticks at every
  public time; (ii) a restart follows a sleep (no cuts in between) and happens once per wake; (iii) an asleep node
  receives nothing. Signatures are not modelled at the node: unforgeability is a run condition.
- **C0.3** is stated on the intermediate states of the tick (`tickStep … .acTick`, then `acProposal`) and the
  block `mkBlock` makes, with the hypotheses an actual tick step (`Node.Step … .tick`), `Proposes`, genesis's root
  its digest, and `NoCollOn` on the tree with the block for the root-newness clause (and the acceptance, which
  needs it). Its well-formedness clause for the block's attestations (the assertion of `state_transition`)
  covers the node's own attestations, which need an FG client fact: `create_attestation` yields well-formed
  attestations at entry states with the chain invariants, proved as `Consensus.Goldilocks.Compose.createAtt_wellFormed`.
- **C0.4** is the shape of a tick's cuts (`TickShape`); the restart/tick/deliveries order is `Node.Step` itself
  (definitional, as the claims file says). "Signed only in ticks" is C0.5 (c). **C0.5 (a)** uses `ACInterface.ReachableAt`
  with `U := Σ.T` (which only grows, so one coherent set serves the whole history) and the frame of the last call
  equal to the current `fg_to_ac(Σ)` (every acceptance is followed at once by `ac_on_block`; attestations do not
  change the frame).
- **C0.5 (b), the AC sees only FG-accepted blocks** is stated on the cuts of every event
  (`ACSeesAcceptedBlocks`): the list shape `… ++ fg (block B true) :: ac ℓ :: …` and the `fg_on_block` conditions at
  the FG state before the accepting cut. "A parent of smaller slot" is not repeated: it is the assertion of
  `state_transition` (`FGParams.stateTransition`), which the statement says passes. "With its slot's proposer" is
  not part of the statement: it is not a node fact (no node check reads the proposer), but the run law
  `LocalRun.proposerCredential` for a delivered block and `Proposes` for the own block (`accept_facts`), by the
  selected-duty repair (`docs/decisions.md` §"Goldilocks model choices"). A restart passes
  no block (the replay is inside `ac_restart`), so the restart clause is vacuous at the node.

Witnesses in `ConsensusLeanTest/Goldilocks/Compose/Statements.lean`, on `rootAC` (a stateless AC that proposes `Φ.F`):
kind (a) `rootAC_requirements`, `init_reachable`, `tick_at_zero`, `proposer_tick`; kind (b)
`reachable_after_tick`.

## Persist

SPEC: `shared/composition.tex` (§"Model"). Milestone `Persist` covers the spec's own run model
(`Spec/Run`), the run-level composition facts every later milestone reads (F.4, F.5 (run), C0.5's projections), and
C1.1's premises (C1.1 itself and its corollary are retired as milestone statements). The run is `Trace (Fin n) (NodeState A) (Cut A)`: labelled cuts are the component calls of
the honest nodes, grouped by top-level event; faulty nodes have no cuts.

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | CLAIMS §Model, §Runs; SPEC §Model | the run trace; its vocabulary: calls, restarts, block calls and acceptances, own blocks, signings, attestation and message calls and processing, emissions, sends-or-admissions (AC messages, attestations), the blocks that occur, the honest blocks, the latest wake, the delivery deadline `max(τ, w_y) + Δ'`, "the state at `t`" (before the first cut at a time `≥ t`), an own proposal at its slot's start, the horizon, the outputs at a cut | — | `Consensus.Goldilocks.RunTrace`, `Consensus.Goldilocks.RunTrace.IsCall`, `Consensus.Goldilocks.RunTrace.RestartAt`, `Consensus.Goldilocks.RunTrace.BlockCallAt`, `Consensus.Goldilocks.RunTrace.AcceptAt`, `Consensus.Goldilocks.RunTrace.OwnBlockAt`, `Consensus.Goldilocks.RunTrace.SignAt`, `Consensus.Goldilocks.RunTrace.AttCallAt`, `Consensus.Goldilocks.RunTrace.ProcessAttAt`, `Consensus.Goldilocks.RunTrace.EmitAt`, `Consensus.Goldilocks.RunTrace.MsgCallAt`, `Consensus.Goldilocks.RunTrace.ProcessMsgAt`, `Consensus.Goldilocks.RunTrace.SendOrAdmitAt`, `Consensus.Goldilocks.RunTrace.SendOrAdmitAttAt`, `Consensus.Goldilocks.RunTrace.Occurs`, `Consensus.Goldilocks.RunTrace.HonestBlocks`, `Consensus.Goldilocks.RunTrace.lastWake`, `Consensus.Goldilocks.RunTrace.deadline`, `Consensus.Goldilocks.RunTrace.FirstCutFrom`, `Consensus.Goldilocks.RunTrace.ProposesAt`, `Consensus.Goldilocks.RunTrace.InHorizon`, `Consensus.Goldilocks.RunTrace.finalizedAt`, `Consensus.Goldilocks.RunTrace.confirmedAt`, `Consensus.Goldilocks.RunTrace.headAt` |
| C0.4, C0.5 | CLAIMS §Runs | a top-level event's cuts as a group of consecutive cuts with the handler's labels in order; membership; a tick group; the phase an event runs in | — | `Consensus.Goldilocks.RunTrace.GroupAt`, `Consensus.Goldilocks.RunTrace.InGroup`, `Consensus.Goldilocks.RunTrace.TickAt`, `Consensus.Goldilocks.Node.Event.phase` |
| — | CLAIMS §Runs (admissibility); SPEC §Model | **the run law**: initial state, every cut in a group obeying the cut law, wire checks, time order from `0`, finiteness per bounded interval, restart < tick < delivery at one time, an awake node ticks exactly once at every public time, called only while awake, first call after a sleep is a restart and a wake is a restart (sleep = no cuts, wake = restart cut), the awake clamp past the last cut, unforgeability (own blocks, attestations, AC messages via the signer map `sg`) | — | `Consensus.Goldilocks.Node.LocalRun` |
| Premises | CLAIMS §Premises (`Sync[a,b]`, `GST(g)`, `Sleepy`, `Healthy(g)`; `h_t` awake and joined) | joined at `t`; `h_t`; `f < h_t`; delivery within the deadline (messages, blocks, acceptances, attestations); `Sync` on a window with an effective send time, with acceptance relay; `Sync[a, b]`; `GST(g)`; `Sleepy`; `Healthy(g)` | — | `Consensus.Goldilocks.RunTrace.JoinedAt`, `Consensus.Goldilocks.RunTrace.honestAwakeJoined`, `Consensus.Goldilocks.RunTrace.FaultBound`, `Consensus.Goldilocks.RunTrace.MsgDeliveredBy`, `Consensus.Goldilocks.RunTrace.BlockDeliveredBy`, `Consensus.Goldilocks.RunTrace.BlockAcceptedBy`, `Consensus.Goldilocks.RunTrace.AttDeliveredBy`, `Consensus.Goldilocks.RunTrace.SyncOn`, `Consensus.Goldilocks.RunTrace.SyncRun`, `Consensus.Goldilocks.RunTrace.GSTRun`, `Consensus.Goldilocks.RunTrace.SleepyRun`, `Consensus.Goldilocks.RunTrace.HealthyRun` |
| — | SPEC §Composition; CLAIMS §Runs (carried votes) | the Goldilocks node (the node with the AC at the FG payload); its traces; a Goldilocks run (`LocalRun` with the vote's validator as signer, and the genesis root the digest of its content, so that C1.1 reaches the FG trace through `FGProjection`; it has no carried-vote unforgeability: a block's declared head votes are not signed, so the record gives its users no fact about them) | — | `Consensus.Goldilocks.goldilocksNode`, `Consensus.Goldilocks.GoldilocksTrace`, `Consensus.Goldilocks.GoldilocksRun` |
| C0.5 | CLAIMS C0.5 | the AC and FG labels of a cut; the AC projection (an `ACTrace` over the `𝒜` parts); the FG projection (an `FGTrace` over the `(Σ, Λ)` parts) | — | `Consensus.Goldilocks.RunTrace.acLabel`, `Consensus.Goldilocks.RunTrace.fgLabel`, `Consensus.Goldilocks.RunTrace.projAC`, `Consensus.Goldilocks.RunTrace.projFG` |
| NoColl | CLAIMS §Premises (`NoColl`) | `NoCollOn` on the objects of the run: the blocks that occur in it and genesis (held from `Store.init`, not necessarily the object of a block call; the claims' `NoColl` is over all objects and C0.3 takes it) | Persist | `Consensus.Goldilocks.Compose.NoCollRun` |
| F.5 (run) | CLAIMS F.5 (run) | the order facts (by time; restart < tick < delivery at one time; positions inside a tick; a send before its receipts); every run has them | Persist | `Consensus.Goldilocks.Compose.RunOrder`, `Consensus.Goldilocks.Compose.EventOrder` |
| F.4 | CLAIMS F.4 (D4) | awake on `[max(0, t − c − 1), t]` with `c + 1 ≥ 8Δ` gives awake and joined at `t`, for `t ≥ 0` (the interval is empty for `t < 0`) | Persist | `Consensus.Goldilocks.Compose.ReadyImpliesJoined` |
| C0.5 | CLAIMS C0.5 (last sentence) | the AC projection is an `ACLocalRun` (with `U` the honest blocks; for an AC with requirement 5 from each honest start, since the own block's `ac_on_block` needs `ac_valid_payload`); the FG projection is an `FGLocalRun` at `A.genesisPayload` (with the requirements and the genesis root, the premises of C0.3: the own block is accepted in its tick, so `own_first` holds); the Goldilocks run's AC projection is an `AC.ACRun`; the states at the start of every event are `Node.Reachable`; `Sync` projects to `SyncAC`; joining and `h_t` project | Persist | `Consensus.Goldilocks.Compose.ACProjection`, `Consensus.Goldilocks.Compose.FGProjection`, `Consensus.Goldilocks.Compose.GoldilocksACProjection`, `Consensus.Goldilocks.Compose.GroupStatesReachable`, `Consensus.Goldilocks.Compose.SyncProjection`, `Consensus.Goldilocks.Compose.JoinedProjection` |
| C1.1 | CLAIMS C1.1 (premises), G1.10 ("The scope of C1.1") | the honest votes of a slot; the excluded entries 𝓔 (conflict with `B`, strictly extend an honest `Σ.F` at `t_s`); `Clean(s, m, B)` with (K0) caches, (K1) attestation cut `K1_𝓔` by `Store.namers` on the FG projection at `t_{s+1} + Δ`, (K2) height lead (a viable descendant of `B`, possibly `B` itself, in the voter block tree, or `B ⪯ Σ.F`); a fast lock whose **stored** block (after the move back) is `B`; the premise bundle itself (writer honest and joined, the stored fast lock, `Sync[t_s, t_m + Δ]`, `Carry`, half-committee, later `Carry`, `f < h_t` at honest vote times, `NoColl`, `Clean`) is paper-only, not stated in Lean | Persist | `Consensus.Goldilocks.Compose.honestVotes`, `Consensus.Goldilocks.Compose.excludedEntries`, `Consensus.Goldilocks.Compose.Clean`, `Consensus.Goldilocks.Compose.StoredFastLockAt` |
| C1.1 | CLAIMS C1.1 | **retired** as a milestone statement (honest fast confirmations persist, its corollary "recent source, next vote", the conclusion vocabulary of G1.10 at C1.1's scope, and its premise bundle); the vocabulary of its premises stays | Persist | — |

Modelling choices:

- **Cuts are component calls, grouped by top-level event.** The run records a tick, a delivery or a restart of an
  honest node as consecutive cuts with one `event` id, positions `0, 1, …`, and exactly the handler's cuts
  (`GroupAt`); a dropped future-slot block makes no cuts, so it is not an event. C0.4's order inside a tick is the
  position; the FG store's part 2 (`FGLocalRun`) encodes the same order through FG calls, independent of `pos`.
- **The three `Node.Reachable` obligations are closed by `LocalRun`**: (i) `ticks_at_public` (an awake honest node
  ticks exactly once at every public time); (ii) `restart_after_sleep`/`wake_is_restart` (the first call after a
  gap in `awake` is a restart, and a restart is a wake: once per wake); (iii) `called_only_awake` (an asleep node
  has no cuts, so it receives nothing). **The awake clamp**: no honest node is awake after the run's last cut
  (`InHorizon`), the obligation recorded for `ACLocalRun.restart_at_wake`. A consequence: `Healthy(g)`
  (awake on `[max(g, 0), ∞)`) forces an infinite run, and so does `Sleepy` (`f < h_t` at every slot's times needs
  `h_t > 0` forever); finite prefixes satisfy `Sync[a, b]` and `GST(g)` but neither regime. This is the intended
  reading (runs are `Nat`-indexed traces of the protocol running for ever, a tick at every public time); the kind
  (a) witnesses `periodicRun_localRun` with `periodicRun_healthy` (`ConsensusLeanTest/Goldilocks/Run/Statements.lean`, an infinite
  periodic `Node.LocalRun` on which `Healthy(0)` holds) and `tickRun_sleepy` (`ConsensusLeanTest/Goldilocks/Persist/Premises.lean`,
  the one-validator Goldilocks tick run, on which `Sleepy` holds) show that neither regime is vacuous against the clamp.
- **`GST(g)`'s "as if sent at `g`"** is read for the deadline only: an object sent at `τ < g` has deadline
  `max(g, w_y) + Δ'`, and its delivery lower bound stays `τ` (it may be delivered before `g`).
- **Admissibility** (claims §"Runs"): unforgeability is a run law, not a node fact. The AC interface has no signer,
  so the signer of an AC message is a run parameter `sg`; `GoldilocksRun` fixes it as the vote's validator. A
  block's declared head votes are not signed objects, so no run law covers them (the earlier carried-vote
  unforgeability is gone: the run records assume less and give less). Likewise `Compose.Growing.CommitteeFacts`
  has no `hFrame` premise (that the blocks of a frame declare only committee members): a valid block may declare
  a non-member, and T follows from P. The slot-key law
  on delivered blocks is the run law `LocalRun.proposerCredential`: a block delivered to an honest node names its
  slot's proposer, faulty proposers included (composition.tex §"Blocks": `B.proposer`'s slot key signs `B`; the
  paper's `state_transition` proposer assertion is not in the model's `state_transition`, `docs/decisions.md`
  §"Goldilocks model choices"). `AC.HonestObjects.proposer` (frame blocks) follows from it through the projection.
- **`Δ_F` is a parameter** of `SyncOn`/`SyncRun`/…, not a field of `Params`; its positivity `0 < Δ_F` (`deltaF`) and the
  order `Δ ≤ Δ_F` (`delta_le`; the generic two-bound network stays unordered) are fields of `SyncOn`, so
  every premise built on it has them. `Sync` carries the acceptance-relay clause
  (`relay`), the own proposal as a send (`block`: accepted or own), and admissions (`SendOrAdmitAt`, mirroring
  `ACTrace.SendOrAdmit`; a block's declared head votes are never admitted). `GST(g)` is `SyncOn` on every time with `eff τ = max τ g`: only the deadline
  moves to `max(τ, g)`; the lower bound of the delivery interval stays the real send time `τ` (attestations have
  no lower bound). Its acceptance relay
  covers only acceptances at `τ ≥ g` (`SyncOn`'s relay window `Wr`): `GST(g)` re-delivers old
  objects but does not make them accepted (a block refused for a missing parent is not delivered again), so pre-`g`
  acceptance catch-up is the regime premise `Catch(κ)`, as in the claims.
- **Integer time.** The run keeps `Time = Int` (the claims take continuous time): "processed at a time in
  `[τ, deadline)`" is over integer times, and F.4's bridge reads "awake at `u`" as awake throughout `(u − 1, u]`.
- **"The state of `y` at `t`"** is `y`'s state before the first cut of the run at a time `≥ t` (`FirstCutFrom`),
  which is also its state at the end of time `t − 1` when `y` has no cut at `t`.
- **`JoinedProjection`** relates the run's `JoinedAt` to the AC's `joined` on the state before a cut at `t`, except
  at a restart cut: a restart sets `restart_time` only in its post-state.
- **AC-side notions over the AC projection**: votes, `Carry`, fast locks, `ac_to_fg`, viability at a vote are
  `AC.*` over `tr.projAC`; the run premises stay the run's, with `JoinedProjection`/`SyncProjection` bridging them
  to the AC projection's. The FG attestation cut is `Store.namers` over `tr.projFG`.

Witnesses in `ConsensusLeanTest/Goldilocks/Run/Statements.lean`: on `rootAC`, kind (a) `oneTickRun_localRun` (the hypothesis
`Node.LocalRun` is satisfiable: one tick at time `0`, the two AC cuts `tickCuts_eq`); on `idleAC` (`rootAC` with
`ac_proposal = ⊥`), kind (a) `periodicRun_localRun`, `periodicRun_healthy` (an infinite
periodic `Node.LocalRun`, a tick at every time, on which `Healthy(0)` holds: the regime premise is
satisfiable together with the awake clamp; `Sleepy` is witnessed by `tickRun_sleepy` on the one-validator tick run). The regime witness is over an AC that never proposes, not over
`GoldilocksRun`; a `Sleepy`/`Healthy` run of the AC itself is left to the Healing/Regimes milestone.

## Service

CLAIMS §"Available chain, after C1.1". A1.6 and A1.7 are no longer milestone statements: the obligations endpoint
reads its own service facts. C1.2 and C1.3 are retired as milestone statements (with their proofs); they stay
paper claims.

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| A1.6 | CLAIMS A1.6 | **retired** as a milestone statement (head extends the record under synchrony); the vocabulary the endpoint proofs read stays: the record `𝒜.latest_confirmed` as a block of the frame's tree | Service | `Consensus.Goldilocks.Compose.RecordAt` |
| A1.7 | CLAIMS A1.7 | **retired** as a milestone statement (inclusion after the update of the proposal's slot); the ready-reader form is R.2 (`Healing/Regimes/Inclusion`) | Service | — |
| C1.2 | CLAIMS C1.2 | **retired** as a milestone statement (AC outcome service for honest entries: a literal good window or an accepted early justification by the end of the window), with its proof (`Lemmas/Healing/Recovery`), pin and witness; the growing-fault form was retired unproved before it. The building blocks the growing proofs read stay (`Lemmas/Healing/Outcome`) | Healing | — |

## Healing

Milestones/Statements/Healing/Run retains HR.1 over GoldilocksRun. The run bundle,
H.3 (including its bridge vocabulary), and H.4 are retired as milestone statements. The AC healing
vocabulary over driven AC traces of the AC is in `Milestones/Statements/Healing/AC`. Standalone H.1/H.2 and
H.2 (run) are not retained Lean Results; their vocabulary and support needed by retained results or
downstream consumers remain. The HR.2 phase count (static and growing), HR.3, HR.4 and HS.0–HS.5 are
retired; the shared phase vocabulary remains. `Settle(Δ)` and
`Producer(A)` were conclusions of HR.3.

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | CLAIMS HR.1 | "after all events at `t`" (the state before the first cut at a time `> t`); `c_z = t_{slot(ḡ)+3}`; `H_z`, the greatest honest `Σ.h_max` after all events at `c_z`; the reset `a_z`, the first time an honest validator signs an attestation of height `H_z + 1`; the honest accepted entries of heights `≥ H_z + 1` | Healing | `Consensus.Goldilocks.Healing.FirstCutAfter`, `Consensus.Goldilocks.Healing.cutZ`, `Consensus.Goldilocks.Healing.HZ`, `Consensus.Goldilocks.Healing.IsReset`, `Consensus.Goldilocks.Healing.HighEntries` |
| Premises | CLAIMS §"Healing: top-level statements" (the two premises), §"Healing: phase service" (shared premises, constants) | `Catch(κ)` over a run; no honest restart after `t`; `Prop⁺(G_p)` (honest joined proposal at a slot start in every `[τ, τ + G_p]`, `τ ≥ ḡ`, with its slot-`(s−1)` support references held by every honest node at `t_s + Δ`); the HS shared premises (`NoColl`, the genesis root, `Healthy(g)`, no restart after `ḡ`, `δ_t ≥ ⌈(6Δ + Δ_F)/(4Δ)⌉`, and, for a slot dictionary `K` (not in CLAIMS, whose committee of every slot is `V`), its committee facts and fewer than half of each slot committee after the slot of `ḡ` faulty; the statements over them run from `K`'s committee start); `D`, `C`, `A` with `G = G_p` | Healing | `Consensus.Goldilocks.Healing.CatchRun`, `Consensus.Goldilocks.Healing.NoRestartAfter`, `Consensus.Goldilocks.Healing.ReadyProposal`, `Consensus.Goldilocks.Healing.PropPlus`, `Consensus.Goldilocks.Healing.HSShared`, `Consensus.Goldilocks.Healing.D_HS`, `Consensus.Goldilocks.Healing.C_HS`, `Consensus.Goldilocks.Healing.A_HS` |
| HR.2, HS | CLAIMS HR.2 (b), §"Healing: phase service" (phases, settled) | the effective phase, its changes and its evidence are retired; **settled at `w`** retains timing, joinedness and pre-GST acceptance catch-up | Healing | `Consensus.Goldilocks.Healing.SettledAt` |
| HR.4 | CLAIMS HR.4 | a high origin (a fast-lock write at an honest joined node, stored block of state height `≥ H_z + 1`) | Healing | `Consensus.Goldilocks.Healing.HighOrigin` |
| HR.1 | CLAIMS HR.1 (uses A1.5, G1.10 (K1)) | **cut and reset**: `c_z ≤ ḡ + 12Δ`; (a) attestations up to `c_z` have height `≤ H_z`, sources from `c_z` on come from fast locks written after `ḡ`, or, with no fast-lock candidate, are deep candidates under the deep anchor: if the source's state height is at least `H_z + 1`, its stamp is strictly after `c_z`; otherwise there is no such lower bound; (b) a chain of height `≥ H_z + 2` carries an honest attestation of height `H_z + 1`; (c) at the reset `a`: `a > c_z`, no high attestation before `a`, frontier `≤ H_z + 1` at the FG update of the ticks at `a`, attestations at `a` of height `≤ H_z + 1`, K1's first clause at `T₀ = a − Δ` by `Store.namers` | Healing | `Consensus.Goldilocks.Healing.CutAndReset` |
| HR.3 | CLAIMS HR.3 (with HS.0, HS.5) | **retired** as a milestone statement (reset existence: `Settle(Δ)` from `c_z`, `Producer(A)`, `a_z ≤ c_z + 6(Δ + A_HS)`), with its proof (`reset_existence`, with HS.0 `settle` and HS.5 `producer`) and witness (`tickRun_resetExistence`) | Healing | — |
| HR.4 | CLAIMS HR.4 | **retired** as a milestone statement (height-scoped retention: (R1)–(R4) for every reset `a`, at a slot dictionary `K`), with its proof (`height_scoped_retention`) and witness (`tickRun_retention`), and its bundle `RetentionAt`; `HighOrigin` stays | Healing | — |
| — | CLAIMS §"Healing: top-level statements" (notation, driven AC traces, the two premises) | `ḡ`, `Θ` (`4(k + 1)Δ` with the optimistic confirmation on, `(4k − 2)Δ` off); `Healthy(g)` and `Catch(κ)` over an AC trace; an honest proposal of slot `p` (the block made from `ac_proposal`: parent the returned duty head); a **driven** AC trace (assigned proposer, slot order, held parent, no future slot, honest slot = honest proposal; tick and proposal order of C0.4, including Driven (b)'s "before any object received at `t_s`": `proposal_first`, every AC message or block call of the proposer at its `ac_proposal`'s time comes after it) | Healing | `Consensus.Goldilocks.AC.gbar`, `Consensus.Goldilocks.AC.Θ`, `Consensus.Goldilocks.AC.HealthyAC`, `Consensus.Goldilocks.AC.CatchAC`, `Consensus.Goldilocks.AC.HonestProposal`, `Consensus.Goldilocks.AC.Driven` |
| — | CLAIMS §"Healing: top-level statements" (protected blocks, `Inv`, `Geo`), H.2 | a slow lock write (the deepest block of the update's result path that conflicts with no live lock and that the `k − 1` previous saved results extend, vetoed or not; written independently of the fast lock); the protected pairs `𝒫(t₀)` (P1)–(P3); `Inv(t₀)`; `Geo(P)` | Healing | `Consensus.Goldilocks.AC.SlowLockAt`, `Consensus.Goldilocks.AC.Protected`, `Consensus.Goldilocks.AC.Inv`, `Consensus.Goldilocks.AC.Geo` |
| — | CLAIMS H.2 (run) | unanimity and honest proposal over the AC projection | Healing | `Consensus.Goldilocks.Healing.Unanimous`, `Consensus.Goldilocks.Healing.HonestProposalRun` |
| H.3 | CLAIMS H.3 | **retired** as a milestone statement: **FG non-interference** with its proof, and the vocabulary (one settled effective phase for a proposal and its votes; the bridge `Inv(a_z + T_b)` + `Geo` in settled phases) | Healing | — |
| H.4 | CLAIMS H.4 | `T_heal`. **Available healing** is retired as a milestone statement (with its proof) | Healing | `Consensus.Goldilocks.Healing.T_heal` |
| HS | CLAIMS §"Healing: phase service" (shared definitions) | the entry of a source's chain at a height; the phase-service predicates are retired | Healing | `Consensus.Goldilocks.Healing.EntryOf` |
| HS.1 | CLAIMS HS.1 | **retired** as a milestone statement (viable-witness retention, `ViableWitnessRetention`), with its proof (`viable_witness_retention`), with HR.3 and HS.4 (owner decision) | Healing | — |
| HS.2 | CLAIMS HS.2 | **retired** as a milestone statement (clean-lock transfer and drain, `CleanLockDrain`), with its proof (`clean_lock_drain`), with HR.3 and HS.4 (owner decision) | Healing | — |
| HS.3 | CLAIMS HS.3 (after-`r` part) | **retired** as a milestone statement (frozen-tree agreement after `r`); its after-`r` lemma (`frozen_tree_agreement_clean`) is removed with the static chain under HR.3 and HS.4 (owner decision) | Healing | — |
| HS.4 | CLAIMS HS.4 | **retired** as a milestone statement (common path and actual-report acquisition), with its proof (`common_path_acquisition`, `acquired_or_changed`, the client subclaim `client_progress`) and witness (`acquisition_applies`) | Healing | — |
| — | CLAIMS §"O.1" (`Rec`, `UPat`, constants) | **retired** with node O.1 and C1.3: the recovery predicate, the pattern regime and its constants are no longer stated | Healing | — |
| O.1 (node) | CLAIMS node O.1 (a conditional paper assembly) | **retired** as a milestone statement (recovery under a bounded uniform pattern), with its proof (`Proofs/Healing/Main`, `Lemmas/Healing/Recovery`), pin and witness; O.1's target stays open | Healing | — |
| C1.3 | CLAIMS C1.3 | **retired** as a milestone statement (recurring finalizing coverage), with its proof, pin and witness | Healing | — |
| HR.5 | CLAIMS HR.5 (G1.9 (b) after the reset) | **retired** as a milestone statement (cache acceptance after the reset), with its pin and witness; its guarantee is G1.9 (b) under growing faults (next row), whose proof reads the static FG lemma `Healing.accepted_finality_cached` (`Lemmas/Healing/Retention/AcceptedFinality`) | Healing | — |
| G1.9 (b), growing | CLAIMS G1.9 (b), HR.5 | **cache acceptance under growing faults**: every acceptance by a node honest at its cut puts its `σ.F` under `Σ.F`, when `3 f ≤ n − 1` with the faults counted at the cut; from any starts, no reset, time or height bound (at a constant honest set it implies HR.5). Proof `Healing.Growing.cache_acceptance` (`Lemmas/Growing/Healing/CacheAcceptance`) | Healing | `Consensus.Goldilocks.Healing.Growing.CacheAcceptance` |

Modelling choices:

- **The effective phase is global**: frontier, justifications and contests are read on the blocks that some honest
  node has accepted by the cut (`σ` read at the holder), not on one node's `Σ.F`, `Σ.J` or local allowedness. So
  HR.2's "an advance of an honest `Σ.F` below `m` changes no phase" holds by definition, and HR.3's "advances of
  `Σ.F` below the frontier do not count" too. "Justified at `m − 1`" is `σ.h_j = m − 1` at some honest accepted
  block (every justification is the latest one of the block that makes it).
- **Times.** "At `t`" is the state before the first cut at a time `≥ t` (`FirstCutFrom`), "after all events at `t`"
  the state before the first cut at a time `> t` (`FirstCutAfter`). `H_z` reads the latter at `c_z`. HS.0's
  "phase at `u`" is after all events at `u` and "settled at `w`" at `w`; HR.3 (b)'s "by `w + A`" is after all events
  at `w + A`. `HZ` is an `sSup`: under `Healthy(g)` the run is infinite, so the first cut after `c_z` exists.
- **`a_z`** is the least signing time of an honest attestation of height `H_z + 1`; it is a public time because
  honest signing happens only in ticks (a run law), so "first public time" is not repeated in `IsReset`.
- **HR.1 (a), sources**: A1.5's "the block of a fast lock written after `ḡ`" is: `C` is the block of a live fast lock
  of the node at the `ac_to_fg` call, of label `j`, and some fast-lock write of label `j` at that node after `ḡ`
  selected a descendant of `C` (locks move only back, A0.4 (c)). With deep sources on, `C` is that or, when there is
  no fast-lock candidate, a deep candidate under the deep anchor: if the source's state height is at least `H_z + 1`, its
  stamp is strictly after `c_z`; otherwise there is no such lower bound.
- **HR.1 (c)**: K1's first clause is stated for every `𝓔` of honest accepted entries of heights `≥ H_z + 1`;
  "every row signed at `a` lies in `(T₀, T]`" is stated for every `T ≥ a`.
- **HR.4's stored block** is the selected block after the move back of `add_locks` (`viable_ancestor` in the
  writing call's frame), as C1.1's "stored block after the move back"; (R2) is read after every cut of an honest
  node at a time `≥ a` (its states from its tick at `a` on), for the origins written at that cut or earlier. (R1)'s
  "so these entries lie on one chain" is a consequence and not stated.
- **`Prop⁺(G_p)`**: "ready" and "support references accepted at every honest voter before its deadline" are read as
  `ReadyProposal`'s support-availability premise: each slot-`(s−1)` support entry names a block of slot
  `≤ s − 1` held by every honest node at `t_s + Δ`, the vote deadline. This service premise is not an
  early-vote gate: early voting requires the walk with temporary unlocked locks to select a slot-`s` block.
- **HS parameter bounds**: of "the protocol's parameter bounds", `k ≥ 2` is in `ACParams` and `0 < Δ_F` and `Δ ≤ Δ_F` in `SyncOn`;
  `δ_t ≥ x + 𝓕 + k_F` (with `x, k_F ≥ 0`, which `Params` does not carry) enters `HSShared` as its consequence
  `4Δδ_t ≥ 6Δ + Δ_F`. `R ≥ 𝓕` has no counterpart (the model attests in every tick).
- **Slots against `r_AC`, `s_AC`**: "`j ≥ r_AC(t₀)`" (the least slot with `t_r ≥ t₀ + 4Δ`) is `t_j ≥ t₀ + 4Δ`, and
  "`j − k + 1 ≥ r_AC(t₀)`" is `t_{j−k+1} ≥ t₀ + 4Δ` over integer slots; "`p ≥ s_AC(t₀)`" is `t_p ≥ t₀ + 2Θ + 8Δ`
  (slot times are increasing, so these are equivalent and no least slot is named).
- **`Inv`, `Geo`**: `filtered(Φ, Φ.tree)` is `Φ.viableTree Φ.tree` and `Φ.allowed` is `Φ.viableHeads`; the vote
  clause of `Inv` is viability in the voter block tree at every emission of the call. `Geo(P)` is read at every `ac_proposal` call of the
  proposer at `t_p`.
- **Ancestry to the fork-choice root is block order**, in `Inv` (inside `U`), HR.4 (R3), and C1.1's (K2) and (i)
  (inside `tr.HonestBlocks H`), not ancestry inside the frame tree (`Φ.Anc`, as in `AC.ViableAtVote`). For a frame
  derived from an FG store the root is `Σ.F`, so the comparison is `B ⪯ Σ.F`. Once an honest `Σ.F` passes `B`,
  `B` leaves the frame tree and the frame reading fails. `tr.HonestBlocks H` holds every block of an honest node's
  accepted tree, faulty proposals included, so it contains the voter's `Σ.F` and `B`'s chain.
- **Genesis root**: `HSShared` takes `genesis.RootOk dg`, as C0.3 does (A1.7 does not). Without
  it an honest proposal whose digest is the genesis root is refused by every FG, so driven-trace clause (b) over a run,
  the reset's existence (HR.3, H.3 (a)) and C1.2's window proposal can fail. HR.1 concludes nothing about
  the acceptance of honest proposals and does not take it.
- **HS.1–HS.4** (retired with HR.3, owner decision; the notes record their transcription): "before the phase end `e`" meant no phase change from the cut that fixes the
  phase (for HS.2–HS.4 the first cut at `w`); "label `j ≥ a`" is `t_j ≥ w + 4Δ`. Stored blocks (after the move back)
  for the fast and slow locks of HS.2, as in C1.1 and HR.4. "Follows every effective live earlier-label lock" (HS.2
  (3), the lock premise of the claims' HS.3 first part) is read at each honest slot-`s` vote: every live lock
  (`liveLocks`, moved back) of a label `< s` of the voter is below the proposal or at or below the voter's `Φ.F`; so
  HS.2 (3) gives that premise. `Carry`
  in HS.2 (1), (2) is for the retained counted heads, i.e. when `B` is not at or below the voter's `Φ.F`. HS.3
  assumed the run settled at `w` in the effective phase (as the claims' "HS.2–HS.5 assume that the run is settled
  at w"). HS.3's
  "stable effective phase geometry on the compared events" is the phase constant from a cut at or before the previous
  freeze `t_{s−1} + 3Δ` (the voters' pre-freeze trees are compared) through every slot-`s` vote. HS.3 is the claims' after-`r` part only:
  the first part, with the lock premise and the proposer-anchor premise (every live lock of a label `< s` of the
  proposer after its `ac_proposal` at `t_s` is at or below a live lock block of the voter or the voter's `Φ.F`), is not
  stated (`docs/decisions.md` §"Goldilocks model choices", HS.3). The after-`r` part needs no such premise: HS.2 puts every voter above every
  clean origin from `r`. HS.4's source "with
  entry `E`" has state height `h` (`fg_attest` signs at the source's own height), so a higher suppressing source does
  not count; it is current: returned in `[t_s, v]`, extending `W` and allowed in the phase geometry, so the client
  subclaim (b) applies to it (every candidate at the update extends the fresh proposal, and a
  suppressing earlier report occurred after the proposal's creation, not in the archival prefix). HS.3's "acceptance relay from the previous freeze" is `t_{s−1} + 3Δ ≥ ḡ` (relay holds
  from `ḡ` under `Healthy`). HS.4's "by `v`" was at a cut at a time `≤ v`. HS.0 and HS.5's `Producer(A)` were HR.3
  (a), (b); the full HS.5 assembly was not transcribed as one statement. Its consumption and continuation step
  (`consume_continue`) was proved and is now retired.
- **Witnesses** (`ConsensusLeanTest/Goldilocks/Healing/Statements`): kind (a) for `Catch` and `NoRestartAfter`
  with the run laws, and for `Healthy(0)` with `Catch` and `NoRestartAfter` on the
  infinite periodic `idleAC` run; arithmetic checks of `C_HS`, HR.3's bound and `T_heal`. The premises over a
  Goldilocks trace are witnessed on the one-validator infinite tick run (`n = 1`, `f = 0`: consistent, not met with
  faults): `ConsensusLeanTest/Goldilocks/Runs/OneValidator/Premises` (`tickRun_goldilocksRun`, `tickRun_healthy`, `tickRun_catch`,
  `tickRun_hsShared`, `tickRun_propPlus`) and `ConsensusLeanTest/Goldilocks/Runs/OneValidator/Run` (`tickRun_isReset`).
  `tickRun_cutAndReset` applies HR.1; the HR.3 and HR.4 application
  witnesses are retired.
- **Whole-run statements and MeetsObligations**: `Healthy(g)` (`HealthyRun`, `Spec/Run/GenericPremises`) keeps every honest
  validator awake on `[max(g, 0), ∞)`, and a run's awake function lies in its horizon (`Node.LocalRun.awake_in_horizon`),
  so a run satisfying `Healthy(g)` with an honest validator is infinite. The trace of a model run is clamped to
  `[0, horizon]` (`awakeAt`, `Lemmas/Simulation/TraceDefs`). So the live whole-run Healing statement HR.1 (and the
  retired HR.3, HR.4 and HS.1–HS.4) never applies to the obligations proof's runs, and none is in its closure:
  the obligations proof uses the finite-horizon forms over per-cut honesty (`Healing.Growing.ResetPremisesUpTo`,
  `Healing.Growing.HSSharedUpTo`, `Lemmas/Growing/Healing/Retention/Defs`) and the frame-window route
  (`Lemmas/Healing/M1`, `Lemmas/Growing/Healing/M1`), not the phase service.

## Regimes

CLAIMS §"L2: regime theorems (skeleton)". The statements are the
run-level forms of the rows of the (archived) target sheet, over the Goldilocks run (`GoldilocksRun`; `Compose.NoCollRun` only
where the target row allows the collision escape); the Simulation and Obligations proofs carry them to the model system. R.7 and R.8 (no regime premise) are stated under growing faults in
`Milestones/Statements/Regimes/Growing` (their static forms over a fixed honest set are retired, owner decision; `Milestones/Statements/Regimes/Always` keeps their vocabulary); R.1 and R.2 (`Sleepy`) in `Milestones/Statements/Regimes/Sleepy`. The node-level R.3 (healed),
R.4 (final), R.5 (`Outage`) and R.6 (`Weak`) were stated in `Statements/Regimes/{Healed,Final,Outage,Weak}` and
retired unproved: R.3–R.5 correspond to the generic rows `healedSafe`, `healthyLive` and
`persists` of the obligations endpoint; R.6 (weak continuation) has no generic row; its dynamic successor is the untrusted side property `Consensus.Goldilocks.GoldilocksContinues` (`Milestones/Statements/Continuation`), the Goldilocks instance of the generic `Consensus.Continues` (`Milestones/Spec/Continuation`).

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | CLAIMS R.7 (G1.5's binding), R.8 (`outputValid`) | the attestations on the chain of a block of a node's tree; a valid output (in the tree, chain linked to genesis, each non-genesis block with its digest as root, accepted by the node, with its slot's proposer and an earlier parent) | Regimes | `Consensus.Goldilocks.Regimes.ChainAtts`, `Consensus.Goldilocks.Regimes.ValidOutput` |
| R.8 | CLAIMS R.8 (uses C0.1, C0.2, F.2, F.3) | **`nested`**: finalized ⪯ confirmed ⪯ head at every honest cut; **`finalMonotone`**: the honest finalized tip moves only to descendants, across restarts; **`outputValid`**: the finalized and confirmed outputs are valid outputs of the node's tree | Regimes | `Consensus.Goldilocks.Regimes.Growing.OutputsNested`, `Consensus.Goldilocks.Regimes.Growing.FinalizedMonotone`, `Consensus.Goldilocks.Regimes.Growing.OutputsValid` (under growing faults, at every cut of a node honest at its time; the static rows over a fixed honest set are retired, owner decision) |
| — | CLAIMS R.1, R.2 (the target's `Ready`, `gc`, `gProg`) | a read point, a point between a node's events, and the first cut after a time; the catch-up `18Δ` in the protocol's `Δ` (at the simulation's `Δp = Δe` it is `18Δe`, the target's `gc`); ready at `t` (honest, awake on `[max(0, t − c − 1), t]`); the confirmed read after all events at `t`; an honest proposal by a proposer ready at its release; one honest ready proposer in every window of `k` consecutive slots whose first slot starts after `a` and whose last slot starts by `b` | Regimes | `Consensus.Goldilocks.Regimes.CutAfter`, `Consensus.Goldilocks.Regimes.ReadPoint`, `Consensus.Goldilocks.Regimes.Boundary`, `Consensus.Goldilocks.Regimes.catchUp`, `Consensus.Goldilocks.Regimes.ReadyAt`, `Consensus.Goldilocks.Regimes.readAfter`, `Consensus.Goldilocks.Regimes.ReadyProposalAt`, `Consensus.Goldilocks.Regimes.ProposerRecurrence` |
| R.1 | CLAIMS R.1 (uses A1.2–A1.4, A1.6, C1.1, F.4) | **`sleepySafe`**: **retired** as a milestone statement. Its finite form for ready readers at read points up to a horizon is the growing-fault lemma `sleepy_safe_at` (`Lemmas/Growing/Sleepy/Node/Regimes`), whose agreement half R.2's growth reads. The generic prefix form `Consensus.CorrectProtocol.sleepySafe_prefix` uses `SyncUntil b` and look-ahead sleepy participation through `b` | Regimes | — |
| R.2 | CLAIMS R.2 (uses A1.7, F.4) | **`includeSleepy`**: honest ready proposals are in every ready confirmed read from `τ + 6Δ`; **`growSleepy`**: with one honest ready proposer per `k` slots, a new common confirmed entry by `t + (4k + 6)Δ`, above every ready read at `t`. **Stronger than before** (CLAIMS gives only the row name): `GrowSleepy` does not assume a node ready at `t + (4k + 6)Δ` (the proof never used it; the claims' R.2 row names `growSleepy` with no such premise), names `D = (4k + 6)Δ` with a `let`, and states "not in the reads at `t`" and "the reads at `t` are ancestors of the reads at `t + D`" as two flat conjuncts (the same proposition); stated under growing faults at a slot dictionary `K` from its committee start, with its committee facts and its committee support (`CommitteeSleepy`: CS and CS2 at every slot), with no size equation | Regimes | `Consensus.Goldilocks.Regimes.Growing.CommitteeSleepy`, `Consensus.Goldilocks.Regimes.Growing.IncludeSleepy`, `Consensus.Goldilocks.Regimes.Growing.GrowSleepy` |
| OI | CLAIMS OI (uses R.2, A0.3, A1.4) | **`optimisticInclusion`**: with the optimistic confirmation on, an honest proposal of slot `p` released at `t_p`, all of whose slot-`p` votes by nodes honest at `t_p + Δ` are it, with at least three quarters of the committee size among the members of slot `p`'s committee awake and joined at `t_p + Δ` and honest at `t_p + 2Δ`, is in the confirmed read of every ready node awake and joined through `[t_p, t_p + 2Δ]`, from `t_p + 2Δ` on (R.2 gives `t_p + 6Δ`). Internal: not a target row, not in Challenge, Solution or the obligations | Regimes | `Consensus.Goldilocks.Regimes.Growing.OptimisticInclusion` |
| OI (forward-secure keys) | CLAIMS OI, CLAIMS §"Runs" (growing faults with ordinary keys, "no forward security"); spec §"When the node votes" (votes in `[t_s, t_s + Δ]`) | **`ForwardSecureVotes`**: a vote received by a node honest at the receipt, whose validator is honest at the earlier of the receipt and the deadline `voteDeadline sp s = t_s + Δ`, was emitted by that validator at an earlier cut by the deadline, so while it was honest (the receipt law `msg_unforgeable` with the honesty time capped at the deadline and the emission bounded by it: after its compromise a node's cuts follow no law); **`optimisticInclusionForwardSecure`**: OI on runs with that law, with the three-quarter committee count over members awake, joined and honest at `t_p + Δ` (OI counts members honest at `t_p + 2Δ`; the gap is the backdated second votes the law rules out); **`honestVotesByDeadline`**: on every growing-fault run a node honest at a cut emits a vote there only by the vote's deadline. Not modelled: the signature scheme and the erasure it needs; blocks and attestations keep ordinary keys (attestations carry no slot or time); the model-level form at the stock vote binding, which signs votes in `.poll` (no slot); at committee bindings it is the separate, unfinished milestone `Proofs/Growing/ForwardSecureModel` (rows above). Internal: not a target row, not in Challenge, Solution or the obligations | Regimes | `Consensus.Goldilocks.Growing.voteDeadline`, `Consensus.Goldilocks.Growing.ForwardSecureVotes`, `Consensus.Goldilocks.Regimes.Growing.OptimisticInclusionForwardSecure`, `Consensus.Goldilocks.Regimes.Growing.HonestVotesByDeadline`, `Consensus.Goldilocks.Regimes.Growing.honest_votes_by_deadline`, `Consensus.Goldilocks.Regimes.Growing.optimistic_inclusion_forward_secure` |
| R.3–R.6 | CLAIMS R.3, R.4, R.5, R.6 | **retired**: the node-level healed, final, outage and weak rows and their premises (28 declarations, never proved; outside Challenge, Solution and the declaration closure of the obligations endpoint). R.3–R.5 correspond to the generic rows of the obligations endpoint `healedSafe`, `healthyLive` (through `ShapeObligations.correct`) and `persists`; R.6 (weak continuation) has no generic row; its dynamic successor is the untrusted side property `Consensus.Goldilocks.GoldilocksContinues` (`Milestones/Statements/Continuation`) | Regimes | — |
| R.7 | CLAIMS R.7 (uses G1.3–G1.5) | **`finalAccountable`**: conflicting honest finalized tips convict `≥ 2q − n` validators from the attestations on two chains the readers hold; **`nonFraming`**: an honest validator signs no slashable pair; **`finalized_safe_below_third`**: with `f < 2q − n`, honest finalized tips never conflict | Regimes | `Consensus.Goldilocks.Regimes.Growing.FinalAccountable`, `Consensus.Goldilocks.Regimes.Growing.NonFraming`, `Consensus.Goldilocks.Regimes.Growing.FinalizedSafe` (under growing faults: each reader honest at its own cut, non-framing at the later of the two signings, the fault bound at the later read; the static rows over a fixed honest set are retired, owner decision) |

Modelling choices:

- **Reads** (R.1, R.2): a read is the confirmed output at a read point `(j, t)` (the state before cut `j` is the state
  at `t`), evaluated at `t` (`readAfter`): this covers the reads before each cut (`t = time j`, `confirmedAt`) and the
  read after all events at `t` (`CutAfter`, the model's end-of-time cut), so R.1 and R.2 speak of the same reads; "from
  `τ + 6Δ`" includes the update tick at `τ + 6Δ`. `Ready` is the model's: honest and awake on
  `[max(0, t − c − 1), t]` with `c = 18Δ`. `Sleepy`'s `f < h_t` is read at the slot points (`SleepyRun`). There is
  no node-level prefix form: the past-safety claim up to `b` is the generic `CorrectProtocol.sleepySafe_prefix`. `ProposerRecurrence` is over the windows of `k` consecutive slots whose first slot starts
  after `a` and whose last slot starts by `b` (the target's `(t, t + 4kΔ]`), and
  `GrowSleepy` takes it up to its read time only (the target's `gProg … 0 horizon`). `confirmed_txLive_sleepy` is not stated over the run (no
  transactions there): the obligations proof derives it from `IncludeSleepy`.
- **Reads between AC calls.** The confirmed output reads the AC state and
  the frame `fg_to_ac(Σ)`, and the frame reads only `Σ.T`, `Σ.F`, `Σ.J`, `h_max`, `h_j` and `σ`. Of the FG cuts,
  `fg_on_attestation` changes only the pool, `fg_attest` only the record and the pool, and a refused `fg_on_block`
  nothing; the only frame-changing FG cut, an accepted `fg_on_block`, is followed in the same event by its
  `ac_on_block` (`Node.onBlock`, `proposeBlock`). So **at a point between two events of a node** (`Boundary`; every
  `CutAfter` point is one) its AC state and frame are those after its last AC call, and the read differs from that
  call's read only through the time argument, whose thresholds are public times, at which an awake node ticks.
  Hence `IncludeSleepy` and `GrowSleepy` (reads after all events) are **not refuted** by FG-only
  events; their proofs need that lemma (a read after all events is the read after the last AC call, at the last
  public time), not a new argument about the protocol. **Inside an event**, after an accepted `fg_on_block` and
  before its `ac_on_block`, the frame already has the new block (and possibly a higher `F` or floor) while the AC
  has not processed it; no argument covers that state and the model never reads it (a model cut is a whole event),
  so the monotone half of R.1 is read at `Boundary` read points only (a statement correction).
- **Cross-node ancestry is dropped**: the archived Baseline's `crossNest` and
  `weakCrossNest`, R.3's `CrossNest` and R.6's `WeakCrossNest` are removed, not restated with a lag.
  Cross-node compatibility follows from the safety rows and R.8's `OutputsNested` (C0.1):
  `F_x ⪯ C_x`, and compatible `C_x`, `C_y`, imply compatible `F_x`, `C_y`. Lagged ancestry is not stated.
  An honest proposer finalizes by accepting its own block inside its tick, and the other nodes receive that block up
  to `Δ` later. Evidence is a scripted simulation grid (replays
  n10 f3 s388 and n13 f4 s427 past `T_heal`, `Δ_F ∈ {Δ, 2Δ}`, carrier delay 0, one unit, latest legal): the
  same-instant form fails (94 / 189 read checks at the latest carrier time), with 0 failures of (1) same-instant
  compatibility and of (2) ancestry from `Δ` later; each reader extends the new `Σ.F` from its acceptance of the
  carrier, at most `Δ − 1` unit after `x`, and `updateFinality`'s gates never blocked. The 582 random n10/n13 sweep
  runs never reach the shape (it needs the boosted set chosen exactly), so they are not evidence for (2).
  This bounded evidence is not a proof of lagged ancestry and does not retain it as a target obligation.
- **Network model vs the spec's premises** (`docs/decisions.md` §"Network and delivery"): the
  generic engine uses delivery-time relay. L0 holds a message strictly before the bound
  (`PSync` deadline `max a g + Δ − 1`), which is the spec's strict processing deadline (`<`), so the
  protocol delay is `Δ_p = Δ_e` (it was `Δ_e + 1`, whose one-unit slack absorbed the inclusive endpoint);
  obligation 8's strict-vs-endpoint receipt is settled by the L0 text. The spec treats admission as an instantaneous send. The model's persistent-relay variants
  still break R.1 when relay waits for an awake tick or is one unit late, so buffering across sleep or adding
  relay slack is not the chosen repair. `SyncAC` stays unchanged, and `SyncOn` except for its attestation clause and `delta_le` (below). At `Δ_p = Δ_e` the engine
  `PSync` supplies the node services the obligations proof uses (`message_service_psync_at`,
  `block_service_psync_at`, `signed_row_service_psync_at`, `catchRun_of_psync_at`, `resetService_of_psync_at`); the full
  transports `PSync ⇒ GSTRun`, `SyncUntil ⇒ SyncBefore` and `PSync 0 ⇒ SyncRun` (each under `Δ ≤ Δ_F`) are not
  stated; they are goals for the concrete adapter, not premises of `MeetsObligations`.
  **Attestations** (`docs/decisions.md` §"Network and delivery"): `SyncOn.attestation` keeps "signs or
  admits" and the deadline at `Δ_F`, but has no lower bound (`AttDeliveredBy`: a processing before the signing
  or admission counts), and `SyncOn` carries `delta_le : Δ ≤ Δ_F` (claims §"Parameters"). Not in CLAIMS: its `Sync` row has attestations "in the
  same form", processed not before the send. An honest node forwards an admitted attestation as the same
  object, which L0 counts as held from an earlier receipt, and one admitted from a block in the block's relay
  wrapper, which is not an FG attestation object and is served within `Δ`; an attestation's processing is never refused and the
  pool keeps it, so an earlier processing is as good. Blocks and messages keep the lower bound (fresh
  `.forward`/`.voteForward` wrappers; an earlier block receipt can be refused). The generic L0 two-bound
  network stays unordered. `ConsensusLeanTest/Goldilocks/Run/AttestationPremise` gives the two traces that refute
  the old clause and checks the new one on them.
- **Conflict** is incompatibility inside the honest blocks of the run (`tr.HonestBlocks H`), as in C1.1. G1.4
  (`Consensus.Goldilocks.Store.FinalizedSafety`) reads it inside the FG trace's coherent set `U`, which holds every honest tree.
- **`finalAccountable`** reads "conflicting honest reads convict from their own views" (G1.5: "among the attestations
  included on the chains held by the two readers, taken together") as: some block of each reader's tree at the cut
  of its read, whose chains' attestations together hold a slashable pair for each convicted validator. The fraction
  is G1.3's `2q − n` (`≥ n/3`, G1.1); the contract's `α` is set by `goldilocksContract`.
- **`NoColl`**: R.8 and `nonFraming` are `HoldsAlways` rows (no collision escape), so they take no `NoColl` and read
  ancestry in the node's own tree; `finalAccountable` and `finalized_safe_below_third` take it.
- **`nonFraming`** is stated on honest signings. The engine has no slashing protection: the target row follows from
  the endpoint's obligation `Consensus.Shape.GuardIdleAlways`, which `Consensus.Goldilocks.Simulation.guardIdle`
  proves (`Consensus.Model.Run.GuardIdle` on every valid execution), through `sysOf_nonFraming`; the run row serves
  the simulation.
- **`outputValid`**: the model's `Linked`/`PosIncreasing`/`Provenant` read as the output's chain in the node's tree
  linked to genesis with each block's root its digest (`RootOk`, for `Linked`), slots increasing, and each block
  accepted by the node with the slot's proposer (seen in a proposal role, for `Provenant`).
- **Witnesses** (`ConsensusLeanTest/Goldilocks/Runs/OneValidator/Premises`): the one-validator tick run (`n = 1`, `f = 0`, `Δ = 1`,
  awake and ticking at every time) is a `GoldilocksRun` (kind (a), `tickRun_goldilocksRun`) with `Sync` for every
  window, `Healthy(g)`, `Catch(κ)` and the HS shared premises (kind (a)), with a ready proposal at every slot `≥ 1`
  (`tickRun_readyProposal`) and `Prop⁺(G_p)` for `G_p ≥ 4Δ` (`tickRun_propPlus`). In
  `ConsensusLeanTest/Goldilocks/Runs/OneValidator/Run` (the run computed tick by tick in `ConsensusLeanTest/Goldilocks/Runs/OneValidator/Chain`, `ConsensusLeanTest/Goldilocks/Runs/OneValidator/Ticks`):
  the reset is `a_z = t_{slot(ḡ)+4}` (`tickRun_isReset`) and `Inv(t₀)` holds for every `t₀` (`tickRun_inv`; `Geo` is
  not exercised and fails on this run). `n = 1` shows the premises consistent,
  not met with faults (a faulty witness is a follow-up). R.7 and R.8 have no premise beyond the run laws (and `NoColl`, `f < 2q − n` where
  stated).

## AsChainShape, Simulation and Obligations

CLAIMS: the Refinement row of the module table ("G1.5; the
engine simulates the node (C0.4 kept)"); the Obligations row follows CLAIMS §"The obligations endpoint". SPEC:
`shared/composition.tex` (§"Blocks", §"Model"). The milestone writes the Goldilocks node as a generic
`ChainShape` (`AsChainShape`) so that the engine (`Spec/Model/Run`) runs it and the generic L1 theorems apply, and
states that every valid engine run is simulated by a run of the spec's node (`Spec/Run`), with the evidence binding
G1.5. Goldilocks' `Params` needs `1 ≤ n`; the family keeps that dependence out of its types (`PubState`).

The simulation interface and canonical trace are proof-side vocabulary in non-exposed
`Lemmas/Simulation/Interface` and `TraceDefs`, not part of the trusted statement surface.
The canonical construction and all claims retain their names and meanings; the obligations proof
uses them through characterising lemmas. The digest adapter `dgOf` and delivery relation
`DeliverSeq` live beside their proof-side users in those leaves, not in `AsChainShape`.
`AsChainShape` is parametric in a vote binding: the binding's kinds, selection and participation kind, the vote
role and committee size it fixes, the population binding `stock` and the committee constructor, the
per-candidate role and the installed permission, the setup's mandatory vote binding and the family `goldilocks`.
Its population binding is `goldilocks {S with vote := stock}`. `Statements/Obligations`' contract sets the
outage look-back `η = 12k + 7` and the committee look-ahead `5`; the endpoint and both headline forms cover
every vote binding, including the outage and sleepy shape claims (`docs/decisions.md` §"Committee modelling", §"Trusted surface and Challenge
scope").

| Node | Reference | Definition | Milestone | Lean name |
|---|---|---|---|---|
| — | SPEC §Blocks (the wire format) | the output identifiers and schema (`confirmed` serves available and stable, `finalized` final); the `n`-independent wire forms of an attestation and a vote (the validator index as a number) with their encodings and decodings; a header's protocol data (attestations, votes, support votes) and its decoding; the signed bodies (a vote, an attestation) and the unsigned relay wrapper; the wire objects over the vote binding's kinds | — | `Consensus.Goldilocks.AsChainShape.Out`, `Consensus.Goldilocks.AsChainShape.schema`, `Consensus.Goldilocks.AsChainShape.WireAtt`, `Consensus.Goldilocks.AsChainShape.WireVote`, `Consensus.Goldilocks.AsChainShape.Info`, `Consensus.Goldilocks.AsChainShape.encodeAtt`, `Consensus.Goldilocks.AsChainShape.decodeAtt`, `Consensus.Goldilocks.AsChainShape.encodeVote`, `Consensus.Goldilocks.AsChainShape.decodeVote`, `Consensus.Goldilocks.AsChainShape.encodeInfo`, `Consensus.Goldilocks.AsChainShape.decodeInfo`, `Consensus.Goldilocks.AsChainShape.Body`, `Consensus.Goldilocks.AsChainShape.Wire` |
| — | SPEC §Blocks (signatures: the slot key signs a block, a validator its votes and attestations); CLAIMS G1.5 (`conflicts`) | the canonical objects: an attestation signed by its validator in the `.poll` role, a vote of slot `s` signed by its validator in the vote role `voteRole s` (the `.poll` role at the population binding), a block's header signed by its proposer in its slot's proposer role **carrying** the canonical objects of its payload (`payloadObjs`), so that the engine can release blocks that carry them and a reader's view contains the evidence; the slashing rule `conflicts` (E1/E2 on two canonical attestation objects); the decoders of canonical objects (a received object is processed only in canonical form, anything else dropped) and the node event a received object stands for | — | `Consensus.Goldilocks.AsChainShape.voteObj`, `Consensus.Goldilocks.AsChainShape.attObj`, `Consensus.Goldilocks.AsChainShape.payloadObjs`, `Consensus.Goldilocks.AsChainShape.blockObj`, `Consensus.Goldilocks.AsChainShape.conflicts`, `Consensus.Goldilocks.AsChainShape.decodeBlock`, `Consensus.Goldilocks.AsChainShape.decodeVoteObj`, `Consensus.Goldilocks.AsChainShape.decodeAttObj`, `Consensus.Goldilocks.AsChainShape.canonEvent`, `Consensus.Goldilocks.AsChainShape.delivered` |
| F.3 | SPEC §Blocks (the root is the digest of the content); CLAIMS §Premises (`NoColl`) | the digest from the engine's hash with the genesis root `g`: genesis (no parent) has root `g`, any other block's root is `taggedRoot g (hash header)`, which reserves `g` for genesis; the header's parent reference is `.root` for `g` and `.digest r` otherwise, so a `.digest` parent never names genesis and every processed block is `RootOk` by construction; the digest of a header among those the engine passed; a block's header; the block of a header with its digest | — | `Consensus.Goldilocks.AsChainShape.parentRef`, `Consensus.Goldilocks.AsChainShape.parentRoot`, `Consensus.Goldilocks.Simulation.dgOf`, `Consensus.Goldilocks.AsChainShape.rootOf`, `Consensus.Goldilocks.AsChainShape.headerOf`, `Consensus.Goldilocks.AsChainShape.blockOf` |
| C0.4 | CLAIMS C0.4 (the steps at a public time); SPEC §Model (the engine) | **the shape**: slots of `4Δ_p`, the proposer chosen by the run at each slot (`.sized 1`; `runProposer` names it), everyone in the poll role, no scheduled committee duty (a committee binding supplies only its historical vote kind, its selection and the participation kind), the step order `[poll, poll, pollPropose, propose, poll, poll]` (two polls release the bodies queued since the last tick, so a proposal carries only released objects; the poll proposal step is the node's tick `ac_on_tick` at the public times, a duty so that it runs only awake; the slot proposal is `ac_proposal` with the own `on_block` on release; the first trailing poll runs the FG update `ac_to_fg` then `attest`, the trailing polls drain the tick's vote and attestation); the shape's state (own key, node state `(Σ, 𝒜, Λ)`, the clock, the outbox, the relay queue, the FG update due); emissions as bodies; a handler's result applied; relay queueing; processing a received object and a delivery; recording an own released object; the node's tick; the slot proposal; the FG update; a poll step; the chain of headers to a block; the output chains (`finalized` is `Σ.F`, `confirmed` is `ac_confirmed`); a restart (`durable` is the identity, so everything is durable and the queued bodies are kept; the paper's durable set, CLAIMS §Objects "Durable" (D4: Λ, Σ, the locks and the latest confirmation), is `restore ∘ durable`, through `ac_restart`); the shape | — | `Consensus.Goldilocks.AsChainShape.skeleton`, `Consensus.Goldilocks.AsChainShape.State`, `Consensus.Goldilocks.AsChainShape.emitted`, `Consensus.Goldilocks.AsChainShape.apply`, `Consensus.Goldilocks.AsChainShape.relayIf`, `Consensus.Goldilocks.AsChainShape.processOne`, `Consensus.Goldilocks.AsChainShape.process`, `Consensus.Goldilocks.AsChainShape.recordOwn`, `Consensus.Goldilocks.AsChainShape.nodeTick`, `Consensus.Goldilocks.AsChainShape.propose`, `Consensus.Goldilocks.AsChainShape.fgUpdate`, `Consensus.Goldilocks.AsChainShape.poll`, `Consensus.Goldilocks.AsChainShape.chainTo`, `Consensus.Goldilocks.AsChainShape.outOf`, `Consensus.Goldilocks.AsChainShape.restore`, `Consensus.Goldilocks.AsChainShape.goldilocksShape` |
| — | SPEC §Schedule ("The parameters are these") | the setup (the parameters not fixed by `pub`: the genesis root, `δ_t`, `k ≥ 2` and vote binding); the AC parameters at `pub` with `n ≥ 1` (the committee size from the vote binding); the family's state (a Goldilocks state at every proof of `1 ≤ n`); **the family** at the population binding, `goldilocks {S with vote := stock}` | — | `Consensus.Goldilocks.AsChainShape.Setup`, `Consensus.Goldilocks.AsChainShape.Setup.params`, `Consensus.Goldilocks.AC.ACParams.pub`, `Consensus.Goldilocks.AsChainShape.Blk`, `Consensus.Goldilocks.AsChainShape.PubState`, `Consensus.Goldilocks.AsChainShape.goldilocks` |
| — | not in SPEC (its committee of every slot is `V`); `docs/decisions.md` §"Committee modelling" | **the vote binding**: its signing kinds with their public selection, the participation kind, and nonempty selections; the vote role of a slot (`.poll` without a participation kind, `.duty s k` with kind `k`) and the committee size (`n`; `min m n` for `.sized m`; `\|keys\|` for `.fixed keys`); the population binding (no kind) and the committee constructor (the one vote kind, selected by a public selection); the per-candidate role (a canonical vote of slot `s` in `voteRole s`, every other body in its duty's role); the installed permission (`mayVote s = p (voteRole s)` from the own-role membership `p` at `init`, for a committee binding only); **the family at a vote binding** supplied by the setup; a slot dictionary bound to the run's selection of the vote role | — | `Consensus.Goldilocks.AsChainShape.VoteBinding`, `Consensus.Goldilocks.AsChainShape.VoteBinding.voteRole`, `Consensus.Goldilocks.AsChainShape.VoteBinding.committeeSize`, `Consensus.Goldilocks.AsChainShape.stock`, `Consensus.Goldilocks.AsChainShape.VoteKind`, `Consensus.Goldilocks.AsChainShape.committee`, `Consensus.Goldilocks.AsChainShape.VoteBinding.candidateRole`, `Consensus.Goldilocks.AsChainShape.VoteBinding.installVote`, `Consensus.Goldilocks.AC.CommitteeDict.BindsSel` |
| C0.4 | CLAIMS table "Claims nodes by module", Refinement row ("the engine simulates the node (C0.4 kept)") | the vocabulary of the simulation: the honest keys of a run; the node's digest in a run; the shape's state at an engine cut; the time of the node's last tick or restart; an object released at its emission time (`ReleasedFrom`, including delivery-time votes); an admitted object relayed in a wrapper at that exact admission time (`RelayedFrom`, even at the horizon, without a future-awake escape); the node cuts of a delivery (`DeliverSeq`: one group per canonical object, none for a dropped one or for a canonical one whose handler makes no cut, a future-slot block) | — | `Consensus.Goldilocks.Simulation.honestKeys`, `Consensus.Goldilocks.Simulation.digestOf`, `Consensus.Goldilocks.Simulation.stateAt`, `Consensus.Goldilocks.Simulation.lastClock`, `Consensus.Goldilocks.Simulation.ReleasedFrom`, `Consensus.Goldilocks.Simulation.RelayedFrom`, `Consensus.Goldilocks.Simulation.DeliverSeq` |
| C0.4 | CLAIMS table "Claims nodes by module", Refinement row; C0.4; F.5 (run) | **the engine simulates the node**: a growing-fault `GoldilocksRun` at the engine's digest for the keys honest at each time and a monotone cut map `ι` (from `0`) with: the node state inside the shape's state agrees at every engine cut at which the reader is honest; the clock is the last tick or restart; a tick at a public time is the node's tick with the engine's input (the encoded mempool), one group, a tick at a non-public time has no cut; a delivery is the groups of its canonical objects in order; a restart is a restart group; every labelled node cut is in an engine event's range; for a key honest at that time, awake agrees up to the spec's horizon clamp; for a node honest at the cut's time, own blocks are released at their proposal time, votes and attestations from their emission, and admitted blocks and attestations relayed; a vote such a node emits, or newly admits to its pool from a vote message or a block, is forwarded in a poll envelope that the engine event containing that cut sends and first releases (`vote_forwarded`); every valid run (`ExecutionValid`) has one, under growing faults from the engine's own starts (`SimulatesAt`) | Simulation | `Consensus.Goldilocks.Simulation.SimulatesAt`, `Consensus.Goldilocks.Simulation.simTraceAt_simulates` |
| — | CLAIMS §Outputs | the chain trace reads the shape's outputs of the node state at the shape's clock | Simulation | `Consensus.Goldilocks.Simulation.ReadIsOut` |
| NoColl | CLAIMS §Premises (`NoColl`); F.3 | tagged roots make `GenesisFresh` unconditional; **`NoColl` transport**: a valid engine run with no observed hash collision gives `NoCollRun` over its canonical trace, not arbitrary simulation witnesses; the engine run and provenance suppliers it uses are proved (no `sorry` remains under `Lemmas/Simulation`) | Simulation | `Consensus.Goldilocks.Simulation.GenesisFresh`, `Consensus.Goldilocks.Simulation.noCollRun_simTraceAt` |
| G1.5 | CLAIMS G1.5 (targets `nonFraming`, `finalized_accountable`) | (a) `conflicts` holds exactly of the canonical objects of two `slashable` attestations; (b) every attestation carried by a block held by a node honest at its engine cut is in that node's view as its canonical object; (c) in a valid run whose canonical trace has `NoCollRun` (from no observed collision, `noCollRun_simTraceAt`), two finalized reads of nodes each honest at its own engine cut are compatible or at least `2q − n` validators are slashable on the two views together (the run-level G1.3; the evidence is the two whole views, as in the generic L0 `convicts`, so (c) is weaker than G1.5, which takes the attestations included on the two chains; a chain-restricted form would be a separate statement); `nonFraming` is the generic `System.NonFraming` of the compiled family (Lemmas `sysOf_nonFraming`) | Simulation | `Consensus.Goldilocks.Simulation.ConflictsIff`, `Consensus.Goldilocks.Simulation.held_att_in_view_at`, `Consensus.Goldilocks.Simulation.final_accountable_at` |
| — | CLAIMS §"The obligations endpoint" | **Goldilocks meets the obligations**, the concrete proved endpoint: every setup (at its vote binding) and assumption set (`fgSlots ≥ 2`, `3·fgSlots ≤ δ_t`) meets `ShapeObligationsAs .ebbAndFlow` on every run, growing faults included, with adequacy and growth realizability. Available and stable alias `confirmed`; `Consensus.Goldilocks.Obligations.schema_matches_ebbAndFlow` checks the exact profile. The contract keeps the standard thresholds, `ahead = 5`, `η = 12k + 7`, proposer `hold = 1`, arming lag `4k + 6`, outage budget `4k − 5`, recovery delay `9`, catch-up `19`, committee look-ahead `5`, and the established latency and heal bounds. `Consensus.Goldilocks.Obligations.Test.Contract.meetsObligations_realizable_small` instantiates the endpoint at a small population-binding setup and supplies its active regimes on five validators; `Consensus.Goldilocks.Obligations.Test.Contract.not_obligationsAs_bft` and `Consensus.Goldilocks.Obligations.Test.Contract.not_obligationsAs_available` reject the other profiles even on constant faults | Obligations | `Consensus.Goldilocks.finalWindow`, `Consensus.Goldilocks.ContractAssumptions`, `Consensus.Goldilocks.ContractCoefficients`, `Consensus.Goldilocks.goldilocksContract`, `Consensus.Goldilocks.contract_coefficients`, `Consensus.Goldilocks.MeetsObligations`, `Consensus.Goldilocks.Growing.meets_obligations` |
| — | CLAIMS §"The obligations endpoint"; review statement `ObligationsSufficient` | **Goldilocks is correct**: every setup (at its vote binding), assumption set and finite validator type gives `CorrectProtocol` at `goldilocksContract A (contract_coefficients S A)`, with adequacy and growth realizability, conjoined with the contract's `OptimalFaultTolerance`. This composes `MeetsObligations` (whose slashing-protection obligation is `Simulation.guardIdle`) with `ShapeObligations.correct`; it is the certified headline | Obligations | `Consensus.Goldilocks.GoldilocksCorrect`, `Consensus.Goldilocks.goldilocksCorrect` |

Modelling choices (`docs/decisions.md` §"Goldilocks model choices", the entries on the chain shape, the simulation and the obligations):

- **The wire format and the digest are the refinement's.** composition.tex fixes the signatures and that the root is
  the digest of the content, not an encoding; the refinement chooses an `n`-independent encoding (the family fixes
  one body type for every parameter set), canonical objects, and a digest from the engine's hash with the genesis
  root as a parameter (the engine hashes only headers, so genesis, which has none, keeps its root; every other root
  is `taggedRoot g (hash header)`, which never equals `g`, so a `.digest` parent never names genesis and `RootOk`
  holds of every processed block by construction).
- **Blocks carry their payload's objects.** The engine releases an object only if it has seen everything it
  carries, and a reader's view is the closure of what it saw; carrying the canonical attestation and vote objects
  makes G1.5 (b) hold (the evidence is in the view) and lets a node carry on votes and attestations it saw. A
  delivery processes what a block carries only when the node accepts the block (`delivered`, `Refuses`): no handler
  runs for what a block-shaped object carries when it fails the wire checks, is of a future slot or is refused by
  the FG (SPEC `shared/composition.tex` §Blocks).
- **The node's tick is a duty, not the clock.** The engine's `clock` runs while asleep and only keeps the time; the
  spec's tick runs only awake (`tick_of_awake`), so it is the poll proposal step at the public times. The release
  of queued bodies is the shape's own, through poll steps; the two leading polls make a proposal carry only
  released objects (the spec has no release step).
- **The network premises' transport.** The engine reads an admission as an instantaneous send
  (`SendOrAdmitAt`); the deadlines and the services the obligations proof uses (the direct committee-aware route;
  the whole-run transports were retired unproved) are in the Regimes section's note "Network model vs the spec's
  premises".
- **The proposer selection is the run's.** The generic skeleton's proposer selection is per slot
  (`proposerSel : Slot → SelSpec n`); the Goldilocks skeleton sets it to `.sized 1` at every
  slot (the runtime has no proposer schedule), so a valid run selects one proposer
  per slot, named by `runProposer` (kind (a) witness `selValid_proposer`,
  `ConsensusLeanTest/Goldilocks/Refinement/Simulation.lean`; `selValid_exists` shows `SelValid` is satisfiable).
- **The simulating run is built from the engine run.** The simulation proof
  (`Lemmas/Simulation/`) does not choose the node run existentially: every event of an honest node is replayed
  through `Node.exec` on the node state the engine holds before it, and the handler's cuts with their post-states
  are the trace's cuts (`simTrace`); the cut map counts the cuts of the earlier events (`cutMap`). The trace's awake
  function is the environment's clamped to `[0, ∞)` and to the trace's horizon, so `awake_to` and
  `awake_in_horizon` hold by construction. The steps are named theorems, all proved: the shape's pure facts (`Shape`:
  the decoders invert the canonical objects, `conflicts` is E1/E2, `protects` passes blocks and votes), the engine
  side (`Steps`: the node state across each event, the clock, at most two bodies pending at a tick, a proposal
  carries only released objects, the digests cover a block's header), and one theorem per field of `GoldilocksRun` and `SimulatesAt` over the trace (`Run`); `simTraceAt_simulates`
  assembles them under growing faults (`Lemmas/Growing/Simulation/Simulates`).
- **The Baseline target is archived** ([`archive/consensus-lean-baseline`](https://github.com/ethlabs-org/verified-consensus/tree/79cdddc8e8e4c981211076da0ab1e7ee0bac1a25/archive/consensus-lean-baseline)): no Baseline row is instantiated at the
  refinement family. The milestone statements are stated directly over `compiled (goldilocks S)`.

## Exclusions

What the model leaves out, and why. Generic exclusions (static adversary, equal weights, one `Δ`, no
responsiveness claim, no transaction validity, …) are in `docs/definition.md` §"Scope". Goldilocks-specific ones are recorded where
they apply: each section's "Not transcribed" and modelling notes, and CLAIMS §"Lean status" (its notes give the
premises, read points and quantifiers where the Lean differs from the claims).
