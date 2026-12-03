# P7 spike: `RunCore` for ePBS — NO-GO

Measurement only, not for landing. Base: main `d1421d8ce` (the dump and reuse map are on `8ab93d3c7`;
the two commits between add tests only). AS4 call log: `work/epbs-m4-as4` `fb727c25a`.

## Verdict

**NO-GO.** The GO rule needs both criteria; the adapter criterion fails in every variant, the compile
criterion passes only with three changes beyond the 52 entry lemmas.

| Criterion | Threshold | Measured |
| --- | --- | --- |
| Adapter size | ≤ 1.5k lines | **2.7–4.4k estimated** (about 2.0k at best with F2 code reused); 170-line sketch elaborates |
| Blocked downstream lines compiling unchanged (rows) | ≥ 70 % | **A 50.0 %** (1,303 / 2,608), **B 69.3 %** (1,807), **C 86.4 %** (2,253) |

- **A**: `RunCore` = `Growing.LocalRun` / `Node.LocalRun` with the false fields replaced by
  `cutLawFG`; the 52 entry lemmas either keep their statement (31, `sorry` = re-base or adapter
  proof) or are deleted (21, conclusion false on ePBS).
- **B**: A, and `attest_some` / `attest_none` restated without their AC conjunct (true on ePBS).
- **C**: B, and the downstream lemma `Healing.signed_before_attest` promoted to a `RunCore`
  obligation (true on ePBS by the engine's restart < tick < delivery order; its Goldilocks proof goes
  through `tick_of_attest`, which is false on ePBS).

Library-wide (not only the five rows): A 48.5 %, B 66.9 %, C 84.6 % of 2,730 lines.

## Method

1. **Entry and downstream sets.** From Fable's dump (`main-program-plan-readonly/.amp/in/dump`), the
   blocked lemmas (class ii/iii whose proof closure uses a false field) split into 52 entry lemmas
   that name a false field directly (1,483 lines; 1,415 in the rows) and 121 blocked only through
   them (2,730 lines; 2,608 in the rows). `an/p7.py` reproduces Fable's numbers exactly.
2. **Verdict per entry** (`data/entries.tsv`), read against `Spec/Family.lean` and AS4's
   `Spec/CallLog.lean`: 19 *kept* (re-provable from `cutLawFG` or structural), 12 *obligation*
   (true on ePBS, the adapter must prove them), 2 *restated*, 19 *false*.
3. **Compile measurement** on a local scratch branch (never pushed): edit the two `LocalRun`
   structures, `sorry` the kept/obligation entries, delete the false ones, then build the 43 modules
   holding blocked lemmas and delete every declaration with an error, repeatedly, until the build is
   green (`an/p7edit.py`, `an/loop.sh`; up to 36 rounds, ending with a green `lake build`).
   A downstream lemma "compiles unchanged" if it survives. `data/through.tsv` has the per-lemma result
   for A, B and C; `data/deleted-*.tsv` every deleted declaration. The dependency-graph prediction
   (`an/p7share.py`) and the compile result agree to the line in A and B.

## `RunCore` (`RunCore.lean`, elaborates on main)

Fields: `antitone`, `init`, `cutLawFG`, `proposerCredential`, `time_nonneg`, `time_mono`, `finite`,
`tick_unique`, `tick_of_awake`, the five awake/restart laws, `block_unforgeable`, `att_unforgeable`.
`LocalRun.toRunCore` proves every Goldilocks run is one.

`cutLawFG` is the cut law without the AC post-state. That weakening is forced: ePBS writes
`ac.input` (`clock`), `ac.proposalReceipts` (`noteProposals`) and `ac.declarations` (`ingest`) outside
every AC step, and `Trace.state` changes only at labelled cuts, so a faithful trace must put each side
write into the `post` of the node's previous cut. Consequences: the AC projection is no `ACTrace`
(`ac_projection`, `projAC_state`, `sync_projection` false), and "an FG cut leaves the AC alone" is
false (`attest_some`, `attest_none`).

### Re-check of the seven fields on the call log

| Field | Verdict | Reason |
| --- | --- | --- |
| `cutLaw` | false | side writes above |
| `grouped` | false | `.attest` duty (`acToFG`, `attest`) runs after `.receive` and `.release`, never inside a `Node.exec` tick group |
| `tick_public` | false | an engine tick at every integer time makes an `acTick` cut |
| `phase_order` | false | delivery processing (`.receive` duty) and `recordOwn` cuts sit inside the node's tick event, before other nodes' ticks at the same time |
| `wire` | false | the root hashes the item with `paymentEvidence`, the beacon erases it: no digest function `dg` |
| `msg_unforgeable` | false | bids, envelopes and observations are never AC emissions |
| `block_unforgeable` | kept, needs proof | the adapter gives the own block a nonzero position (after `acProposal`); open edge case: an own block deferred locally but already broadcast |

Two kept fields are doubtful: `tick_of_awake` / `tick_unique` read `TickAt`, a `Node.exec (.tick x
fgDue)` group. At an honest proposer's slot start that group must contain the proposal's `onBlock`
cuts computed without the `noteProposals` and `declarations` writes that ePBS makes in between, so it
cannot be formed there. If they go, about 230 more downstream lines (C) are at risk.

## Adapter (`Adapter.lean`, elaborates on AS4 via `check-adapter.sh`)

Definitions complete (cuts from `eventLog`, side-write absorption through `nextOwn`/`acAfter`,
`trace`), obligations `sorry`. Estimate, calibrated on F2's FG-only adapter (`work/epbs-m2-f2`
`Proofs/FGProjection`, 2,046 lines for 6 of 11 `FGLocalRun` fields):

| Part | Lines |
| --- | --- |
| Trace definitions and characterising lemmas | 250–350 |
| Replay invariant `state_eq` (state before each cut = engine state, side writes included) | 700–1,100 |
| `RunCore` fields (basic 100–150, `cutLawFG` 150–250, awake laws 300–450, ticks 150–300 if true, credential 50–100, `att_unforgeable` 200–300, `block_unforgeable` 150–300) | 1,100–1,850 |
| Obligation entries (12, incl. `FGLocalRun` with F2's 5 open fields), `signed_before_attest`, the 2 restated | 600–1,100 |
| **Total** | **2,650–4,400** (≈ 2.0k at best if F2's indexing, FG replay and coherence are generalised) |

## Re-base cost (if it were done)

- New `RunCore` + `toRunCore` (≈ 120 lines, written); 19 kept entries re-proved over `RunCore`
  (464 lines in the rows today); 12 obligations + `signed_before_attest` become fields or
  hypotheses; 2 restated.
- 369 declarations in 194 modules call a blocked lemma directly: each needs `.toRunCore` or a
  delegate-in-place corollary under the old name.
- The 43 modules holding blocked lemmas have a reverse cone of **623 modules (126k lines)**: a path
  change rebuilds all of them and needs a `full` run. Delegation in place is still unverified (D3
  canary).
- In C, 19 downstream lemmas (355 lines) still fail and need ePBS twins or stay Goldilocks-only.
- Gain: C makes ≈ 2.2k blocked lines plus the ≈ 3.0k (iii)-ok lines applicable to ePBS, but only
  through a ≥ 2k-line adapter.

## Files

`RunCore.lean`, `Adapter.lean`, `check-adapter.sh`; `data/entries.tsv` (52 entries with verdict and
reason, 121 downstream), `data/through.tsv`, `data/deleted-{A,B,C}.tsv`, `data/through-deps.json`;
`an/` the scripts (run from a copy of Fable's `an/` with `../dump` and `../snap` linked).
