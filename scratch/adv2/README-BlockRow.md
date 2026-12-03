# adv2: NetService.block for FULL-binding children

Base `950dd19bc`. Fixtures: `scratch/adv2/BlockRowSample.lean`. Check:
`lake lean scratch/adv2/BlockRowSample.lean`, with no errors or warnings. Scratch only.

## Stock comparison (Goldilocks)

- **The stock block row and relay row** are in
  `ConsensusLean/Instances/Goldilocks/Milestones/Statements/Generic/Obligations.lean:69-77`.
- **Stock acceptance has no payload dependency.**
  - `Store.onBlock` (`Spec/FG/Store/Handlers.lean:59-72`) checks only these things: the root is
    new, the parent is held, the block is F-ancestral, and the FG state transition succeeds.
  - `Node.onBlock` (`Spec/Node/Handlers.lean:30-38`) adds only the future-slot check.
- **ePBS adds the dependency through block/payload separation.**
  - `missingDependency` (`EpbsGoldilocks/Spec/Family.lean:159`) defers a child that binds an
    unsampled FULL parent.
  - The row's statement mirrors stock unchanged (`Statements/NetService.lean`, `block`).
  - So the ePBS-only obligation is to supply the parent's sample in time. Delivery cannot do
    that, because observations are not `Networked` (`Statements/NetService.lean:47`). Only
    `ServiceR` and `SampleSound` can.

## Verdict

No counterexample. Under Healthy + Admissible, `NetService.block` holds for FULL-binding children
in every case the row quantifies over. No restatement and no protocol rule is needed.
`RegimeService.healthy` is not refuted on this row.

## Argument

Let x be honest at τ, with `AcceptAt x τ B` or `OwnBlockAt x τ B`, where B binds P FULL. Let y be
honest at a call at or after `D := max τ g + Δ`.

1. **Availability at `max τ g`.** x holds P's envelope and sample at τ, because acceptance or its
   own walk needed `ReadyPayload`. `SampleSound` gives `avail(P, τ_s)` for x's sample time
   `τ_s ≤ τ`. Clause 2 of `ServiceR` extends it to `max τ g`. This holds whoever P's builder
   is, and whether the sample was injected or recorded by the node itself.
2. **The envelope reaches y by `D − 1`.** x admitted P's envelope at some `e_x ≤ τ`. It was a
   signed object, so it went into x's relay list and was gossiped at that event. PSync delivers
   it by `max e_x g + Δ − 1 ≤ D − 1`. This holds whoever proposed B, because it is x's own relay,
   not a part of B. An honest proposer also carries it inside B, which is S4's route.
3. **The sample reaches y strictly before D.** Apply `ServiceR` clause 3 with `t := max τ g`
   and `w := max g 0`. Under Healthy every honest node is awake on `[max g 0, horizon]`, and
   `d ≤ evtTime j ≤ horizon`. y is honest at d, because faults only grow. `avail_point` gives
   `a = max τ g`. By step 2 and `sample_deadline_eq`, `d = D`. So y has a cut `z < D` with P's
   envelope and a sample receipt.
4. **B is admitted at y before D.**
   - B reaches y by `D − 1`: x relays it (relay row), or x released it as proposer.
   - If B arrives after the sample, it is admitted on arrival.
   - Otherwise it is pending. The sample's delivery runs `process → release → retry`, which
     admits it in that event, so the FG block cut has `evtTime < D`.
   - P itself is accepted at y by the same row applied to x's earlier acceptance of P. This is
     the same induction as stock.
5. **There are no restarts to shift the deadline.** An honest node under Healthy is awake from
   `max g 0` and restarts only on waking. `ServiceR`'s `e₀` uses the final-cut envelope list,
   which a restart keeps.

## The four focus cases

| Case | Status |
| --- | --- |
| Faulty proposer of B, honest acceptor x | Covered by steps 1–4. The envelope comes from x's own relay, not from B's parts. |
| Faulty builder of P, sample injected only at x | Covered. `SampleSound` turns x's sample into availability, and x relays the envelope. |
| Receiver outside ServiceR's awake window | Does not arise under Healthy: honest nodes are awake from `max g 0`, and `w := max g 0`. It would arise only in a regime without full participation, and the Healthy row is the only one that uses this block row. |
| `DrainedAt` without `Admissible` (G3 `HonestProposerPaid`, G4(b) `ProposalReads`, `Statements/Protocol.lean:257`) | `NetService` is a premise there, not derived, so the row is an assumption about the run. It is not vacuous: every Healthy + Admissible run satisfies it (this argument), and G4(a) restricts the system to admissible runs (`EpbsGoldilocksCorrect`, `Statements/Protocol.lean:230`). In non-admissible runs it constrains sample timing, which the premise is entitled to do. |

## Checked

- `sample_deadline_eq`: an envelope at y by `a + Δ − 1` gives ServiceR deadline `a + Δ`.
- `sample_deadline_late` (control): an envelope at y only at `a + Δ` or later gives deadline
  `e₀ + Δ > a + Δ`, which would break the row. Step 2 excludes it, because an honest acceptor
  holds and relays the envelope.
- `avail_point`: `max (max τ g) (max g 0) = max τ g` for `τ ≥ 0`.

## Argued, not checked

- The relay of the admitted envelope (Family `ingest` relay list plus gossip).
- `retry` admitting the deferred child in the sample's event.
- The absence of restarts after `max g 0` under Healthy.
- `HonestBlocks`/F-ancestry for P.

These are lane A's derivation of `RegimeService.healthy` for this row.
