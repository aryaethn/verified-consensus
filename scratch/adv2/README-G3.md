# adv2: the G3 sampling gap (`HonestProposerPaid`)

Base `950dd19bc` (merged into `work/epbs-m4-adv2`). Fixtures: `scratch/adv2/G3Sampling.lean`.
Check: `lake lean scratch/adv2/G3Sampling.lean` (no errors or warnings). Scratch only.

## Verdict

The gap is real. There is a run that satisfies every premise of `HonestProposerPaid` and
falsifies its first conclusion, `paymentCount n ≤ (eventualKeys ep r B).card`. Its decisive
local steps are checked against the Spec functions. The run as a whole is argued; there is no
kernel-decided `Valid` run like HK (see "Not built"). A3's candidate premise excludes the run,
and the step it excludes is checked.

## The run

- **Validators.** Two, `p` and `w`. Both are honest and awake throughout, the network is
  synchronous, and nothing is faulty. Set `headSeats = ptcSeats = 1`, with `collateral w ≥ 1`.
- **Selection** (`.sized 1`, admissible):
  - `c1(1) = c1(2) = c1(3) = {w}`;
  - `ptc(1) = {p}`;
  - `proposer(1) = w`, `proposer(2) = proposer(3) = p`.
- **Slot 1.**
  - `w` proposes `P` (root 1), which binds genesis EMPTY. The builder is `p`, with digest 7.
  - `p` releases `P`'s envelope, and it reaches `w`. `p` records its own sample (`recordOwn`).
  - **No observation of `P` is ever delivered to `w`.** Observations are not `Networked` and
    nobody releases them. Only `Admissible`/`ServiceR` would owe one, and G3 does not assume
    `Admissible`.
  - `w` casts the origin vote `⟨P, PENDING⟩`. `p` signs PTC YES.
- **Slot 2.**
  - `p` proposes `B` on `⟨P, FULL⟩`; the builder is `w`, with bid value 1.
  - At `w`, `B` is a missing dependency, so it stays pending forever. `w`'s status step at `P`
    is EMPTY, and its vote is `⟨P, EMPTY⟩`, root 1 ≠ `B`.
  - `p` is not a slot-2 seat (`mayHead` is false), so it casts no HEAD vote.
- **Slot 3.**
  - `p` (ready) takes EMPTY at `P`, because `w`'s EMPTY vote decides the older split, and
    proposes `C` on `⟨P, EMPTY⟩`.
  - `w` admits `C` (it binds EMPTY, so there is no dependency) and votes `⟨C, PENDING⟩`.
  - `C` is regular-confirmed at `ts 3 + 2Δ ≤ t + 14Δ` by the ready reader `w`.
- **Result.** No key of `c1(2) = {w}` ever signs a HEAD vote for `B`. So
  `(eventualKeys B).card = 0 < 1 = paymentCount 1`. `releaseCount 1 ≤ heldHeads` fails too.

## Premise by premise

| Premise | Status |
| --- | --- |
| `Valid`, `¬Excuse` | Argued. Unsigned observations are delivered (as in HK) or not at all; `Valid` constrains only signed parts. |
| `Proposed ep r i B` | Argued: `p`'s tick at `ts 2`. |
| `ReadyRead p t` | Argued: `p` has been awake since 0. If the catch-up clamp at small t is a concern, shift every slot by a constant. |
| `AlignedStart B.slot` | Argued. Healthy from gst ≤ t−Δ, all seats ready, and the signed `seen` sets agree. The pins agree: same frame `{G, P}`, the same fast lock `⟨P, PENDING⟩` from `w`'s origin vote at both nodes, and the same anchor. Observations are unsigned and are not pinned. |
| `HeadFaultBound _ 5 (t+Δ)` | `5·0 < 1`, decided in `payment_fails`. |
| Unique slot-2 wire proposal | Argued: honest `p` signs one proposal. |
| `B.proposer ≠ builder`, `value ≤ collateral` | By choice: `p ≠ w`, and 1 ≤ `collateral w`. |
| `HonestRead receiver cutoff`, `TimelyIngress` | Vacuous: no honest key releases a HEAD vote for `B` by `t + Δ`. Take receiver `w`. |
| `Proposed j C`, slot 3 ≤ 2 + 2, `ReadyRead (C.proposer)` | Argued, and `older_empty_at_c` is checked. |
| `C` confirmed by `t + 14Δ` at a ready reader | Argued: `w`'s walk at slot 3 is EMPTY at `P` (same step as `older_empty_at_c`), then `C` as a current-slot child; regular confirmation with one of one participant. |
| Backing antecedent | Vacuous, for the same reason as `TimelyIngress`. |

**Checked steps** (`G3Sampling.lean`):

- **PTC counts.** `ptc_proposer_yes` and `ptc_seat_no` are the actual `ptcCount` values the
  proposer reads (decided, n = 2). `directMajority_yes` and `not_directMajority_no` follow.
- **A3 point 1, FULL beats the EMPTY tie.**
  - `proposer_full`: slot-1 votes are origin `⟨P, PENDING⟩`, so `e = f = 0`
    (`score_full_origin`, `score_empty_origin`). `chooseStatus` returns FULL through
    `directMajority`, whatever EMPTY's viability.
  - Control, `proposer_empty_of_absent`: if the slot-1 PTC seat lacks the sample and signs NO,
    the same proposer takes EMPTY. So the run needs the YES majority of slot `s−1`'s PTC to come
    from sample holders who are not honest `c1(s)` seats. Here that is the proposer itself, which
    is also `P`'s builder.
- **The seat.**
  - `seat_not_domain_full`: with no observation of root 1, `⟨P, FULL⟩` is in no walk domain.
  - `seat_empty`: the status step is EMPTY under any PTC count.
  - `seat_missing_dependency`: an item binding `P` FULL is deferred.
- **A3 point 2, no accidental signer.** `c1(2) = {w}` and `w` never holds `B`. The proposer is
  not seated. With the proposer seated (n = 2), its own vote is one key and
  `paymentCount 2 = 2` (`payment_fails`), so the conclusion still fails.
- **A3 point 3, `C`.** `older_empty_at_c`: `p` holds `B` and the sample, yet its slot-3 step at
  `P` is EMPTY (`e = 1`, `f = 0`; `reach_Φ3` shows FULL reaches only `B`'s nodes).

## Candidate premise (A3)

"Every FULL ancestor on B's `refinedPath` is `ReadyPayload`, with its observation strictly
before t+Δ, at each honest `c1(s)` seat at `endCut(t+Δ−1)`." Per seat and ancestor this is
`SeatPremise A Q (t+Δ)`.

- **It excludes the run.** `premise_fails_at_seat`: `w` has no observation of root 1.
- **It closes the step the run exploits.**
  - `premise_ready`: it gives `ReadyPayload Q A.holds A.sampled`, which is the input of both
    `domain` and `missingDependency`.
  - `premise_not_missing`: `B` is not deferred on its FULL parent.
  - Its observation predicate is exactly `tryHead`'s `observed` at `deadline = ts s + Δ`, so the
    timeout retreat does not stop before `⟨P, FULL⟩`.
- **Still argued for sufficiency.**
  - The seat's status step is FULL. With the unique proposal binding FULL (`fullBound`), the
    voter counts PTC relative to the binding. StatusSplit's `voter_follows_full` gives the YES
    majority under Healthy relay (Covers/Backs).
  - The walk then takes `B` as a current-slot child.
  - The remaining counts are lane H's proof.
  - Bare `Admissible` would not suffice: `ServiceR` delivers by max(avail, w)+Δ, which can be
    ≥ t+Δ, and `tryHead` needs an observation strictly before the deadline.

## Not built

- There is no kernel-decided run. HK's symbolic machine (`Machine.lean`) admits a block or
  leaves the state unchanged; it does not model the `pending` list, so a deferred `B` would fail
  `SimOk`.
- A full run needs:
  - a pending-aware `ingestN`/`retry` copy;
  - a three-role selection (HK seats both keys everywhere);
  - a schedule that withholds one observation.
- Estimate: 1.5–3k lines on the HK kit.

## Stock comparison (Goldilocks)

The gap is ePBS-only. It comes from block/payload separation: envelopes and samples.
- **Stock votes need no payload.** `tryVote` (`ConsensusLean/Instances/Goldilocks/Spec/AC/Actions.lean:53-70`)
  walks `getHead` over the viable vote domain. Nothing is gated on a payload.
- **Stock admission needs no payload.** `onBlock` (`Spec/Node/Handlers.lean:30-38`) admits any
  block the FG store accepts. There is no `missingDependency` and no deferral.
- **So a stock honest proposal on its own head reaches every honest seat by Healthy delivery.**
  Stock G3 needs no sampling premise.
- **In ePBS two things add the dependency:**
  - `missingDependency` (`Spec/Family.lean:159`) defers a child that binds an unsampled FULL parent;
  - `AC.domain` (`Spec/AC.lean:130`) keeps FULL out of the walk without a sample.
  Samples are unsigned and never relayed (`Spec/Family.lean:279-290`).
- **The candidate premise restores the stock situation.** It gives every seat what stock delivery
  gives for free: the block the proposer built on.
