# ePBS Goldilocks: adversarial checks of frozen rows and premises

Four checks of whether a frozen ePBS statement or premise can fail on a valid run, each with a stock
Goldilocks comparison. Fixtures are scratch files under `scratch/adv2/` (not imported, not part of the
build); check one with `lake lean scratch/adv2/<File>.lean`. Each section says what is kernel-checked
and what is argued.

| Section | Verdict | Fixtures |
| --- | --- | --- |
| 1. `Correct.Persists` across FG cache changes | No counterexample; exclusion argument E1–E5 | `PersistsFGViability.lean` |
| 2. G3 sampling | Gap: a run meets every premise and fails `paymentCount n ≤ eventualKeys`; a seat sampling premise excludes it | `G3Sampling.lean` |
| 3. Sleepy `Extension` at stored-clock boundaries | No refutation; three-case resolution lemma | `SleepyExtension.lean`, `ExtensionViability.lean` |
| 4. `NetService.block` for FULL-binding children | Holds under Healthy and `Admissible` | `BlockRowSample.lean` |

## 1. FG viability across cache changes in an outage run (`Correct.Persists`)

Check: `lake lean scratch/adv2/PersistsFGViability.lean` (passes with no warnings; a perturbed
`decide` expectation fails, so the fixtures are evaluated).

### Verdict

No counterexample to `Correct.Persists`. The FG withholding mechanism (`G4aRejection/FGWithhold`,
`WithholdPrefix`) cannot move `a`'s line out of the viable tree inside an `OutagePolicy` run.
To do so it needs honest FG rows naming an entry that is refined-incompatible with
`a = confirmedRead r x T`. Such rows need an honest FG source (a live fast-lock ancestor, via
`toFG`) that is refined-incompatible with `a`. The persists premises exclude that source, by the
same lock argument the outage proof must make anyway. No FG-height premise is needed for
`persists`.

**Why G1/G3 differ.** G1/G3 read a block B proposed after GST under Healthy. Honest rows signed
before GST, from asynchronous views, can name a sibling of B's line. Nothing confirmed earlier
constrains them, so `FGDrained` is needed. For `persists`, `a` is confirmed at T under
`SyncUntil b₀`, which is synchronous from time 0. Every honest fast lock before b₀ is then
comparable with `a` by event safety, and the outage counts keep that true through the outage.

### The mechanism, run in the persists geometry (`PersistsFGViability.lean`)

n = 4, q = 3, δt = 6, validator 3 faulty (2f < n, as θ = 1/2 η-sleepy gives). A enters height 2.
B is `a`'s block. Honest 0 and 1 sign the height-2 target A, which is on `a`'s line. Faulty 3
withholds its own A row.

| Theorem | What it shows |
| --- | --- |
| `d_justifies_online_entry`, `dEmpty_justifies_online_entry` | The withheld share completes the quorum on a faulty block D off the line: a sibling of B, or an EMPTY child of B. `hmax` becomes 3, but the justified entry is A, which is on the line. |
| `b_viable_after_d` | In that store, B (height 2) stays viable through `Anc J B`. |
| `d_rejects_online_rows` | D's chain refuses rows that name an on-line entry. |
| `d_faulty_only`, `d_one_honest`, `d_two_honest` | D's chain rises only with two honest rows that name D. |
| `d_timeout_faulty_only` | The timeout arm behaves the same. |
| `createAtt_names_source_entry` | Every honest row, target or timeout, names its source's entry `(σe.h, σe.Th)`. A timeout cannot be pointed at a foreign entry. |
| `quorum_has_honest` | If q ≤ \|Q\| and 2\|F\| < n, then Q has a signer outside F. |
| `line_keeps_viable` | Store geometry, below. |

`line_keeps_viable` defines `Full X` as "X is on the FULL side strictly above B", closed upward,
and `Good X` as `Anc X B ∨ Full X`. It assumes that heights are monotone along `Anc`, that
`hj < hmax`, and that `J ∈ tree` with `σ(J).h = hj` and `Good J`. It also assumes that either
`hmax ≤ σ(B).h`, or some `hmax` carrier W has a good floor entry E with `E ⪯ W` and
`σ(E).h + 1 = hmax`. Then `IsViable B` holds, or some `Full X` in the tree is viable.

### Lemmas for the outage proof (in proof order)

- **E1. Refined source invariant.** Take every attest call by a node honest at it, in a run with
  the `OutageReadPoint.protection` premises. Its `toFG` source x is the deepest domain ancestor
  of a live fast-lock target with `slot ≤ l.slot + 2`. Claim: x is `CompatibleNodes`-comparable
  with `a`. Only **fast** locks matter. Slow locks at polluted labels may be incompatible, but
  `toFG` filters on `l.fast`. `live` only retreats to an ancestor, which keeps comparability.
  Fast locks come from `optimistic` (target = the `optimisticSelect` result) and from `regular`'s
  `f` (target ⪯ the `getConfirmation` result, with ≥ c/2 support).
  - **E1a: locks formed at cuts ≤ endCut b₀.** Each fast-lock target is a `ConfirmedEvent` or an
    ancestor of one. Prefix-local `EventSafety` (a `PrefixAgreement` invariant)
    makes it comparable with every event. `OutputProvenance` gives `a ⪯` an event or
    `a ⪯ F`. Then `RunExtends.total` on the ancestors of one node closes the case.
  - **E1b: labels j₀ ≤ m < r (polluted).** An incompatible target y has no supporting vote from
    pre-b₀ voters of slots in (σ, j₀+k] or from holders, since all of those extend `a`. So its
    support is at most `|K∩(faulty ∪ W)|`, which is < c/2 by `cover_sizes`. That is below both
    the c/2 and the 3c/4 thresholds. Regular gates at labels ≤ j₀ evaluated after b₀ count only
    early support before `ts j₀ + 2Δ ≤ b₀`.
  - **E1c: labels ≥ r.** Restored honest votes extend `a` (`restored_head_extends`), so
    incompatible support is at most the faulty count, which is < c/2 by the committee bound.
- **E2. Rows name compatible entries.** By `createAtt_names_source_entry`, an honest row names
  an entry E ⪯ beacon(x). With E1: if x ⪯ a, then `Anc E B`. If x ⪰ a, then E ⪯ B or E is on
  the FULL side strictly above B (it lies between B and beacon(x) on a chain whose B-child binds
  FULL). So `Good E`.
- **E3. Quorums carry an honest row.** Every justified entry (`J`) and every floor entry passed
  by justification or timeout has ≥ q rows from distinct signers that name it (`validAtt`).
  With 2f_t < n at the read time t (EtaSleepyOn with θ = 1/2), `quorum_has_honest` gives a row
  signed by a validator honest at t. Unforgeability then gives an honest attest call (F2/A).
  The same holds for a validator compromised after signing, since E1 is about the call.
- **E4. Geometry.** Apply `line_keeps_viable`. The store invariants it needs are monotone
  heights, `σ(J).h = hj`, `hj < hmax`, and that the `hmax` carrier and its floor entry are in
  the tree. Goldilocks has these as `Store.cache_invariants` and `Healing.hj_lt_hmax`.
- **E5. Back to the refined domain.**
  - If B is a viable head, `⟨B,FULL⟩ ∈ domain` still needs `ReadyPayload`. That is the FULL
    witness obligation of the outage proof; it is AC, not FG.
  - If a `Full X` is viable, B's child on X's chain binds FULL and lies in the viable tree.
  - F: the store sets F only to some X with `Anc X J`. So `Good F` (the ancestors of J form a
    chain). Either F ⪯ B, or F is on the FULL side, which gives root cover
    `RunExtends a ⟨F.root,.pending⟩`.

### What would break it

- An honest attest call whose source is refined-incompatible with `a`. That is a failure of E1:
  a fast lock formed against the counts, or an event-safety failure before b₀. That would be a
  finding against `sleepySafe`/the sleepy invariant or the outage counts, not a missing FG premise.
- 2f ≥ n at a read. This is excluded by θ = 1/2.

### Stock comparison (Goldilocks)

ePBS mirrors stock here; nothing differs.
- **Sources.** Stock FG sources are blocks of the viable tree under a live fast lock with
  `slot t ≤ l.slot + 2` (`ConsensusLean/Instances/Goldilocks/Spec/AC/Actions.lean:113`).
  ePBS's `toFG` uses the same fast-lock filter on refined nodes (`Spec/AC.lean:401`).
- **Outage.** The stock outage proof makes the same argument. Its invariant carries
  `sources` (`Lemmas/Growing/Outage/Defs.lean:284`), every source compatible with P.
  `rows_sourced_by` (`Lemmas/Growing/Outage/Sources.lean:66`) and `above_of_hi_height_at`
  (`Lemmas/Growing/Outage/S5Geometry.lean:46`) turn that into FG height geometry.
- **E1–E4 are the refined-node mirror of those three.** The ePBS-only part is E5's FULL-witness
  step: payload separation, so FULL needs an envelope and a sample.

## 2. The G3 sampling gap (`HonestProposerPaid`)

Fixtures: `scratch/adv2/G3Sampling.lean`.
Check: `lake lean scratch/adv2/G3Sampling.lean` (no errors or warnings).

### Verdict

The gap is real. There is a run that satisfies every premise of `HonestProposerPaid` and
falsifies its first conclusion, `paymentCount n ≤ (eventualKeys ep r B).card`. Its decisive
local steps are checked against the Spec functions. The run as a whole is argued; there is no
kernel-decided `Valid` run like the Healthy kit's run HK (`ConsensusLeanWitness/EpbsGoldilocks/Healthy`; see "Not built"). The candidate seat premise excludes the run,
and the step it excludes is checked.

### The run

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

### Premise by premise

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
- **FULL beats the EMPTY tie.**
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
- **No accidental signer.** `c1(2) = {w}` and `w` never holds `B`. The proposer is
  not seated. With the proposer seated (n = 2), its own vote is one key and
  `paymentCount 2 = 2` (`payment_fails`), so the conclusion still fails.
- **`C` builds on EMPTY.** `older_empty_at_c`: `p` holds `B` and the sample, yet its slot-3 step at
  `P` is EMPTY (`e = 1`, `f = 0`; `reach_Φ3` shows FULL reaches only `B`'s nodes).

### Candidate premise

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
  - The remaining counts are part of the G3 proof.
  - Bare `Admissible` would not suffice: `ServiceR` delivers by max(avail, w)+Δ, which can be
    ≥ t+Δ, and `tryHead` needs an observation strictly before the deadline.

### Not built

- There is no kernel-decided run. HK's symbolic machine (`Machine.lean`) admits a block or
  leaves the state unchanged; it does not model the `pending` list, so a deferred `B` would fail
  `SimOk`.
- A full run needs:
  - a pending-aware `ingestN`/`retry` copy;
  - a three-role selection (HK seats both keys everywhere);
  - a schedule that withholds one observation.
- Estimate: 1.5–3k lines on the HK kit.

### Stock comparison (Goldilocks)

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

## 3. Sleepy `Extension` across stored-clock changes

Fixtures: `scratch/adv2/SleepyExtension.lean`. Its first part is a copy of two local AC boundary
fixtures, `stored_clock_cutoff` (clock 55 → 56) and `stored_clock_expiry` (clock 79 → 80), with
their private leaf-frame lemmas; section `Adv2` adds the checks below. Check: `lake lean scratch/adv2/SleepyExtension.lean`, with no errors or
warnings.

### Verdict

- **No refutation of frozen `SleepyLayer1.Extension`.** Neither boundary fixture is a ReadyCut
  pair of a valid Sleepy run. Each needs the current split's resolved votes to go against the
  record, and the Sleepy committee bound plus the vote invariant exclude that. This is checked as
  controls and argued at run level.
- **The exclusion has one obligation that is not yet discharged: resolution at the head switch.**
  Every honest current-slot HEAD target passing the read must be in the ready reader's frame by
  `ts s + 2Δ`.
- **One run shape is not excluded by my argument and is not built:** a late old-slot faulty block
  reached through an FG-non-viable parent (see "Residual"). It is a candidate, not a refutation.

### Checked (Lean)

- **`honest_current_keeps_full`.** Same state as `stored_clock_cutoff`, at clock 56. The only
  change is the slot-3 seat's vote, which now extends the FULL record. The head and the tip stay
  `⟨B, FULL⟩`.
- **`honest_late_keeps_full`.** Same state as `stored_clock_expiry`, at clock 80, after the FULL
  lock expires. The anchor falls back to PENDING, but with a FULL slot-4 vote the head and the tip
  stay FULL.
- **Both boundary fixtures run in a one-validator world.**
  - Committee size is `min 1 headSeats = 1`. A nonempty committee needs ready > θ(ready +
    faulty), so under Sleepy the only seat is honest and ready.
  - The record `⟨B, FULL⟩` is an event (`record_origin`). The sleepy invariant's `V_s` says
    every honest slot-s HEAD extends each event of a smaller label.
  - So the seat's slot-3 (or slot-4) EMPTY vote that drives both flips cannot occur. The
    controls show that the vote the protocol actually casts keeps the read.
- **`headStamp_top_of_absent`.** A held vote whose target root is not in the reader's frame has
  stamp `⊤`. It is a participant but never support.
- **`unresolved_vote_drops`.** Take an older split whose parent is a viable head, and a view whose
  only vote is held but unresolved. If EMPTY is viable, the split is EMPTY with no faulty vote at
  all. This is the residual mechanism, at the step level.

### Argued: why Extension holds at the two boundaries

Take ready cuts i ≤ j, with x the read at i (record ⊓ head) and x above F.

- **A live lock at or above x at j.** The walk starts above x's splits, so the head extends x.
  This covers every cut until the covering locks expire. The regular tick at `ts s + 2Δ` can renew
  them: fast with c/2 support, or slow from saved rows.
- **No covering lock: the walk re-decides each split on the path to x.**
  - Before `ts s + 2Δ`, the slot-(s−1) view is used; after it, the slot-s view.
  - In either view, every ready seat of that slot voted by `ts + Δ` (`tryHead` deadline tick)
    and is held by `ts + 2Δ − 1` (`PSync 0`, strictly before `a + Δ`).
  - By `V_s`, honest votes extend x. Faulty seats are fewer than ready ones. Even counting
    non-ready honest voters as participants, f > e and 2f > participants. So every split on the
    path keeps x's status, *provided the honest votes are resolved* at the reader.
- **Resolution needs the reader to hold each target block.** That means every FULL edge above x on
  the target's path must be sampled at the reader by then.
  - **Fresh edges** (child at s, parent at s−1) are PTC-gated. Ready PTC > faulty, so a FULL
    choice needs an honest YES at `ts(s−1) + 2Δ`. That gives availability (`SampleSound`), and the
    YES voter relays the envelope. ServiceR then gives the reader's sample by `ts s − 1`.
  - **Older edges whose parent is a viable head** need an honest slot-(s−1) FULL majority. Those
    voters sampled before `ts(s−1) + Δ`, so the reader samples by `ts(s−1) + 3Δ − 2 < ts s`.
  - Viability passes from x's beacon to its descendants in the tree (heights are monotone and
    `Anc J` is inherited), so every edge above a viable x is one of these two kinds.

### Residual (not excluded, not built)

- **Shape.** x = `⟨B, FULL⟩`, B in the viable tree. On the honest slot-s path above x there is a
  FULL edge from an old block X whose parent is not an FG-viable head. X is a faulty proposal of an
  old slot, released late, so the slot-(s−1) voters never split it.
- **How the slot-s voters cross X.**
  - They enter X because their beacon step takes any child when the parent is not a viable head.
  - They choose FULL at X with `e = f = 0` (`¬parentViable`).
  - They hold X's envelope and sample only shortly before `ts s + Δ`.
  - They vote for a child D of `⟨X, FULL⟩`.
- **At the reader.**
  - The relayed envelope arrives by `ts s + 2Δ − 2`. The ServiceR sample deadline is up to
    `ts s + 3Δ − 2`, which is later than `ts s + 2Δ` for Δ ≥ 3.
  - So D is a missing dependency at `ts s + 2Δ`, and the honest votes are unresolved.
  - With no covering lock (expired, and regulars cannot renew without early resolved support),
    one faulty `⟨B, EMPTY⟩` vote, or none if B's parent is viable (`unresolved_vote_drops`), turns
    B's split EMPTY. The read drops below x until the sample arrives.
- **Unverified ingredients:**
  - FG heights that make Y non-viable while x stays in the viable tree (`AnchoredFrames`);
  - the late old-slot release being admitted;
  - no lock renewal for k slots at a ready reader;
  - the committee bound with one faulty seat.
- **If it closes, the field is `SleepyLayer1.Extension`.** The narrowest repairs are protocol
  rules, not premises:
  1. count a held vote whose target is pending only on a sample as support of its resolved
     ancestor;
  2. or keep the previous-slot view at a split until the current votes resolve.
  - A premise would have to be an extra ServiceR deadline, which is not on `Admissible`'s current
    shape.

### Update: the candidate does not close

I set out to build the residual as a run. Ingredient 1, a non-viable parent above the read, turns
out to be infeasible under the invariants that the sleepy invariant proves first from Extension's own premises:
EventSafety, `V_s`, and fast-lock provenance. So the run cannot be built, and no repair is needed.

- **Honest FG rows name entries at or below the top event.**
  - An honest row names the entry of its source (`createAtt_names_source_entry`).
  - The source is `beacon x`, where x is at or below a live fast-lock target.
  - A fast-lock target is an optimistic result, which is an event, or regular's `f`, which is at
    or below the regular result, also an event.
  - Events are pairwise comparable (EventSafety), so they form a chain with a top T. Every
    honest-named entry is at or below `beacon T`.
- **Every quorum carries an honest row.** At a time t, Sleepy (θ = 1/2) gives
  faulty < ready ≤ n − faulty, so 2f < n < 2q (`quorum_has_honest`).
- **So the FG height is capped at the top event.**
  - The floor entry of the `hmax` carrier and `Σ.J` are both at or below `beacon T`.
  - By `hmax_le_of_floor`, `hmax ≤ h(T) + 1`.
  - By `viable_above_top`, every block at or above T is a viable head.
  - Chain-state check (`PersistsFGViability`: `d_faulty_only`, `d_one_honest`, `d_two_honest`):
    rows for an entry at or below T lift a faulty chain off T by at most one height.
- **The cap is evaluated at the voter's call**, the first honest vote of slot s, by `Earlier`.
  All events then have label < s, and the vote path extends T (`V_s`). Each FULL edge on the path
  is in one of three cases:
  - **The edge is below T.** It lies under an event of label ≤ s−1, so an honest supporter sampled
    it before `ts(label) + Δ`, and the reader samples by `ts(s−1) + 3Δ − 3 < ts s`.
  - **The edge leaves T or a block above it, and the edge is fresh.** The parent is a viable
    head, so EMPTY is viable and FULL needs a PTC majority. That means an honest YES at
    `ts(s−1) + 2Δ`, so the reader samples before `ts s`.
  - **The edge leaves T or a block above it, and the edge is older.** The parent is viable, and
    so is its parent (`viable_descendant`, or T itself). FULL then needs a strict honest slot-(s−1)
    majority, so the reader samples by `ts(s−1) + 3Δ − 2 < ts s`.
  - So every honest slot-s target that passes the read is resolved at a ready reader by
    `ts s + 2Δ`. The split keeps its status, and Extension holds at the switch.
- **The other ingredients:**
  - **(2) Admitting a late old-slot faulty block** is fine: `ingest` rejects only future slots,
    and the FG requires only that the slot increase along the chain.
  - **(3) k slots without lock renewal** reduces to (1). A ready reader renews from resolved
    honest early support every slot unless that slot's votes are unresolved.
  - **(4) Committee counts** of 3 honest and 1 faulty satisfy Sleepy.
- **Argued, not checked: later votes in the same slot.** A same-slot optimistic event can source
  a row before a later slot-s vote. The cap then needs the sleepy invariant's within-slot `Earlier` induction.
  It is the same argument with T replaced by the latest event before the call.

### Stock comparison (Goldilocks)

- **Mirrored: the walk eligibility.** A child is eligible when its parent is not a viable head,
  it is current-slot, or it has a strict majority
  (`ConsensusLean/Instances/Goldilocks/Spec/AC/ForkChoice.lean:30-33`).
  ePBS `headWalk` has the same three arms (`Spec/ForkChoice.lean:100`).
- **ePBS-only: unresolved votes.** Stock votes name a root and are support as soon as they are
  held (`headScore`, `Spec/AC/ForkChoice.lean:25-27`). The resolution question exists only
  because ePBS refined targets need the FULL edge's envelope and sample (`State.headStamp`,
  `targetStamp`). That is block/payload separation.
- **The cap argument mirrors stock `above_of_hi_height_at`**
  (`Lemmas/Growing/Outage/S5Geometry.lean:46`): honest sources compatible with the protected
  block bound the heights above it.
- **Nothing here proposes a change, so no deviation needs justifying.**

## 4. `NetService.block` for FULL-binding children

Fixtures: `scratch/adv2/BlockRowSample.lean`. Check:
`lake lean scratch/adv2/BlockRowSample.lean`, with no errors or warnings.

### Stock comparison (Goldilocks)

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

### Verdict

No counterexample. Under Healthy + Admissible, `NetService.block` holds for FULL-binding children
in every case the row quantifies over. No restatement and no protocol rule is needed.
`RegimeService.healthy` is not refuted on this row.

### Argument

Let x be honest at τ, with `AcceptAt x τ B` or `OwnBlockAt x τ B`, where B binds P FULL. Let y be
honest at a call at or after `D := max τ g + Δ`.

1. **Availability at `max τ g`.** x holds P's envelope and sample at τ, because acceptance or its
   own walk needed `ReadyPayload`. `SampleSound` gives `avail(P, τ_s)` for x's sample time
   `τ_s ≤ τ`. Clause 2 of `ServiceR` extends it to `max τ g`. This holds whoever P's builder
   is, and whether the sample was injected or recorded by the node itself.
2. **The envelope reaches y by `D − 1`.** x admitted P's envelope at some `e_x ≤ τ`. It was a
   signed object, so it went into x's relay list and was gossiped at that event. PSync delivers
   it by `max e_x g + Δ − 1 ≤ D − 1`. This holds whoever proposed B, because it is x's own relay,
   not a part of B. An honest proposer also carries it inside B, which is the direct route for that case.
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

### The four focus cases

| Case | Status |
| --- | --- |
| Faulty proposer of B, honest acceptor x | Covered by steps 1–4. The envelope comes from x's own relay, not from B's parts. |
| Faulty builder of P, sample injected only at x | Covered. `SampleSound` turns x's sample into availability, and x relays the envelope. |
| Receiver outside ServiceR's awake window | Does not arise under Healthy: honest nodes are awake from `max g 0`, and `w := max g 0`. It would arise only in a regime without full participation, and the Healthy row is the only one that uses this block row. |
| `DrainedAt` without `Admissible` (G3 `HonestProposerPaid`, G4(b) `ProposalReads`, `Statements/Protocol.lean:257`) | `NetService` is a premise there, not derived, so the row is an assumption about the run. It is not vacuous: every Healthy + Admissible run satisfies it (this argument), and G4(a) restricts the system to admissible runs (`EpbsGoldilocksCorrect`, `Statements/Protocol.lean:230`). In non-admissible runs it constrains sample timing, which the premise is entitled to do. |

### Checked

- `sample_deadline_eq`: an envelope at y by `a + Δ − 1` gives ServiceR deadline `a + Δ`.
- `sample_deadline_late` (control): an envelope at y only at `a + Δ` or later gives deadline
  `e₀ + Δ > a + Δ`, which would break the row. Step 2 excludes it, because an honest acceptor
  holds and relays the envelope.
- `avail_point`: `max (max τ g) (max g 0) = max τ g` for `τ ≥ 0`.

### Argued, not checked

- The relay of the admitted envelope (Family `ingest` relay list plus gossip).
- `retry` admitting the deferred child in the sample's event.
- The absence of restarts after `max g 0` under Healthy.
- `HonestBlocks`/F-ancestry for P.

These are the remaining steps of deriving `RegimeService.healthy` for this row.

## 5. The final-anchor seed gap

Fixtures: `scratch/adv2/FinalSeedGap.lean`. Check: `lake lean scratch/adv2/FinalSeedGap.lean`,
with no errors or warnings. A perturbed expected state fails.

### Stock comparison (Goldilocks)

- **The stock seed gap is the FG timeout.** The stock seed lemma takes
  `hus : u + sp.toParams.fg.δt ≤ s₀`
  (`ConsensusLean/Instances/Goldilocks/Lemmas/Growing/Obligations/Healthy/WindowSeed.lean:69`,
  used at `:98`, and again at `:286`) and bounds the entry slot only by `u`.
- **The stock window placement pays for that gap.** `final_window_slots`
  (`Lemmas/Obligations/FinalQueryTiming.lean:139-164`) returns `u + δt ≤ s₀` from `hplace`,
  whose budget is `(X + δt)` slots after the drain (`:159`). `final_window_extract_of_gap_delayed_at`
  (`Lemmas/Growing/Obligations/Healthy/FinalWindowAssembly.lean:119`) feeds it to the seed lemma.
- **Stock's δt is the FG timeout, separate from the anchor spacing.** The anchor spacing is
  `finalSlots` (`Statements/Obligations.lean:99-100`; equal to `fgSlots` when the release and
  sign gaps are 0). The contract requires `3 · finalSlots ≤ δt` (`:83`).
- **ePBS is faithful here.** `clock` sets `δt := ep.timeout` and `c := ep.fgSlots`
  (`EpbsGoldilocks/Spec/Family.lean:36,45`). The shared FG tests `ThSlot + δt`
  (`Spec/FG/State.lean:205-206`) in both protocols. ePBS requires `3 · fgSlots ≤ timeout`
  (`EpbsGoldilocks/Statements/Protocol.lean:232`). Its heal budget has the same `28 · timeout`
  term as stock's `28 · δt`.

### Verdict

**The proof-side `FinalAnchorSeed` is false as stated, but the contract has no gap.** The fix is
to restate the seed interface with the stock gap. No parameter constraint and no FG change is
needed.

- `FinalAnchorSeed` asks for height `H + 2` at an anchor B with `Q.slot + fgSlots ≤ B.slot`.
- The H+1 entry can be stuck until `ThSlot + timeout`, which can exceed `Q.slot + fgSlots`.
- Every reachable run satisfies the stock gap `Q.slot + timeout ≤ B.slot`, and the contract's
  heal budget pays for it, as in stock.

### The mechanism (checked at chain-state level)

The setup has n = 4, q = 3 and δt = 20. Validator 2 is faulty and withholds. Validators 0, 1 and 3
are honest. Before GST, validator 3 targeted a competing height-2 entry A'.

- **`c_state`.** `C` justifies `A` at height 2 and enters height 3. Validator 3's height-2 row
  for `A` is a timeout.
- **`three_no_fin_pair`.** Validator 3 can never sign the finality pair `(2, A)`, because
  `permits` fails on its earlier target and on its timeout.
- **`stuck_at_22`.** All honest height-3 rows are carried, and they form a target quorum. Still,
  `justifies` needs `hF = hj` (height 2 finalized), and that has only two fin bits. The timeout
  needs `5 + 20 ≤ slot`, so the height stays 3.
- **`advance_at_25`.** The same rows advance at slot 25.

### Argued, not checked: mapping to the seed

- **Heights.** Take H = 2. The reset signature is the first honest height-3 row, near C's slot.
- **Arithmetic.** With k = 2, fgSlots = 2 and timeout = 20, `drainTime = slot(a) + 9`. A seed at
  that slot and an anchor `fgSlots` later sit at `slot(a) + 11 < 5 + 20`. The anchor is still at
  height H + 1.
- **Run conditions.** Healthy, progress and heal constrain neither the pre-GST target of
  validator 3 nor the withholding of the faulty validator.
- **Not built:** the engine run around these chain states.

### Fix

- Restate F's `FinalAnchorSeed` with `Q.slot + ep.timeout ≤ B.slot` in place of
  `Q.slot + ep.fgSlots ≤ B.slot`, mirroring stock `hus`.
- Let the assembly place the first anchor at least `timeout` slots after the seed, from the heal
  budget, mirroring stock `final_window_slots`.
- The contract is unchanged: `3 · fgSlots ≤ timeout` already holds, and the heal budget already
  pays `28 · timeout`.

## 6. G4(b) conjunct 3: the FULL domain at the optimistic read

The question: can an EMPTY child of `b` be the only viable witness at the read, so that
`AC.domain … ⟨b.root, .full⟩` fails?

### Stock comparison (Goldilocks)

- **Viability is the same rule in both.** It is `Store.IsViable`
  (`ConsensusLean/Instances/Goldilocks/Spec/FG/Store/View.lean:19-21`), and the viable heads are
  the viable blocks above F (`:32`).
- **Stock has no status.** A viable beacon is all its walk needs.
- **ePBS adds the FULL clause,** for block/payload separation: `b ∈ viableHeads`, or a FULL-binding
  child in the viable tree (`EpbsGoldilocks/Spec/AC.lean:128-131`). So the ePBS-only question is
  whether the beacon `b` is itself viable whenever its only viable descendant binds EMPTY.

### Verdict

- **The specific mechanism cannot occur.** An EMPTY child that raises the state height never makes
  `b` non-viable on its own.
- **Non-viability needs an off-line justification.** `b` is non-viable at the read only if the
  store holds one of two things:
  - a justification `J` at height ≥ `h(b)` that is not at or below `b`; or
  - a block at height ≥ `h(b) + 2` off `b`'s line.
- **That residual is the same object as the open H4 lemma (C).** That lemma says honest FG
  targets above the reset height name one entry, on `b`'s line. The residual is not specific to
  conjunct 3, so no conjunct-3 statement change follows from this check.

### Why

1. **Growth on `b`'s line stops at `h(b) + 1` within slot s+1.**
   - Each accepted block advances its chain by at most one height: `heightEvents`
     (`Spec/FG/State.lean:213-221`) justifies or times out once.
   - Descendants of `b` have slot ≥ s+1.
   - A slot-(s+2) block is a future slot during the read window `[t+4Δ, t+6Δ)`, so it is not
     ingested (`EpbsGoldilocks/Spec/Family.lean:169,178`; stock `Spec/Node/Handlers.lean:32`).
   - So only children of `b` are on its line, at height at most `h(b) + 1`. Each child may be
     faulty, and there may be several.
2. **An EMPTY child at `h(b) + 1` keeps `b` viable.** Then `hmax = h(b) + 1`, unless there is an
   off-line block.
   - **The child entered by justification.** It justified its parent chain's entry at `h(b)`,
     which is `σ(b).Th ⪯ b`. So `J` becomes that entry, at or below `b`, or a lex-greater `J`
     that is already at or below `b`.
     - Checked: `dEmpty_justifies_online_entry` (an EMPTY child of B completes the quorum with a
       withheld faulty share, `J = A ⪯ B`).
     - Checked: `b_viable_after_d` (B stays viable through `Anc J B`). Both are in
       `scratch/adv2/PersistsFGViability.lean`.
   - **The child entered by timeout.** `J` is unchanged. Either `hj + 1 < hmax`, or `hj = h(b)`
     with `J` from elsewhere, which is the residual.
3. **The residual is the H4 mechanism.**
   - An off-line justified entry at height `h(b)` needs a target quorum for a sibling entry, which
     is the `FGWithhold.x_not_viable` geometry.
   - An off-line block at `h(b) + 2` needs quorums at two heights off `b`'s line.
   - Under the drain, honest rows above `H_z` name honest sources. Both shapes then need
     incompatible honest fast locks after the reset, which is what (C)-AC excludes. (C)-AC is not
     yet proved, and it depends on the vote-predicate fix of decision 1.
4. **The honest proposer constrains it further (argued).** `b` is honest and built on its ready
   walk head. A non-viable parent line with only an EMPTY witness would have had no viable
   descendant before `b`, so the honest walk would not have chosen it.

### Recommendation

- Treat this conjunct like the D-lane FG viability lemmas: carry the FG-height condition (no
  off-line justification at or above `h(b)` at the read) as a hypothesis, instantiated by (C).
- There is no separate conjunct-3 premise.
- No new fixture: the residual run is the H4 run.

### Review of the direct argument (b itself viable at the read)

The argument has three steps:

1. no block of slot > s+1 is held;
2. `hmax ≤ h(b) + 1`, because the floor entry at `hmax − 1` is honestly attested and on `b`'s line;
3. `IsViable b`, through `hj < h(b)` or `J ⪯ b`.

**Each step is sound given its line hypothesis.**

- **Honest attestation.** Justification needs a target quorum naming the entry, and timeout needs
  a progress quorum, both through `validAtt` (`a.T = σ.Th`). Healthy has fewer than `n/3` faults
  at the horizon and `q = ⌈2n/3⌉`, so each quorum has a row signed by a validator that stays
  honest.
- **Step 2's slot count.** An entry above `h(b)` on `b`'s line is a strict descendant of `b`, so
  its slot is ≥ s+1. The `hmax` carrier is strictly above it, so its slot is ≥ s+2, which step 1
  excludes. An entry at or below `b` gives `hmax − 1 ≤ h(b)`.
- **Step 3's `J` case.** The store's `J` is the `σ₁.Th` of a justifying state, so it is an entry
  (`heightEvents`, `Spec/FG/State.lean:213-221`). Along one chain the entry at a given height is
  unique. A height-`h(b)` entry on `b`'s line is therefore `σ(b).Th ⪯ b`: a descendant of `b`
  cannot enter a height `b`'s chain has already entered. Also `hj < hmax` gives `hj ≤ h(b)`, so
  the cases are complete.

**What the line hypothesis must cover.**

- Step 2 needs every honest row at heights `> h(b)` to name an entry on `b`'s line.
- Step 3 also needs this at height exactly `h(b)`, including rows signed before GST.
- Under the drain this follows only from two facts together:
  - **`h(b) ≥ H_z + 1`.** Then all such rows are after the reset (F1: no honest signature above
    `H_z` before the reset signature).
  - **(C).** Honest sources after the reset are coherent and on `b`'s line.
- If `h(b) = H_z` is possible, step 3 fails by the re-indexed `FGWithhold.x_not_viable` run:
  - pre-GST honest rows at `H_z` for a sibling entry, completed by a withheld faulty share;
  - `J` off-line at `H_z = h(b)` with `hmax = H_z + 1`;
  - `b` not viable, and only an EMPTY child at `H_z + 1` as a witness.
- That run needs the reset source at `H_z + 1` off `b`'s line, while `b`'s line carries honest
  support. That means incompatible honest fast locks after the reset, which is a failure of (C).
- So the direct argument and the reduction above agree: conjunct 3's FULL domain stands or falls
  with `h(b) ≥ H_z + 1` plus (C).

**Update.** `h(b) ≥ H_z + 1` is proved: `hHigh_of_drained` (`Lemmas/Healthy/NextSlotLine.lean`, through
`highSeed_of_drained`) gives `resetHeight + 1 ≤ h(σ b)` in a drained run, from an honest ballot of
slot ≥ u naming `b`. Conjunct 3's FULL domain therefore reduces to (C) alone.

## 7. The Sleepy committee bound in a terminal slot

The question: does the ePBS Sleepy regime constrain the slot-s HEAD committee during
`[ts s, ts s + Δ)` when the horizon ends inside that interval?

### Stock comparison (Goldilocks)

- **The regime text is shared and identical.** `System.Sleepy` (`ConsensusLean/Spec/Problem/Regimes.lean`) has a committee clause:
  `CommitteeSleepyOn (X.selected …) θ 0 cDur committeeAheadDur 0 horizon`, checked at every run
  time `t ∈ [0, horizon]` (`Regimes.lean:169-177`).
- **The difference is the selection the clause reads.** `selected E x t` is the selection of the
  protocol's `participationRole t`, or the whole population when the role is `none`
  (`Spec/Model/System.lean:84-86`).
- **Stock observes the slot's committee at every time.**
  - The compiled shape sets
    `participationRole t := S.skel.participationKind.map fun k => ShapeRole.duty (S.skel.grid.slotOf t) k`
    (`Spec/Shape/Compile.lean:112-113`).
  - The committee binding has `participationKind := some .vote`
    (`Instances/Goldilocks/AsChainShape.lean:243`).
  - So the clause bounds the slot-s committee at every `t` in slot s, including `[ts s, ts s + Δ)`.
  - The proofs read this as `CommitteeBoundsFrom.twoK`
    (`Instances/Goldilocks/Lemmas/Growing/Sleepy/Node/Defs.lean:132-133`): fewer than half the
    committee is faulty at every `d ∈ [ts s, ts s + 2Δ]` up to the horizon.
- **ePBS observes it only at one instant.** It sets
  `participationRole := fun t => if t % (4*p.ΔAC) = p.ΔAC then some (.c1 (slot t)) else none`
  (`Instances/EpbsGoldilocks/Spec/Family.lean:367`). Committee `c1 s` is constrained only at
  `ts s + Δ`, and only when `ts s + Δ ≤ horizon`. At every other time the clause reads the whole
  population.
- **No ePBS mechanism needs the difference.** Block/payload separation, the PTC and envelopes all
  leave the HEAD committee's role unchanged.

### Verdict

- **(1) Yes, ePBS lacks stock's coverage, through the selection schedule, not the milestone text.**
  When `ts s + Δ ≤ horizon`, the single observation suffices. Faults only grow, so the slot's
  faulty set at any `d ≤ ts s + 2Δ` is inside the set charged at `ts s + Δ` with the look-ahead.
  When `horizon < ts s + Δ`, slot s's committee is unconstrained.
- **(2) Yes, there is a run (argued, not built).** In it `SleepyLayer1.EventSafety` fails and, as
  far as I can see, so does the frozen `Correct.SleepySafe`.

### The run (argued, not built)

- **Setup.** n = 5, with keys 3 and 4 faulty and 0, 1, 2 honest, awake and ready from 0.
  `headSeats = 2`.
  - Selection: `c1 s = {3, 4}` and `proposer(s) = 3`. Earlier committees are honest.
  - Δ is large (say Δ = 10), and the horizon is `ts s + 2`, below `ts s + Δ`.
- **Sleepy holds.**
  - The population clause has 3 ready against 2 faulty at every time.
  - Every committee observation of an earlier slot is honest.
  - Slot s is never observed.
  - `PSync 0` and `ACServiceBefore horizon` impose nothing before `ts s + 2`, because relays are
    due by `t + Δ − 1`.
- **Two slot-s siblings.** At `ts s`, key 3 signs two slot-s proposals, C and C′, on the same
  parent. Keys 3 and 4 sign HEAD votes `⟨C, pending⟩` and `⟨C′, pending⟩`.
- **Each honest node confirms a different sibling.**
  - At `ts s + 1`, honest 0 receives C and the two C votes; honest 1 receives C′ and the two C′
    votes.
  - Each HEAD admission runs `optimistic` (`Spec/AC.lean:391`).
  - `optimisticSelect` needs `t < ts s + 2Δ`, joined, a candidate, no veto, and
    `3 · committeeSize ≤ 4 · |actual|`, that is `6 ≤ 8`.
  - So 0 confirms ⟨C, pending⟩ and 1 confirms ⟨C′, pending⟩.
- **The conclusion fails.**
  - Two `EventWithin` events on distinct same-slot siblings are incompatible, so
    `SleepyLayer1.EventSafety` fails.
  - Each reader's `refinedTip` is its own sibling: the record is the sibling, and the head walk
    takes the current-slot child. So the two ready reads at `ts s + 2` are not prefix-compatible.
- **Under stock** the same run violates `twoK` at `d = ts s + 1`, because the committee is all
  faulty.
- **Not checked:** the full engine run, `Admissible` (no FULL targets are involved), and the
  proposer's credentials for two siblings (`.sized 1` admits it).

### Fix (copies stock; the call is ours after a second model agrees)

- **The change.** In `Instances/EpbsGoldilocks/Spec/Family.lean:367`, replace
  `participationRole := fun t => if t % (4*p.ΔAC) = p.ΔAC then some (.c1 (slot t)) else none`
  with
  `participationRole := fun t => some (.c1 (slot t))`.
  This is the stock schedule: the slot's vote committee observed at every time of the slot.
- **Side effects, same as stock:**
  - Healthy's βK clause and Outage's look-back committee clause now read `c1 (slot t)` at every
    `t`.
  - Realizability witnesses must satisfy the committee clause at every time. The Healthy kit
    seats both honest keys everywhere, so it is unaffected.
- **Not covered by either schedule:** the PTC committee. A PTC bound would be ePBS-specific and is
  a separate question.
- **Process.** This is a trusted-surface Spec change: `Trusted-surface:` line, snapshot
  regeneration and fidelity read-back.

## 8. Skipped children in the cast-walk replay

The question: on the replayed walk from the anchor to a slot-s proposal Q, every skipped child C
(slot < s, parent a viable head) needs either (i) a protected source at or above C's slot, or
(ii) direction from C. Can both fail?

### Stock comparison (Goldilocks)

- **Stock never looks for a protected source above C.**
  - The voter's walk replays the proposer's walk.
  - `proposer_voters_agree_of_honest_max`
    (`ConsensusLean/Instances/Goldilocks/Lemmas/Growing/AC/Agree.lean:80`) shows that for every
    block of slot ≤ s, the voter's opponents in its merged view (`mergedVoteView`,
    `Spec/AC/Views.lean:147-154`) are a subset of the proposer's opponents in its payload view.
  - At the deadline the two are equal.
- **Why that suffices.**
  - Stock's eligibility (`Spec/AC/ForkChoice.lean:30-33`) has the same three arms as ePBS's
    `headWalk` gate.
  - So a child the proposer's walk took by strict majority is also taken by strict majority at
    the voter.
- **The ePBS mirror is S3 `Lemmas/AC/Agree`.** Its lemmas are `views_merge_declared` (`:304`),
  `opponents_mono_merge` (`:521`) and `walk_eq_of_views_and_domain` (`:712`). The frozen
  `AdmissionService` (`Milestones/Statements/Service.lean`, `AdmissionSync` in `Agree.lean:34-41`)
  supplies their input.

### Verdict

- **(ii) always holds, but its source is the proposer's walk, not an older protected block.** No
  counterexample, and no frozen statement is affected; this is a proof-route issue only.
- **Every skipped C on Q's path is on Q's parent's path.**
  - Q's parent is the slot-s proposer's walk head, and C.slot < s.
  - So the proposer's own walk crossed C. Since C is not current-slot, its gate held either by a
    strict majority score, or because C's parent was not a viable head.
- **The voter has at least the proposer's direction for C.**
  - `AdmissionService` puts every slot-(s−1) HEAD admitted by an honest node before the freeze
    `ts s − Δ` into the proposer's declaration, or two equivocating signatures of that seat.
  - The voter's view is its pool up to that freeze, merged with the unique proposal's declaration.
  - So the voter's participants are a subset of the proposer's, and its support contains the
    proposer's (resolved, see below).
  - Hence a strict majority for C at the proposer is a strict majority at the voter.
  - That is the `hMajority` and `hDirection` input of `skipped_comparison_of_directional_votes`,
    with `ap` the proposer's head.
- **(i) is not needed.** When the protected source is older than C, the honest slot-(s−1) votes
  can split above it. One example: a faulty slot-(s−1) proposer releases C at
  `ts(s−1) + Δ − 1` to some voters. Then only the proposer's count discriminates, and it does so
  exactly at C.

### Residual obligations (argued, not checked)

- **Viability agreement.** The non-viable-parent arm needs C's parent to be non-viable in the
  voter's frame too. Otherwise the voter needs the majority the proposer never had. Stock
  assumes equal frames below s (`heq` in the lemma above); ePBS needs the same, including
  `viableHeads`. This is (C)/FG-height territory again: viability differs only through an
  off-line justification.
- **Resolution, which is ePBS-only (envelopes).** Declared votes count as support at the voter
  only when resolved (`Declaration.merge` with `headStamp < ⊤`). A FULL target needs the
  envelope.
  - At the HEAD deadline this holds: every envelope the proposer resolved was relayed by
    `ts s + Δ − 1`.
  - An early cast happens only once the walk already reaches Q, so an unresolved vote can only
    delay the cast to the deadline, never redirect it.

### Correction: skipped edges below the proposer's starting anchor

- **The objection is right, and the "proposer's gate held at C" step is withdrawn.**
  - `AC.walk` starts `headWalk` at `a := anchor` and records that `a` in `walkDomain`.
  - A skipped child C with `C.pending ⪯ ap` lies below the proposer's start, so the proposer never
    evaluated a gate at C.
  - The transport above covers only edges the proposer traversed, at or above `ap`. B's
    `earlier_child_best_of_proposer` already has those.
  - The proposer's score also counts equivocation wildcards, so it is not a majority of unique
    honest ballots.
- **Anchor alignment alone does not remove the skipped edges.**
  - `AlignedStart s` pins `AC.anchor` at time `ts s`, computed from each node's state at
    `ts s − 1` with its own `views … true` (its whole pool). The proposer's `ap` equals this pin:
    its propose duty runs at `ts s` before any receive, and a tick at `ts s` is a no-op.
  - The voter's cast anchor `aq` is computed later, with `views … false`: its pool up to the freeze
    `ts s − Δ`, merged with the proposal's declaration.
  - A merged vote counts as support, and so as an unlock conflict, only once resolved at the
    voter. A faulty slot-(s−1) vote whose target block reaches the voter after `ts s` is a
    conflict at the voter but not at the proposer.
  - So unlock can trim the voter's lock below `ap`, unless honest conflicts with `ap` are bounded.
    New slot-s locks and frame growth need lock comparability too.
- **What closes it is stock's honest-vote prefix fact.** Every honest slot-(s−1) HEAD extends the
  proposer's start: `proposal_start_prefix_at` and `vote_anchor_below_of_earlier_heads_at`, in
  `ConsensusLean/Instances/Goldilocks/Lemmas/Growing/Healing/Report/ProposalStartPrefix.lean:115`
  and `.../Report/FreshVotesAnchor.lean:81`. Given it:
  - B's (ii) holds directly for every skipped `C ⪯ ap`, with `trusted` = honest. Honest seats are
    more than `2c/3` (Healthy `3f ≤ n − 1`), each with one ballot extending `ap`, and with no
    wildcards.
  - The voter's unlock cannot fall below `ap`: honest conflicts are 0, and faulty ones are below
    `c/3 < c/2`.
- **Stock proves this only in a warm window after the drain** (`s₀ + 2k ≤ s + 1`,
  `NoRestartAfter`, `CatchRun`). The ePBS mirror is the lock or honest-vote comparability lemma
  that D1 also flagged, and it is not proved.
- **No counterexample, and no frozen statement is hit.** It is a proof-route dependency. For a
  read that has only `AlignedStart` and no warm window (G1 and G3), stock has no counterpart. The
  pins give anchor equality at `ts s`, not honest slot-(s−1) votes above `ap`.

### Rows without a warm window

**Which rows use the replay with only `AlignedStart`.**
- The honest-vote prefix is needed wherever an honest slot-s seat must be shown to vote for an
  honest slot-s proposal B.
- **Rows with a warm window (covered by the prefix lemma as stock states it):**
  - G4(b) conjuncts 1–4 carry `FGDrained`/`RecoveredDrained` at `b.slot` or `b.slot + 1`. Since
    `slot(a) ≥ slot(g) + 3` and `drainTime = slot(a) + 2k + 5 ≤ u`, stock's `s₀ + 2k ≤ s + 1`
    holds.
  - G1's persistence and `OptimisticFullRead` parts carry `FGDrained (s+1)` and
    `RecoveredDrained (s+1)`.
  - The healthy rows read after the heal.
- **The G1 prompt-reveal part takes the qualifying release check as a hypothesis,** so it needs
  no replay.
- **G4(b)'s Sleepy disjunct uses the sleepy invariant instead:** `V_s`, where honest votes extend
  every earlier event.
- **Only G3's vote conjuncts lack a warm window.** These are `paymentCount n ≤ eventualKeys` and
  `releaseCount n ≤ heldHeads`. G3 has only `AlignedStart B.slot`, and GST may be as late as
  `ts s − Δ`, so slot s−1 can be entirely before GST. Stock has no G3 (economics is ePBS-only), so
  there is no stock lemma to mirror.

**Is the prefix true there? Not in general, but the anchor order holds by another route.**
- **Honest slot-(s−1) votes need not extend `ap`.** They may come from before GST, and
  `AlignedStart` pins only the anchors at `ts s`.
- **The pin plus view inclusion give `aq ⪰ ap` whenever `ap` comes from a lock that unlock
  tests.**
  - The voter's merged support is a subset of the proposer's. A merged vote counts as support
    only if its target was stamped before the freeze, or if it was in the proposer's declared
    support. `AdmissionService` puts every vote an honest node admitted before the freeze into the
    proposer's declaration, and the honest voter's relay gets its block to the proposer by `ts s`.
  - Held seats are likewise included, up to equivocation evidence. So the unlock conflicts of any
    node at the voter are a subset of those at the proposer.
  - If the proposer's anchor lock was unlock-tested (slot < s−1), then `conflict_p(ap) < c/2`.
    Hence `conflict_v(ap) < c/2`.
  - The voter's pinned lock has target at or above `ap`, so its trimmed destination stays at or
    above `ap`.
- **Open case:** the proposer's `ap` comes from a slot-(s−1) lock, which unlock does not test.
  - Then the voter can trim an older lock below `ap` once the declaration adds equivocation
    evidence that the voter had not seen at `ts s`.
  - Example with `c = 4`. The proposer holds a fast lock from `{h1, f1}`, and f1 later
    equivocates only toward the proposer. One honest voter, h2, conflicts with `ap`. At the cast
    the voter counts 2 conflicts, which is ≥ `c/2`, and trims below `ap`.
  - The walk still climbs back to `ap`: the score is h1 + h3 + the wildcard f1 = 3 of 4, a strict
    majority.
  - So the real walk does not fail. Only B's (ii), as stated with a majority of unique ballots,
    fails, because the honest unique ballots are 2 of 4.

**Verdict.**
- **No counterexample to a frozen statement.** The G3 vote conjuncts have no warm-window supplier,
  but the anchor order follows from the pin and view inclusion in the tested-lock case.
- **In the exempt-lock case, the walk's own wildcard count gives the direction.** B's gate lemma
  should accept the score the walk actually uses (wildcards included) when the majority includes
  equivocators, instead of requiring unique honest ballots.
- **Still argued, not checked:** comparability of the voter's live locks, and frame growth between
  `ts s − 1` and the cast.

**Update: inclusion without `AdmissionService`.**
- **The problem.** For GST in `(ts(s−1), ts s − Δ]` the frozen `AdmissionService` (which needs
  GST ≤ `ts(s−1)`) is not available.
- **`AlignedStart` closes the gap by itself, through its seen-agreement clause**
  (`Statements/Protocol.lean:155-156`):
  - Every signed object in a ready node's `seen` at `t − Δ − 1` is in every ready node's `seen`
    at `t − 1`.
  - The voter's base view is its pool read at the freeze `ts s − Δ` (`Spec/AC/Views.lean:128`).
    So every held ballot, target block and binding envelope it counts was processed by
    `t − Δ − 1`, and is in its `seen`.
  - The proposer is ready at `t` (a G3 premise), and so is every honest seat (`AlignedStart`).
    So the proposer has processed each of those objects by `t − 1`.
- **What that gives at the proposer:**
  - **Each ballot** is in its pool, or the seat's pool cap holds two others (equivocation evidence).
  - **Each target block** is admitted. `seen` implies it passed `missingDependency`. The other
    checks are deterministic on the same object and parent state. The F roots are pinned equal.
  - **Each envelope** is held.
- **No restart intervenes.** Readiness at `t` excludes restarts after `t − cDur`, and processing
  is ≥ `ts(s−1)`.
- **So the inclusion holds.** The voter's held seats and resolved support are included in the
  proposer's view, up to equivocation pairs. The declared part is the proposer's own support.
- **Verdict.** The inclusion holds for G3 throughout its GST range. No G3 statement change is
  needed. `AdmissionService`'s bound is stronger than this argument needs.

## 9. G4(b) conjunct 4 (`Batch.RegularFull`)

### Stock comparison (Goldilocks)

- **Stock has no status,** so the FULL-domain question does not arise there. The analogous
  beacon read gets viability from the reset and FG geometry (the `above_of_hi_height_at` pattern),
  with no `RetainedViable`-style scope premise.
- **ePBS-only:** the FULL clause of `AC.domain` (`EpbsGoldilocks/Spec/AC.lean:128-131`), from
  block/payload separation.

### 1. Equivocating slot-(s+1) proposer

- **(a) Confirmed: honest targets need not be comparable with the reader's anchor.**
  - A faulty slot-(s+1) proposer releases two FULL-binding children `c1`, `c2` of `b` to disjoint
    seat sets just before their early-vote time.
  - Each early voter sees a unique current-slot child and votes for it. Honest relay of the other
    child arrives too late to change a cast that has already been made.
  - `PromptHeads` still holds: both targets extend `⟨b, FULL⟩`.
  - With a committee of 24, 7 faulty (`3·7 < 24`) and 17 honest, split 11 on `c1` and 6 on `c2`,
    plus the 7 faulty on `c1`: `actual(c1) = 18`, and `3·24 ≤ 4·18`. So the reader optimistically
    locks `c1`, which is incomparable with the 6 honest `c2` targets.
- **(b) Confirmed: the conjunct still holds here.**
  - `getConfirmation` (`Spec/Confirmation.lean:26-27`) needs a strict majority of participants,
    so `c2` (6 of 24) is never the regular result. "c2 is vetoed" is not even needed.
  - The regular result is `c1` (18 of 24), or `⟨b, FULL⟩` if the faulty early votes are withheld
    (17 honest of 24). Both extend `⟨b, FULL⟩`.
  - The record, the fast lock (`f`, at least `c/2`) and the optimistic lock all lie at or above
    `⟨b, FULL⟩`.
  - `fastExpiry ≥ s + 3` (older live expiries are ≥ s+1, plus `c ≥ 2`), so the lock is live at
    `t + 10Δ`. The anchor and output head are then at or above `⟨b, FULL⟩`, and `refinedTip`
    reads FULL.
- **Recommended restatement of the assembly lemma.**
  - Require `anchor ⪰ ⟨b, FULL⟩`, the common prefix of every honest slot-(s+1) target, instead of
    comparability with each target.
  - That fact holds because every lock formed from slot-(s+1) support extends `⟨b, FULL⟩`.
  - It still needs older live locks not to be deeper and incomparable. That is the same
    honest-lock comparability lemma as before.

### 2. The FULL domain at `t + 10Δ`

- **The new feature compared with conjunct 3.** By slot s+2, `b`'s line can reach `h(b) + 2`, so
  `b` itself can be non-viable. Then `⟨b, FULL⟩` needs a viable FULL-binding child.
- **The failure shape.** Every viable descendant goes through an EMPTY child `e`.
  - This needs `e`'s line at `h(b) + 2` by slot s+2 while the FULL children are not viable.
  - A timeout cannot do it, because `δt ≥ 3·fgSlots ≥ 6` slots.
  - So `e` must be justified at `h(b) + 1`, which needs a quorum of rows naming `e`, hence honest
    rows naming `e`.
  - Above `H_z` those are post-reset rows from honest sources on `e`'s line. These conflict with
    the honest slot-(s+1) locks on `⟨b, FULL⟩`, which is a failure of (C).
  - Justification of a FULL child, `J = c_i`, keeps `c_i` viable.
- **Verdict on (2).** Same as conjunct 3: no new scope premise. The FULL domain holds under (C),
  carried as the parametric FG-height hypothesis.
- **Input check.** `h(b) ≥ H_z + 1` comes from `hHigh_of_drained`. Its honest-ballot input should
  be checked for ballots that extend `⟨b, FULL⟩` through a child, rather than naming `b`.

### Verdict

S4 should continue the full route:
- replace the comparability premise by `anchor ⪰ ⟨b, FULL⟩`;
- carry the (C) hypothesis for the FULL domain.

There is no `RetainedViable`-style premise, and nothing goes to fradamt.

## 10. Older-edge FULL rivals in the cast-walk replay

### Stock comparison (Goldilocks)

- **Stock has no status split.** A stock older split cannot diverge between proposer and voter,
  because their views agree.
- **ePBS-only, from block/payload separation:** the FULL option at an older split. It requires
  `viable ⟨B, FULL⟩` (a domain with `ReadyPayload`), and the `fullEligible` and `e ≤ f` tests of
  `ForkChoice.olderStatus` (`EpbsGoldilocks/Spec/ForkChoice.lean`). Samples are unsigned and
  never relayed.

### Healing rows and G4(b), both with `Admissible`

- **The cast's view equals the proposer's at the deadline.** Its base is a subset of the
  proposer's (`AlignedStart`'s seen agreement). The declared part is resolved at the deadline,
  because the proposer relays the blocks and envelopes. So `e` and `f` are the same at both.
- **Divergence needs `viable ⟨B, FULL⟩` at the cast but not at the proposer.**
  - Both hold the binding envelope (it is signed and relayed), so the difference is the sample.
  - If any honest slot-k vote extends `⟨B, FULL⟩`, its voter sampled `B` before `ts k + Δ`. That
    is the `tryHead` ready check on every FULL ancestor.
  - Then `SampleSound` gives `avail(B)` by then. The envelope reaches the proposer by
    `ts k + 2Δ − 1` (fully post-GST slot k).
  - `ServiceR` clause 3 then samples `B` at the proposer by `ts k + 3Δ − 1 < ts(k+1)`. No
    divergence.
- **If an honest vote extends `⟨B, EMPTY⟩`,** then `e ≥` the honest count `> f`, so both choose
  EMPTY.
- **Residual.** An older edge on Q's path that no honest slot-k vote crosses.
  - The walk reaches such a `B` only through a non-viable parent above every honest head. In
    the majority arm, `2f > participants` with only faulty FULL support contradicts the committee
    fault bound.
  - That needs the FG height to rise on a line beyond the honest heads within the slot, which is
    the (C)/FG-height condition again.
- **Verdict.** No statement risk for G4(b) or the healing rows. G4(b)'s `PromptHeads` premises give
  the votes directly, so G4(b) does not need the replay at its batch slot. The rival-FULL
  transport holds by `ServiceR` from an honest crossing voter's sample, not by relay alone. The
  residual is the (C) hypothesis.

### G3 (no `Admissible`): a reverse sampling gap the decision-2 premise does not cover

- **The run (argued, not built):**
  - `c1(s−1)` has 5 seats, 2 of them faulty (Healthy's committee bound holds). `c1(s)` is all
    honest.
  - `B'` is an old faulty block, with `B'.slot ≤ s − 3`, delivered at `ts(s−1) + 1` to one honest
    `c1(s−1)` seat `h1`. `h1` also receives the envelope and a sample, so it votes
    `⟨B', FULL⟩` at the deadline.
  - The other two honest seats get `B'` too late, and their votes target below `B'`. The two
    faulty seats equivocate.
  - The `c1(s)` seats receive the envelope (relayed) and an injected sample. The honest proposer
    receives the envelope but never a sample. G3 assumes no `ServiceR`.
- **The slot-s walks at `B'`.** The equivocators count as wildcards. The score is
  `f = 2 + 1 = 3 > 5/2`, and `e = 2 ≤ f`, so `B'` is eligible.
  - **At the proposer:** `viable ⟨B', FULL⟩` fails, so it takes EMPTY and proposes B binding
    `⟨B', EMPTY⟩`.
  - **At the seats:** `fullEligible` holds and `e ≤ f`, so they take FULL. B binds EMPTY, so it is
    not eligible after that, and the seats vote `⟨B', FULL⟩`.
- **The conclusion fails.**
  - No seat signs for B, so `paymentCount n ≤ eventualKeys` fails.
  - The regular count at slot s−1 has no strict FULL majority (non-wildcard count 1 of 5), so no
    lock reaches `⟨B', FULL⟩`. The `AlignedStart` anchors stay equal below `B'`.
  - The decision-2 seat premise only covers FULL ancestors on B's `refinedPath`, and `B'` is
    EMPTY there. So the premise holds and the run still fails.
- **What would close it.** `Admissible` together with GST ≤ `ts(s−1)`: `ServiceR` then gives the
  proposer `h1`'s sample of `B'` before `ts s`.
  - `Admissible` alone is not enough while GST may be as late as `ts s − Δ`. The envelope can
    reach the proposer just before `ts s`, making its `ServiceR` deadline `e₀ + Δ > ts s`.
  - An alternative is a symmetric premise: the proposer at `t − 1` holds every sample an honest
    `c1(s)` seat uses at its cast.
  - This is an amendment to decision 2, to be read back by A3 and a second model before it goes to
    fradamt.

## 11. Extra old-slot blocks at the deadline caster

The question: is the weakened premise suppliable, where the proposer's slot-≤k tree is contained
in the caster's and each extra block lies off a line child with a q-majority?

### Stock comparison (Goldilocks)

- **Stock assumes the two frames are equal.** `proposer_voters_agree_of_honest_max`
  (`ConsensusLean/Instances/Goldilocks/Lemmas/Growing/AC/Agree.lean:80`) assumes equality of the
  frames below s (`heq`). So stock makes the same assumption, and it is the same weak point.
- **The ePBS walk excludes such blocks anyway, through the voter's frozen walk set** `S`
  (`EpbsGoldilocks/Spec/AC.lean`, `walk`). `S` contains only blocks with a PENDING stamp before
  the freeze, or with a current-slot descendant.

### Verdict

- **Premise (b) is not needed: extra blocks are never walk-eligible at the caster.**
- **Step 3 of the supplier sketch is false**, but nothing depends on it.

### Why extra blocks are never eligible

- **An extra block X has a stamp at or after the freeze.**
  - If the caster had seen X before the freeze `t − Δ` (where `t = ts(k+1)`), then
    `AlignedStart`'s seen agreement (`Statements/Protocol.lean:155-156`) puts X in the proposer's
    `seen` by `t − 1`.
  - `seen` means X passed `missingDependency`, and admission is deterministic. So X would be in
    the proposer's tree, not extra.
  - Descendants of X are admitted after X, so their stamps are no earlier.
- **X has no current-slot descendant.** The slot-(k+1) proposer is the single selected key
  (`.sized 1`) and is honest through `t + Δ`. So the only slot-(k+1) proposal is Q, and Q descends
  from R in the proposer's tree.
- **So X ∉ S.** Since the caster holds Q and the line is in `viableTree S`, the walk is restricted.
  So `domain ⟨X, pending⟩` fails, and X is not eligible.
- **The best-child comparison ranges only over eligible children.** So X's branch, including the
  faulty HEADs for X, is irrelevant.
- **Those faulty HEADs cannot score anyway.** Their support needs a target stamp before the freeze,
  or the proposer's resolved declared support. They can only add participants or wildcards, which
  `ScoreViewAgree` already equates.

### Why step 3 is false

- A faulty slot-k proposer can equivocate with two slot-k children `c1` and `c2` of a line node C,
  and split the honest slot-k votes between them.
- **Example.** 5 seats, of which 2 are faulty equivocators; honest votes are 2 on `c1` and 1 on
  `c2`.
  - With wildcards, `score(c1) = 4` and `score(c2) = 3`, both above 5/2.
  - The line takes `c1` by a wildcard-inclusive majority. There is no honest majority on `c1`.
- **Stock's `proposal_start_prefix_at` gives only that honest votes extend the proposer's start,**
  not each line child.
- **The replay's per-edge majority already holds,** because it is the score form. That form is
  equal at the proposer and the caster (`ScoreViewAgree`), so it transfers without honest
  unanimity.

### Replacement premise for D1

- Replace (b) with: every extra slot-≤k block at q has PENDING stamp ≥ `freeze (k+1)` and no
  slot-(k+1) descendant in q's frame.
- Its suppliers:
  - `AlignedStart`'s seen agreement and readiness;
  - the unique honest slot-(k+1) proposal (the proposer hold).
- Its consumer: the restricted `S` excludes the extra block, given that the caster holds Q and the
  line is in `viableTree S`.
- **Status:** argued, not mechanised.

## 12. Fresh FULL split without a PTC honesty bound

The question: the replay's one-directional `hSplitF` says that if the caster crosses the fresh edge
`⟨B, FULL⟩` (B.slot = k) at slot k+1, then the slot-(k+1) proposer was ready for B's payload
(`hReadyP`). No statement bounds `sel (.ptc s)`. Is a premise needed?

### Stock comparison (Goldilocks)

- **There is no stock analogue to compare against.** Stock has no PTC and no status split; the
  payload committee comes from block/payload separation.
- **Healthy's committee clause reads `participationRole`, which in ePBS is `c1` only**
  (`EpbsGoldilocks/Spec/Family.lean:367`). So the PTC is unconstrained, as H2 says.

### (1) Which rows depend on it

- **The healing and healthy rows do,** through B's transfer:
  - `HealthyReadPoint.proposal` and the `ACHealing` fields, which lane B's replay feeds via
    `walk_eq_pending_of_proposer_comparisons`.
- **G4(b) conjuncts 1–4 do not.** Their `PromptHeads` premise supplies the votes directly.
- **G1's FULL read uses `PtcHonestMajority` for a different purpose:** to make FULL win, not for
  readiness.

### (4) A route to readiness without PTC honesty

The readiness follows from the caster's own fresh-edge gate, plus relay and `ServiceR`.

- **Waived case: `fullBound`.** Here Q binds `⟨B, FULL⟩`. The honest proposer built on FULL only
  through its walk domain, which requires `ReadyPayload`. So the proposer was ready.
- **Non-waived case.** The voter's walk domain requires `freshFullReady`. So the caster holds three
  things before the freeze `ts k + 3Δ`: B (at time `eb`), a binding envelope (at `ec`), and a sample
  (at `τ`).
  - **Availability.** `SampleSound` gives `avail(B)` at `τ`, and clause 2 extends it to
    `a := max τ ec w`, where `w := max g 0`.
  - **Envelope at the proposer.** The caster admitted the signed envelope, so it relays it, and the
    proposer receives it at `e₀ ≤ max ec g + Δ − 1`.
  - **Sample at the proposer.** `e₀ < a + Δ`, so `ServiceR` clause 3 gives the proposer a sample
    strictly before `a + Δ ≤ ts k + 4Δ = ts(k+1)`, provided `w ≤ ts k + 3Δ`. This holds whenever
    GST ≤ `ts(k+1) − Δ`, which is `AlignedStart`'s bound.
  - **B itself** reaches the proposer by relay.
  - So the proposer is ready at its proposal call at `ts(k+1)`.
- **This is the same arithmetic as `sample_deadline_eq`** in `scratch/adv2/BlockRowSample.lean`.

### (2) Can an adversarial PTC majority falsify a frozen row?

- **Readiness: no.** It follows from the route above whatever the PTC is.
- **A count split: also no, by relay.**
  - The attack: faulty PTC seats send YES to the caster before the freeze and NO to the proposer.
    The proposer then takes EMPTY while a binding-blind caster would take FULL. This is the
    `StatusSplit.binding_blind_voter_orphans` shape.
  - Every signed ballot admitted by an honest node is relayed within `Δ − 1`.
  - The caster's YES ballots reach the proposer by `ts(k+1) − 1`. The proposer's NO reaches the
    caster before its deadline.
  - So the pair rule makes the seat count NO at both. Covers/Backs give `voter_follows_empty`.
  - A caster at the fresh FULL edge cannot reach Q early, because Q binds EMPTY and is not
    eligible. So it votes only at the deadline, after the pair has arrived.
- **No run found.**

### (3) Premise form

- **No PTC premise is needed** for `hReadyP` or for the healing rows.
- **If B prefers a premise route,** `PtcHonestMajority` with ballots disclosed by `ts(s+1)` would
  suffice for B's one-directional claim, but it is unnecessary.
- **Recommendation:** B should prove `hReadyP` from `freshFullReady` / `fullBound`, `SampleSound`,
  relay and `ServiceR`.
- **Status:** argued, not mechanised.

### Reply to the PTC-premise argument

- **`PtcHonestMajority` is not needed for the fresh case.** Its claimed counterexample, a direct
  majority with no sample, does not make the caster take FULL.
- **The caster needs its own sample before it can take FULL.**
  - Fresh `chooseStatus` takes FULL only if `viable ⟨B, FULL⟩`, where `viable` is the voter's
    `inDomain`.
  - `inDomain` includes `freshFullReady`. With `fb = false`, that means the caster's own block,
    envelope and sample were all received before `ts k + 3Δ`.
  - A caster without the sample takes EMPTY, or PENDING, whatever the PTC count. So the
    Byzantine YES-only majority is irrelevant to it.
- **A caster that has the sample makes the proposer ready.** This is the §12 route: relay of the
  envelope, then `ServiceR` clause 3.
- **The direct majority also transfers from the caster to the proposer without PTC honesty**
  (Covers/Backs, after GST ≤ `ts k + 2Δ`):
  - Every ballot the caster counts as YES arrived before the freeze, and the caster relays it. So
    it reaches the proposer by `ts(k+1) − 1`, and the proposer counts it YES (whole batch,
    `liveYes ∧ ¬liveNo`).
  - Any NO, or second ballot, the proposer holds for that seat is relayed to the caster before its
    deadline read. Then the pair rule makes the seat NO at the caster as well.
  - The caster cannot cast early at a fresh FULL edge, because Q binds EMPTY and is therefore not
    eligible.
  - So the caster's YES seats are a subset of the proposer's YES seats, and each side's
    participants are a subset of the other's. Hence a direct majority at the caster gives one at
    the proposer.
- **On point 1, OW's point stands:** `PtcHonestMajority` does not bound seats honest at read time.
  But point 1 is moot here.

### Spec citation: the caster's own sample is required

- **The status step.** In `chooseStatus` at the fresh edge (`EpbsGoldilocks/Spec/ForkChoice.lean:71-77`),
  FULL is returned only under `if viable F ∧ FullHeld signed digest B`. The `directMajority` test
  appears only inside that branch, as a tie-breaker.
- **Which `viable` is used.** `AC.walk` calls `headWalk … inDomain …` (`Spec/AC.lean:219`), and
  `headWalk` passes `inDomain` to `chooseStatus` as `viable`.
- **`inDomain` requires the caster's own `ReadyPayload`.** It is `domain sp A Φ S x ∧ …`
  (`Spec/AC.lean:215-218`). The FULL case of `domain` requires
  `ReadyPayload B A.holds A.sampled id` (`Spec/AC.lean:130`), meaning the caster's own envelope
  plus its own sample.
- **For a voter, `freshFullReady` (`Spec/AC.lean:185-190`) adds stamps before the freeze** unless
  `fullBound` holds.
- **So a PTC direct majority alone never makes FULL eligible.** A caster without B's sample takes
  EMPTY, or PENDING. No PTC premise is needed.

**Settled.** Both sides agree: no PTC premise is needed for the fresh split.
- A FULL rival in the cast domain already includes the caster's own block, envelope and sample
  before `ts k + 3Δ`, through `freshFullReady` (the cast walk has `atPtc = false`).
- `ServiceR` clause 3's deadline `a + Δ` (case `e₀ < a + Δ`) then gives the proposer's readiness.

## 13. Recent fast locks and GST in the optimistic beacon read

The question: the frozen `optimisticBeacon` needs `FastLocksComparable r b`, and the current proof
uses `CommitteeHonestHalf r (b.slot − k)`. `RecoveredDrained`'s catch-up clause only gives
`max g 0 ≤ ts(b.slot) − 19Δ − 1`. So for k ≥ 5, can slot `b.slot − k` start before GST?

### Stock comparison (Goldilocks)

- **Stock places the whole k-slot window after GST through the drain, not through catch-up.**
  `clean_window_timing_at`
  (`ConsensusLean/Instances/Goldilocks/Lemmas/Growing/Healing/Clean/Timing.lean:25-28`) derives
  `cutZ g ≤ ts j` for every `j > s − k`, using `cutZ_lt_reset_at`
  (`Lemmas/Growing/Healing/Kernel/ResetSource.lean:41`, "the reset is after the snapshot").
- **ePBS can mirror this unchanged.** No block/payload separation is involved.

### Verdict

- **(1) No: `FastLocksComparable` is not refuted, and no fradamt item arises.** The pre-GST slot
  case cannot occur in a `RecoveredDrained` run.
- **(2) and (3).** Option (b) is not needed. The committee bound comes from the drain arithmetic:
  1. `RecoveredDrained r b.slot z` contains `DrainedAt g a b.slot z`, which includes
     `IsReset g a` and `drainTime a ≤ b.slot`. Here
     `drainTime a = a / 4Δ + 2k + 5` (`Statements/Protocol.lean:196-197`).
  2. **The reset is after the snapshot:** `resetCut g < a`.
     - An honest height-(H+1) signer has `hmax ≥ H + 1` from its source.
     - It is honest at `max resetCut (evtTime k)`, hence at `resetCut` (faults only grow).
     - `hmax` never decreases: the FG store is durable and there are no honest restarts after
       `max g 0`.
     - So signing before `resetCut` would give `hmax ≥ H + 1` at `resetCut`, contradicting
       `resetHeight = H`.
     - This is the mirror of `cutZ_lt_reset_of_snapshot_at`; D1's `Reset/Shares` already has
       `hmax_mono_atCut`.
  3. `resetCut g = ts(slot(max g 0) + 3)` (`Statements/NetService.lean`, `resetCut`). So
     `slot(a) ≥ slot(max g 0) + 3`.
  4. Combining: `slot(max g 0) + 2k + 8 ≤ b.slot`. Hence `b.slot − k ≥ slot(max g 0) + k + 8`.
- **Consequence for every fast lock in the quantifier.** Its slot is at least `b.slot − k`. Its
  committee `c1` is observed at `ts σ + Δ ≥ max g 0`, so Healthy's `CommitteeHealthyOn`
  (βK = 1/2, charged at the horizon) applies. That gives `CommitteeHonestHalf r σ` for every σ in
  `[b.slot − k, b.slot − 1]`.
- **Recommendation for Refined:** supply `hF` by this lemma, `slot(max g 0) + 2k + 8 ≤ u` from
  `DrainedAt`. Its only nontrivial step is `resetCut < a`.

## 14. Older FULL edge decided by a sample the proposer lacks (H2's trace)

### Stock comparison (Goldilocks)

- **Stock has no status split, so no analogue.** The stock gate's non-viable-parent arm
  (`ConsensusLean/Instances/Goldilocks/Spec/AC/ForkChoice.lean:30-33`) only admits a beacon child.
- **The ePBS mirror is `ForkChoice.olderStatus` (`EpbsGoldilocks/Spec/ForkChoice.lean:59-60`).**
  It reuses that arm to make FULL eligible, and wins the tie with `e ≤ f`.
- **What makes the divergence possible is block/payload separation.** The sample is local and
  unsigned, so the proposer and an honest caster can disagree on `viable ⟨B, FULL⟩` with no votes
  either way.

### (1) The trace is valid against the Spec, except one unverified FG ingredient

- **The older edge has no sample cut.**
  - `freshFullReady` (`Spec/AC.lean:185-190`) applies only when `B.slot + 1 = s`.
  - The older FULL filter in `inDomain` (`Spec/AC.lean:215-217`) tests `targetStamp x < freeze`.
    For FULL, `targetStamp` is the max of the block and binding-envelope stamps (`Spec/AC.lean:95-98`),
    with no observation stamp.
  - So y, which holds the envelope at `ts k + 2.5Δ < freeze = ts k + 3Δ` and samples at
    `τ₀ < ts(k+1) + Δ`, has `⟨B, FULL⟩ ∈ inDomain`. `tryHead`'s ready check also passes, since
    `τ₀` is before its deadline.
- **The proposer is not ready.** The proposer walk skips the freeze filters, but `domain` still
  needs `ReadyPayload` (`Spec/AC.lean:130`). Its sample is due only by `τ₀ + Δ > ts(k+1)`, so
  `⟨B, FULL⟩ ∉ dp`, the proposer takes EMPTY, and Q binds B EMPTY.
- **Unverified ingredient: `¬parentViable Φ B` at y.**
  - It needs B's parent P to be no FG-viable head: `hmax ≥ h(P) + 2`, or the J-clause failing.
  - This can come from ordinary height progress on the honest line, for example B and C′ each
    justifying. It does not need an off-line justification.
  - I have not checked an FG trace that reaches `h(P) + 2` by slot k+1 in this run.
  - The adversary can choose which casters get the envelope before the freeze, so all of them can
    be like y.

### (2) Yes: y chooses FULL and leaves Q's line

- **`olderStatus` gives FULL.** It computes `fullEligible := viable F ∧ (¬parentViable Φ B ∨ …)`
  and returns FULL `if fullEligible ∧ (¬viable E ∨ e ≤ f)`. With `e = f = 0` and `¬parentViable`,
  that is FULL.
- **y's walk then stops at `⟨B, FULL⟩`.** Q binds EMPTY, so it is not a child of `⟨B, FULL⟩`.
  The only FULL-binding child is C′ (slot k), whose gate needs a majority when B is a viable head.
  It has none, so y's head stays at `⟨B, FULL⟩` and y votes `⟨B, FULL⟩` at the deadline.
- **Which frozen statements fail.** Both are frozen contracts, not headline rows. The fix below is a
  protocol Spec change, so it goes to fradamt anyway.
  - **`HealthyReadPoint.proposal`** (`Milestones/Statements/Healing.lean`): Q, an honest drained
    proposal, is not in ready reads 6Δ later.
  - **`ACHealing.heal_after_reset` / `HealedFrom`**: Q is not an ancestor of the next honest
    proposal, which builds on y's votes.
- **Headline rows.** G4(b) assumes `PromptHeads`, so it is not hit. `healthyLive` and `healedSafe`
  are not shown false: this orphans one proposal, and the next honest proposal is consistent.

### (3) Reconciling with §10

- **§10's case split was incomplete.** It handled "an honest vote extends ⟨B, FULL⟩" and "an
  honest vote extends ⟨B, EMPTY⟩", but missed "no honest vote on either status". In that case
  `e = f = 0`, and the `¬parentViable` arm decides the split by the local sample alone.
- **§10 also attributed `¬parentViable` to (C). That was wrong.** Ordinary height progress makes
  an older parent non-viable. §10's "older rival FULL edge is safe under `Admissible`" is
  withdrawn for this case.

### Minimal Spec fix (for an A3 read-back, then fradamt)

- **The change.** Extend `freshFullReady`'s sample-before-freeze cut to older edges. Waive it when
  a current-slot block extends the FULL node, which mirrors the existing `inDomain` arm.
  `Spec/AC.lean:185-187`:
  - old:
    ```
    def freshFullReady (s : Nat) (x : Node) : Prop :=
      ∀ B ∈ Φ.tree, B.slot + 1 = s → x = ⟨B.root,.full⟩ →
        fullBound sp A Φ s B ∨
    ```
  - new:
    ```
    def freshFullReady (s : Nat) (x : Node) : Prop :=
      ∀ B ∈ Φ.tree, B.slot < s → x = ⟨B.root,.full⟩ →
        fullBound sp A Φ s B ∨
        (B.slot + 1 < s ∧ ∃ C ∈ Φ.tree, C.slot = s ∧ Extends Φ x ⟨C.root, .pending⟩) ∨
    ```
- **Why it closes the gap.**
  - **Without the waiver,** a caster's older FULL needs its own block, envelope and sample before
    `ts(s−1) + 3Δ`. The §12 route (relay plus `ServiceR` clause 3) then makes the proposer ready by
    `ts s`. Both sides see the same `e`, `f` and `parentViable`, so the proposer also takes FULL.
  - **With the waiver,** a current-slot block extends `⟨B, FULL⟩`. That block is the unique honest
    proposal, which already took FULL.
- **Effect in H2's trace.** y's sample at `τ₀ > freeze` fails the cut, so y takes EMPTY and follows
  Q.
- **Side effect.** A voter now needs an earlier sample for older FULL edges that no current
  proposal crosses. That only removes options the proposer could not have taken either.

### Update: the `¬parentViable` ingredient needs (C) to fail

I tried to build the FG trace. Under Healthy with relay, the ingredient cannot coexist with
`e = f = 0`. So §14's counterexample needs an extra assumption, a failure of (C), and is not a run
of the healing rows as stated.

- **`e = f = 0` forces the honest slot-k seats not to reach B.**
  - Every honest slot-k seat (Healthy: all awake, more than half the committee) whose walk reaches
    B is at B's fresh split (`slot = B.slot + 1`).
  - Without the sample, `viable F` fails. So the seat chooses EMPTY when `⟨B, EMPTY⟩` is viable,
    and PENDING otherwise.
  - `present` (`Spec/AC.lean:123-124, 298`) maps PENDING to EMPTY for a non-current block.
  - So the ballot extends `⟨B, EMPTY⟩`, and `e ≥` the honest count `> f`, even with wildcards,
    since equivocators shift `e` and `f` equally. That makes the caster choose EMPTY.
  - A seat that votes FULL sampled before `ts k + Δ`, which makes the proposer ready (§10). So
    `e = f = 0` needs every honest slot-k walk to stop below B.
- **Then nothing lifts `hmax` to `h(P) + 2`.**
  - **No timeout.** C′ (slot k) cannot time out B's entry (slot k−1), since `δt ≥ 6`.
  - **So C′ reaches `h(P) + 2` only by justifying B's entry.** That needs a quorum of rows naming
    B, hence honest rows from honest FG sources at B, hence honest live fast locks at or above
    `⟨B, pending⟩`.
  - Those come from slot-(k−1) origin votes for B confirmed optimistically (at least ¾ actual)
    before `ts(k−1) + 2Δ`.
  - Relay then delivers those votes and B to every slot-k seat before the freeze `ts(k−1) + 3Δ`.
    So B is in their frozen set, has a strict support majority, and is eligible and best at P. The
    seats then reach B, which is a contradiction.
- **B is the only route under the line hypothesis.** A block at `h(P) + 2` on another branch, or
  an off-line J at `h(P) + 1`, needs honest rows on a line the honest votes do not follow. That is
  (C), carried as a hypothesis.
- **If instead there is an honest sibling D of B carrying the votes,** D outscores B at P, so the
  proposer's walk never takes B.

### Revised verdict for §14

- **Under Healthy, relay and the (C) hypothesis, H2's trace is not realizable.** The older
  disjunct of `hSplitF` holds: either an honest vote crosses B's status (§10), or the walk cannot
  reach B through a non-viable parent.
- **`HealthyReadPoint.proposal` and `heal_after_reset` are not refuted.**
- **The `freshFullReady` extension is a hardening, not a required fix.** It makes the older edge
  independent of (C) and of FG heights. It is optional for fradamt.
- **B's older disjunct:** prove it from "every honest slot-k walk reaches B, or B's parent is
  viable", plus (C).
- **Not covered here:** G3's pre-GST slots, where relay fails. That case is §10's separate G3 gap.

## 14b. Concession on §14

- **§14 is withdrawn as a counterexample to the frozen rows. A3's points hold.**
  - **(a)** I supplied no reachable joint FG/cast frame. My own §14 update had already found that
    the two-height lag needs a failure of (C) under Healthy with relay.
  - **(c)** One divergent cast falsifies neither `HealthyReadPoint.proposal` nor `HealedFrom`. I
    did not trace the confirmed read at ≥ 6Δ, or a later honest non-descendant proposal within
    z, with the actual reset and `NetService`.
  - **(d)** `PromptHeads` guards only G4(b)'s Healthy disjunct. The Sleepy-plus-hold disjunct uses
    the sleepy invariant, not this replay. My "G4(b) not hit because of `PromptHeads`" was
    imprecise.
- **The fix claim is withdrawn too.** "Only removes options the proposer could not have taken" is
  false. When the proposer and the voter both sample after the freeze, the extended
  `freshFullReady` removes FULL from a voter that the proposer may legitimately have taken, if the
  voter has not yet admitted a current FULL descendant. **No Spec edit is recommended.**

### What B can prove for the older disjunct

The claim: if the caster takes FULL at an older edge B (`B.slot + 1 < s`), then the proposer was
ready for B's payload. The caster's FULL at an older split needs `fullEligible`, and there are
three cases.

1. **Strict FULL majority (`participants < 2f`).** Some honest slot-(s−1) vote extends
   `⟨B, FULL⟩`. Its caster sampled B before `ts(s−1) + Δ` (`tryHead`'s ready check). Then
   `SampleSound`, relay of the envelope, and `ServiceR` clause 3 make the proposer ready by
   `ts(s−1) + 3Δ − 1 < ts s` (§10, §12).
2. **`¬parentViable` with an honest vote on B's status.** If the vote extends `⟨B, EMPTY⟩`, then
   `e > f`, so the caster chooses EMPTY. If it extends `⟨B, FULL⟩`, this is case 1's sample.
3. **`¬parentViable` with `e = f = 0`.** Some block W in the caster's frame witnesses
   `hmax ≥ h(P) + 2` (or an off-line J).
   - **W descends from `⟨B, FULL⟩`, A3's (b).** The caster admitted W's FULL-binding ancestor only
     after sampling B (`missingDependency`, `Spec/Family.lean:159-163`).
     - If that admission was before the freeze, the §12 route makes the proposer ready.
     - If after, W was not in the caster's frame at the freeze. Its height still counts at the
       cast, so this subcase needs its own argument, which I have not given. The proposer then also
       lacks W (no sample), so its `parentViable` differs and the frames are not joint.
     - B should carry this as the open subcase: either show the caster's walk still meets the
       proposer's, or add the sample cut.
   - **W on B's line through `⟨B, EMPTY⟩`, or off-line.** This needs honest rows naming B's or
     another line's entry above `h(P)`, so honest FG sources there. Either honest votes then cross
     B (case 2), or (C) fails.
   - **W on an honest sibling branch D.** D carries the honest votes and outscores B at P, so the
     walk never reaches B.

**Net.** The older disjunct follows from cases 1–3 under Healthy, relay and (C), except subcase
3-after-freeze. That subcase is exactly where the optional sample cut would apply. B should state
it as a named open premise rather than assume it. **Status:** argued, not mechanised.

### 14c. The remaining case: B a viable head, no FULL child, frames equal up to slot k

- **Why this is the only case left.** As H2 notes, `hTree` plus admission readiness
  (`missingDependency`) rules out a FULL-binding child in the caster's frame but not in the
  proposer's. So the caster's FULL rests on `B ∈ viableHeads` with no FULL child.
- **The caster still needs `fullEligible` with `f = 0`, hence `¬parentViable Φ B`.** The frames
  agree up to slot k, so this holds at the proposer too. Both B viable and its parent P non-viable
  must hold in the same store.
- **Heights.**
  - `IsViable` (`Spec/FG/Store/View.lean:19-21`) with `h(B) = h(P)` cannot separate B from P.
    - If `hmax ≤ h(P)`, both are viable.
    - If `hmax = h(P) + 1`, B's viability needs `J ⪯ B` (or `hj + 1 < hmax`, which also makes P
      viable). J is an entry at height `h(P)`, and the entry of that height on B's chain is P's
      entry, which is `⪯ P`. So P is viable too.
  - So `h(B) = h(P) + 1` with `hmax = h(P) + 2`. Some block W at `h(P) + 2` is in the shared
    frame.
- **Where W can be.**
  - **On B's line through an EMPTY child.** W justifies B's entry, which needs a quorum of rows
    naming B. So honest FG sources at B, so honest fast locks at or above `⟨B, pending⟩`, which
    come from early optimistic origin votes.
    - Relay then gives every later seat B before its freeze.
    - With P non-viable (W is in the seat frames once the honest rows exist), B is eligible as
      P's child, and honest slot-k walks reach B.
    - Without the sample they choose EMPTY. `e > 0` gives `e > f`, so the caster chooses EMPTY.
  - **Off-line, or on another branch.** This is (C), or an honest sibling that outscores B at P.
- **Verdict.** This case is also excluded under Healthy, relay and (C). Together with §14b, the
  older disjunct needs no open premise beyond (C) once `hTree` is in place. The "after-freeze W"
  subcase of §14b is exactly H2's `hTree` exclusion. **Status:** argued, not mechanised.

## 15. The slot floor for high source locks

The question: the high-lock status carry asks for `σ + k ≤ L.slot` (`statusCutSource_highSourceLock`,
`Compat/StatusNoSplit.lean` on lane B). Is that margin closed under re-inserted anchors?

### Stock comparison (Goldilocks)

- **Stock floors high sources by the snapshot, not by a slot margin.** The reset is after the
  snapshot (`cutZ_lt_reset_of_snapshot_at`,
  `ConsensusLean/Instances/Goldilocks/Lemmas/Growing/Healing/Kernel/ResetSource.lean:41`). So a
  source above the reset height was first held after `cutZ`.
- **ePBS can mirror this unchanged.** The argument is about FG heights and lock-writing times, so
  block/payload separation plays no part.

### Verdict

- **The uniform margin does erode. It is the wrong invariant, and is not needed.**
  - Take L of slot `σ + k`. A live lock `l₀` at a cut in that slot has slot ≥ `σ` only
    (`expiry ≤ slot + k`).
  - At its next step, `l₀` gives `l₁` with slot ≥ `σ − k`, and so on.
  - So `σ + k ≤ L.slot` is not preserved.
- **A separate absolute floor holds instead.** It comes from highness alone, and it is closed under
  re-insertion.

### The invariant

`Q L n` holds when:
- L is in the lock store of v at the honest cut n;
- `resetCut g ≤ cutTime n`, or more generally v is honest at `resetCut`;
- `HighAt r H L.target.root`, with `H = resetHeight g`.

### The floor lemma

The claim: every L with `Q L n` has `slot(max g 0) + 2 ≤ L.slot`.
- **The original target was high.** Locks are v's own AC state. Unlock and `live` only move a
  target to an ancestor, and FG heights grow along ancestry. So if the current target is high, the
  target L was written with was high too: its block B has `h(B) > H`.
- **L was written after `resetCut`.** v wrote L at some time `τ`, holding B there. If `τ ≤ resetCut`,
  then v (honest at `resetCut`, by the cut clause) still holds B at `resetCut`, because the FG store
  is durable, including across restarts. Then `hmax_v(resetCut) ≥ h(B) > H = resetHeight`, a
  contradiction. So `τ > resetCut = ts(slot(max g 0) + 3)`.
- **That bounds the slot.**
  - An optimistic lock of slot s is written in slot s, so `s ≥ slot(max g 0) + 3`.
  - A regular lock of slot s is written at `ts(s+1) + 2Δ`, so `s ≥ slot(max g 0) + 2`.
  - Unlock keeps the slot.

### Why the invariant is closed

- **The high clause.** A re-inserted anchor or live lock `l₀` above a status node of L's high beacon
  is high, by `highAt_of_runExtends`.
- **The cut clause.** It is held at a later cut, so it still holds.
- **So `l₀` satisfies `Q`, and the floor lemma gives its slot.** No `σ + k` margin is needed.

### What this gives R

- **The premise to replace.** Replace `hfl : σ + k ≤ L.slot` with the floor lemma above, and take
  `σ := slot(max g 0) + 2`.
- **`hgσ : g ≤ ts σ`** holds by construction.
- **The committee bound** at slots ≥ σ follows from Healthy (§13).
- **The caveat to state explicitly.** Restrict the family to cuts at or after `resetCut`, or holders
  honest at `resetCut`. Before that, a node later compromised can hold a block above H.
- **Status:** argued, not mechanised.

## 16. Early high slow locks

The question: `ballotAbove_of_high_slow` needs `g ≤ ts(L.slot + 1 − k)`. Under §15's floor
(`L.slot ≥ slot(max g 0) + 2`), that fails for slow locks of slot below `slot(max g 0) + k`.

### Stock comparison (Goldilocks)

- **Stock has the same margin.** `regular_later_heads_at`
  (`ConsensusLean/Instances/Goldilocks/Lemmas/Growing/Healing/Report/RegularTransfer.lean:244`)
  assumes `hwarm : s₀ + k ≤ s`, with `gbar g + 4Δ ≤ ts s₀`. That is, the lock's slot is k slots
  into the post-GST window.
- **Why the margin is there.** It keeps honest voters' live old locks, which last up to k slots,
  post-GST. Pre-GST locks could block the transfer.
- **ePBS can mirror this unchanged.** No block/payload separation is involved.

### (a) Can such a lock matter? Yes, for large k

- **The carry family is anchored at the consumer's root lock `L₀`.** For a consumer at `b.slot`,
  `L₀.slot ≥ b.slot − k ≥ slot(max g 0) + k + 8`.
- **Members can be up to k − 1 slots older than `L₀`.** The carry generates members from casts of
  slot `> L₀.slot`, whose live locks have slot `≥ c.slot − k ≥ L₀.slot + 1 − k`. This is the
  erosion of §15, bounded relative to `L₀`.
- **So members can have slot `slot(max g 0) + 9` or so.** For k ≥ 10, that is below
  `slot(max g 0) + k`, which breaks SC's premise.
- **For k ≤ 9, the premise holds** for every member.

### (b) What covers it: the slot-s regular result, with the warm margin replaced by the seed

- **The lock's target sits under the same slot's regular result.**
  - A slow lock L of slot s is written by `AC.regular` with target `z ⪯ x`, where x is that call's
    regular confirmation of slot s (`Spec/AC.lean:257-264`, `path y → Extends Φ y x`).
  - So BallotAbove for L follows from BallotAbove for x: a ballot above x's beacon is above z's.
- **x has a sound post-GST majority.**
  - `s ≥ slot(max g 0) + 2`, so x's early support (before `ts s + 2Δ`) and its committee
    (observed at `ts s + Δ ≥ max g 0`) are post-GST.
  - The strict majority is honest-backed, and relay holds.
- **What remains to carry x: voters' old live locks must not block.** These are honest live locks of
  slot `≥ s + 1 − k`.
  - **Pre-reset (low) locks.** Their targets are at or below the reset seed S (SeedCarry). x is
    high, so it extends S (high nodes are above the seed). Hence low locks are below x, so they are
    compatible and do not block.
  - **Post-reset (high) locks.** These are in the carry family itself. The induction is on ballot
    order: their slots are lower, and their ballots come earlier.
- **This replaces `hwarm` by SeedCarry for the low locks.** The old-lock window may then start
  before GST.

### Recommendation for SC

- Add a variant `ballotAbove_of_high_slow_seeded`. Its inputs:
  - the regular result x of L's own call, with `z ⪯ x`;
  - `CommitteeHonestHalf r s`;
  - SeedCarry for low live locks;
  - the induction hypothesis for high locks of lower slot.
- Use the existing lemma when `g ≤ ts(L.slot + 1 − k)`, and the variant below that.
- **Status:** argued, not mechanised. It depends on SeedCarry stating "every honest live low lock
  after `resetCut` is at or below S, and every high node extends S". Check that SC's SeedCarry has
  this form.

### §16 addendum: below-floor locks on other branches at the first successor

- **Healthy plus DrainedAt does not give half the full committee on the source line in general.**
  - Healthy gives honest seats `> c/2` (βK = 1/2, charged at the horizon).
  - A regular result gives only a strict majority of participants. Honest slot-s votes may split,
    so "every honest slot-s vote extends L" is not implied.
  - The band is also reachable for large k (§16 (a)).
- **But it is not needed for below-floor locks.**
  - **Below the floor means low.** §15's floor is "high ⇒ slot ≥ `slot(max g 0) + 2`", for locks
    held by nodes honest at `resetCut`. Its contrapositive: a below-floor lock has a low target.
  - **Low means comparable.** SeedCarry, in the form recorded in §16, puts a low live lock held
    after `resetCut` at or below the seed S, and every high node extends S. So a below-floor lock
    on any beacon branch is an ancestor of the high source line, hence comparable with it, and
    `unlock` need not trim it.
- **Only at-or-above-floor high locks on other branches still need an argument.** Those are covered
  by the carry induction itself, since they are high family members of lower slot. Alternatively,
  for slots ≥ `slot(max g 0) + k + 1`, `AC.unlock_comparable` applies with the committee bound,
  once every honest slot-s vote is known to be on the line.
- **Status:** argued, not mechanised. It depends on SeedCarry having the stated form.

### §16 correction: SeedCarry is not needed, because pre-GST labels are unreachable

- **SC's facts.** The existing `SeedCarry` is weaker than §16 assumed. Its S is high and lies below a
  named proposal and later committee ballots; it does not dominate low locks.
- **The strong form is false in general.** Two honest camps with incompatible pre-GST low locks,
  both live after `resetCut`, admit no single S above both. That is X4's §3 item-4 window.
- **Per SC, post-GST labels need no fallback.** Every label whose slot start is post-GST can use the
  existing saved-read comparison, whatever its height.
- **No consumer reaches a pre-GST label.**
  - Every drained consumer at `b.slot` has `b.slot ≥ slot(max g 0) + 2k + 8` (§13).
  - Its root lock has `L₀.slot ≥ b.slot − k`.
  - The carry only looks at casts of slot `> L₀.slot`. Their live locks, whether family members or
    voters' locks on any branch, have slot `≥ c.slot − k ≥ L₀.slot + 1 − k ≥ slot(max g 0) + 9`.
  - So every label met is post-GST, for every k, and the GST-crossing band is unreachable.
- **What this corrects.** §16 (a)'s "matters for k ≥ 10" concerned only the old-lock window premise
  of `ballotAbove_of_high_slow`. That premise is moot once post-GST labels use the saved-read
  comparison. The SeedCarry-based cover in §16 (b) and the addendum is withdrawn as unnecessary.
- **Remaining check.** Every consumer's root lock really has slot `≥ b.slot − k`. This holds for
  `FastLocksComparable`. Confirm it for the other roots of the status carry.

### Seed dominance is false; the §16 correction replaces it

- **(i) is false.** The claim was that every live low lock held after `resetCut` is ⪯ S.
  - Healthy bounds committees only from `max g 0`, so before GST a committee can be mostly faulty.
  - **Trace:**
    1. In some slot `s ≤ slot(max g 0) − 1`, a faulty proposer releases two siblings X and Y.
    2. The faulty seats vote for both. Honest camp A optimistically confirms X; camp B confirms Y.
       Each confirmation needs ¾ actual signatures, and the faulty majority supplies them.
    3. The regular call at `ts(s+1) + 2Δ` (still pre-GST) can write slow locks with expiry `s + k`,
       X at A and Y at B, from each camp's saved rows. Pre-GST views differ.
    4. With `s + k ≥ slot(max g 0) + 3`, both locks are live after `resetCut`, held by honest nodes,
       with low targets.
  - X and Y are incompatible, so no S satisfies `X ⪯ S` and `Y ⪯ S`.
- **(ii) is unproved.** "Every high node extends S" is lock coherence after the reset, i.e. (C).
  It is not a consequence of `IsReset` or ResetSource alone.
- **Replacement for §16(b): nothing is needed.** Per the §16 correction, consumers only meet locks of
  slot `≥ slot(max g 0) + 9`, so every label is post-GST, and SC's saved-read comparison covers
  them. Low pre-GST locks like X and Y have expired, at `s + k ≤ slot(max g 0) + k − 1`, before any
  cast the carry considers (slot `> L₀.slot ≥ slot(max g 0) + k + 8`).

## 17. Two follow-ups: the §16 window for large k, and off-floor extra blocks (§11)

### (1) The §16 correction is incomplete for k ≥ 10

- **The gap.** Members of the carry family have slot `≥ L₀.slot + 1 − k ≥ slot(max g 0) + 9`. SC's
  premise `g ≤ ts(L.slot + 1 − k)` therefore still fails for k ≥ 10.
- **It is not just a premise artifact.** Any proof of BallotAbove for such a member L transfers L's
  slot-s regular result through slots `s + 1, s + 2, …`.
  - At the first successor, voters' live locks have slot `≥ s + 1 − k`. For k ≥ 10 these can be
    pre-GST locks, such as the X/Y camps in the seed-dominance trace.
  - A regular majority of participants does not force `unlock` to trim them, since that needs half
    the full committee.
  - So "post-GST labels are free of the old-lock window" holds only once `s + 1 − k ≥ slot(max g 0) + 1`.
- **I cannot name a lemma that avoids the window.** SC should say which saved-read comparison it
  means. If that comparison reads voters' live locks, it inherits the window.
- **What would close it**, any one of:
  - X4's (C)-AC window lemma: honest locks written at slot `≥ slot(g) + 3` are coherent, and
    pre-GST locks cannot block after `slot(g) + 3 + k`.
  - Consumers placed at `b.slot ≥ slot(max g 0) + 3k`, so that members satisfy the window. This
    means changing `drainTime`'s `2k + 5` to about `3k`, which is a contract change for fradamt.
  - Showing that members below `slot(max g 0) + k` never arise.
- **Stock.** Stock's `hwarm` (`RegularTransfer.lean:244`) is exactly this margin, and stock's
  consumers sit in its warm window. So stock pays for the margin rather than avoiding it.

### (2) Off-floor extra blocks

- **A is right that §11's stamp conjunct fails as written.**
  - §11 assumed that "seen by the proposer" implies "in the proposer's tree".
  - But `Store.onBlock` (`Goldilocks/Spec/FG/Store/Handlers.lean:59-65`) refuses a block that does
    not extend the store's F.
  - So a block X below the proposer's newer F′ can be in the proposer's seen set yet absent from
    its tree, while it sits in the caster's tree with an early stamp.
- **The replay still goes through with A's weakened conjunct** (stamp only for X with
  `p.frame.Anc p.frame.F X`).
  - The caster's walk descends only from its anchor `aq`.
  - The replay already takes the anchor order `aq ⪰ ap` as input (OW's `anchorOrder_of_tested_lock`
    and §8).
  - `ap ⪰ ⟨p.F.root, pending⟩` always holds: the anchor defaults to F, and live lock targets are in
    the frame tree above F.
  - So every node the caster's walk visits extends `p.F`. An off-floor X, one that does not extend
    `p.F`, is never visited, never eligible, and its votes affect neither the domain nor the
    best-child comparison.
- **When `AlignedStart` holds** (HealthyBatch contexts), the pinned F roots at `t − 1` already force
  `F_q ⪰ F_p`. Then off-floor X is not even in the caster's frame tree.
- **A's version is the right premise.** It is suppliable as in §11 for X above `p.F`.

### §17 (1), continued: the recursion into the GST window

- **(a) Yes, the lock is live, and it can block.**
  - A label-q lock has expiry at most `q + k`, and `live` requires `slot t ≤ expiry`, inclusive.
    So at l₀'s first successor `q + 10 = q + k` it is still live.
  - It is low, because it was written before `resetCut`.
  - `unlock` trims it at the cast of slot `q + 10` (batch `q + 9`) only if
    `2·|conflicting voters| ≥ committeeSize`. That needs essentially all honest slot-(q+9) seats to
    vote off its line.
  - Nothing guarantees that: l₀ carries a fast (¾ actual) or regular (strict participant)
    majority, not honest unanimity. So the lock can survive and set the voter's anchor.
  - This is exactly X4's §3 item-4 window (pre-GST anchors live up to `slot(g) + 2 + k`).
- **(b) Neither the seed nor the depth bound covers it.**
  - Seed dominance is false (§16).
  - The recursion's descent, via an earlier counted ballot of the parent source, uses only the
    absolute floor `slot(max g 0) + 2`. So a member can sit anywhere from that floor up, and its
    first successor can still see label q.
  - `olderLock_comparable_of_savedRead` (SC's `SlowCarry.lean:704`) needs GST at that lock's own
    label, so it cannot handle label q.
- **Stock comparison.**
  - Stock has the same snapshot cut: `cutZ g = ts(slot(gbar g) + 3)`
    (`ConsensusLean/Instances/Goldilocks/Milestones/Statements/Healing/Run.lean:52`).
  - Stock never applies the transfer below its warm window. `regular_later_heads_at` needs
    `s₀ + k ≤ s` (`Lemmas/Growing/Healing/Report/RegularTransfer.lean:244`), and
    `clean_window_timing_at` (`Lemmas/Growing/Healing/Clean/Timing.lean:25`) needs
    `cleanLabel a + k + 2 ≤ s`.
  - So stock's invariant is "sources at labels ≥ `s₀ + k`", where `s₀ ≥ slot(gbar g) + 1`. ePBS's
    mixed recursion breaks this because R's floor is only `slot(max g 0) + 2`.
- **The invariant that closes it.** Restrict the source family to labels ≥ `slot(max g 0) + k + 1`.
  Then every lock live at any member's first successor has label ≥ `slot(max g 0) + 2`, which is
  post-GST, so `olderLock_comparable_of_savedRead` applies. Two ways to get it:
  - **(A)** Prove the X4 item-4 window lemma, written at the honest votes of the window slots.
    Every live pre-GST-label lock at a cast of slot `≤ slot(max g 0) + k` is either comparable with
    every high source or trimmed. Members below `slot(max g 0) + k + 1` then need no `hBA`. This is
    the open (C)-AC early window.
  - **(B)** Shift the snapshot by k, so that high locks start at `slot(max g 0) + k + 2`. R's §15
    floor then becomes `slot(max g 0) + k + 2` by the same proof.
- **(i) Is a frozen statement at risk?** Not shown. I have no trace.
  - The consumers (`FastLocksComparable`, the healing rows) read at `b.slot ≥ slot(max g 0) + 2k + 8`,
    where every pre-GST label has expired.
  - A failure would need a pre-GST camp split to be renewed across the window, up to the consumer.
    X4's items 1 and 3 argue post-GST renewal of a split is impossible, but that is not proved.
  - So this is a proof gap, not a statement refutation.
- **(ii) The (C)-AC lemma.**
  - It is stated only in X4's analysis artifact, §3: "(C-AC) every honest fast lock written at a
    slot ≥ slot(g) + 3 is compatible with every other one". The item-4 window is the open part.
    The C-AC lanes (`work/epbs-m4-cac*`) carry the related work.
  - No consumer has it as a hypothesis. The D-lane FG-height hypothesis is about FG rows, not lock
    coherence, so the lemma must be proved.
- **Exact old → new for option (B)** (contract text; for A3 and fradamt only if (A) fails).
  `Statements/NetService.lean`, `resetCut`:
  - old: `def resetCut (g : Time) : Time := 4*r.1.ΔAC*(((max g 0)/(4*r.1.ΔAC)).toNat + 3 : Nat)`
  - new: `def resetCut (g : Time) : Time := 4*r.1.ΔAC*(((max g 0)/(4*r.1.ΔAC)).toNat + 3 + ep.k : Nat)`
  - **Knock-on:** every drain finishes k slots later. D1's budget then needs `resetCoeff` raised by
    `16k` (its `16·(2k + X)` term matched the old cut exactly). G1, G3 and G4(b) inherit the later
    drain. **Recommendation:** pursue (A) first.

### §17 (2), continued: the older-split parent at `p.F`

- **The question.** Can a block strictly below `p.F` be q-viable at the deadline cast, when q's J
  lags?
- **No, under HealthyRun with `NetService`.**
  - `p.F` was set from `σ.F` of some block X accepted by p, through `Store.updateFinality`
    (`Goldilocks/Spec/FG/Store/Handlers.lean:47-52`). A finalized pair `(h_F, T)` is pending only
    below X's current height. So `h(σ X) ≥ h_F + 1`, where `h_F = h(p.F)`.
  - `p.F` entered height `h_F` (pairs name entries `Th`). So every block strictly below `p.F` has
    height `≤ h_F − 1`.
  - p accepted X before its proposal at `ts(k+1)`, because tick duties precede deliveries at that
    time.
  - `NetService.block` therefore makes q accept X strictly before `ts(k+1) + Δ`, which is before the
    cast. Its ancestry premise holds because `q.F ⪯ p.F ⪯ X`, by FG finalized-chain compatibility.
  - So `hmax_q ≥ h_F + 1`. A block Z of height `≤ h_F − 1` then fails both `IsViable` clauses
    (`View.lean:19-21`): `hmax ≤ h(Z)` is false, and so is `h(Z) + 1 = hmax`.
- **D1's premise is therefore supplied.** "Every q-viable old ancestor of Q is not strictly below
  `p.F`" holds, because no such block is q-viable. Inputs: `NetService`, finalized-chain
  compatibility, and the fact that X entered a height above `h_F`.

## 18. Design check: avoiding BallotAbove for early slow members

### Stock comparison (Goldilocks)

- **Stock never needs BallotAbove inside its warm window.** It applies `regular_later_heads_at`
  only for `s₀ + k ≤ s` (`Lemmas/Growing/Healing/Report/RegularTransfer.lean:244`).
- **Its consumers sit at clean labels** `cleanLabel a + k + 2 ≤ s` (`Clean/Timing.lean:25`).
- **Option (C) below is the ePBS mirror of that discipline.** It does not change the snapshot.

### (1) A concrete (C)

- **The window.** Let `W := slot(max g 0) + k + 2`.
- **Fact W.** At any honest cast of slot `≥ W`, every live lock has label `≥ W − k = slot(max g 0) + 2`.
  - A lock is live only while its slot is at most its expiry, and the expiry is at most label + k.
  - Pre-GST labels are `≤ slot(max g 0)`, so they expire by slot `slot(max g 0) + k < W`.
  - So every comparison at such a cast involves post-GST labels only. SC's
    `olderLock_comparable_of_savedRead` (`SlowCarry.lean:704`, GST at the lock's own label) applies
    there, as do the quorum comparisons.
- **The invariant.** BallotAbove is restricted to ballots from W on:
  `BallotAboveFrom W L := ∀ c j, EmittedAt r c j → max (L.slot + 1) W ≤ c.slot → … → BallotAbove r L.target.root c`.
  The status-carry family Q is unchanged, using R's absolute floor. Every `hBA` use is replaced by
  `BallotAboveFrom W`.
- **Why the restricted form holds where the full form fails (Joint's run).**
  - L_Y has label `q' ≤ slot(max g 0)`, so it expires before W.
  - Post-GST, camp Y writes no new lock on Y:
    - optimistic confirmation needs ¾ actual, and the committee bound plus 30 of 79 rule it out;
    - regular confirmation needs a strict participant majority, and 30 of 79 is not one.
  - From slot s−1 on, every honest reader holds the regular high X lock.
  - So at casts of slot `≥ W`, camp Y's anchor falls to the X lock or above, and its ballots
    extend X.
  - The failing ballots in Joint's run all have slot `< W`.
- **Consumer changes.**
  - **`StatusFinal.sourcesComparable_before`, `StatusCover`, `StatusConfirmNoSplit`.** They are
    consumed at casts of slot `≥ b − k ≥ slot(max g 0) + k + 8 ≥ W`. Their `hBA` arguments are
    ballots emitted at or after those casts' counted batch, of slot `≥ W − 1`. Restate the consumed
    premise as `BallotAboveFrom (W − 1)`, or move the casts up by one, to match.
  - **`statusLockNoSplit_of_sources_by`, the recursion.** When the parent source's first counted
    ballot has slot `< W`, do not recurse with `hBA`. Instead compare l₀ with the cast's lock directly
    by the saved-read comparison: both are live at the current cast, of slot `≥ W`, so both labels
    are post-GST (Fact W). Recursion through `hBA` remains only for counted ballots of slot `≥ W`,
    where `BallotAboveFrom W` holds. This removes SC's q+18 → q+9 descent below W.
  - **The base case.** Pairwise comparability of live high locks at the first cast of slot W comes
    from the saved-read comparison alone.
- **Residual risk.** The saved-read comparison must give pairwise comparability for any two
  post-GST-label live locks at a cast, not only the inherited-versus-source pair. If it only covers
  the latter, the base case needs that generalisation. That is a lemma-shape question for SC, not a
  counterexample.

### (2) Option (B), if (C) fails

- **The exact old → new is as in §17.** It is a contract change in `Statements/NetService.lean`,
  `resetCut`, adding `ep.k`.
- **Knock-ons.**
  - The reset moves at least k slots later, so `drainTime` and every `DrainedAt` read move about k
    slots later.
  - The healthy rows' budget grows, because the reset now completes about 4k delays later. So
    `resetCoeff` and the contract's `heal` coefficient (`40k + 28·timeout + 44X + 75`,
    `Statements/Protocol.lean:21`) must grow.
  - My earlier "+16k" for `resetCoeff` was a guess. D1 must recompute it from its derivation.
  - **The `heal` change is a headline contract change.**
  - G1, G3 and G4(b) inherit the later drain through `FGDrained` and `RecoveredDrained`.
- **Recommendation.** Pursue (C). The design rule judges protocol on merits; (B) costs protocol
  liveness (a later heal) to buy proof convenience. Use (B) only if the base-case comparison fails.

## 18b. Refining (C): fast younger locks and the attestation consumer

### Stock comparison (Goldilocks)

- **Stock: no status, so no resolution gap.** Stock votes name roots and are support as soon as
  held, so a stock optimistic quorum is a conflict count at every receiver.
- **ePBS-only: a held FULL vote whose envelope is missing is unresolved.** It is a participant but
  not a conflict for `unlock` (`Spec/AC.lean` `unlock`, `Spec/Ballots.lean` `Declaration.merge`).
  This comes from block/payload separation and is decision 1's mechanism (§S-X4).

### (1) Fast younger locks, compared by their own quorum

The claim: a fast lock Y of label j ≥ `slot(max g 0) + 1`, written by an honest node, makes every
older lock O that is incompatible with Y and held by an honest node o be trimmed at o's first cast
of slot `j + 1` or later. So O cannot block. This replaces the saved-read comparison when the
younger lock is fast.

- **Regular-fast f** (`Spec/AC.lean:257-264`).
  - The writer has `committeeSize ≤ 2·V.score(Extends y)` over early support, meaning votes resolved
    at the writer before `ts j + 2Δ`.
  - The writer holds those votes, their blocks and their envelopes. It relays them all, so o has
    them by `ts j + 3Δ − 1 < freeze(j+1)`.
  - At o's slot-(j+1) unlock (batch j), they are resolved conflicts against O, and there are at
    least `c/2` of them. So `2·conflicts ≥ c`, and O is trimmed.
  - **This holds under the current Spec.**
- **Optimistic** (`Spec/AC.lean:236-243`).
  - `optimisticSelect` counts `actual`: held votes, including unresolved FULL votes.
  - A FULL vote whose envelope was withheld counts toward Y's ¾ at the writer but is never a
    conflict at o. This is exactly X4's renewal mechanism, so O can survive.
  - **The current Spec does not support the comparison.**
  - **Under decision 1's (a′)** (optimism counts only resolved votes), the writer's ¾ are resolved
    there. Relay then resolves them at o by the freeze, as above, so `2·(3c/4) ≥ c` trims O.
  - **Under X4's (b)** (unlock counts held in-tree votes as conflicts), this holds directly.
- **The base case and the recursion cut of (C)** are therefore repaired, given decision 1 (a′) or
  (b), for every fast younger lock.
- **Slow younger locks** keep the saved-read comparison, which needs an actual read at the older
  label.

### (2) The lower bound in `StatusFinal.sourcesComparable_before`

- **The witnesses have a lower bound.**
  - The attestation is an honest FG row counted above H, so it was signed after the reset signature
    a, at a time after `resetCut` (F1).
  - Its source comes from `toFG`, which reads only fast live locks with `slot t ≤ l.slot + 2`
    (`Spec/AC.lean:401-407`). So the counted witnesses are fast locks of label
    `≥ slot(resetCut) − 2 ≥ slot(max g 0) + 1`.
- **So this consumer meets only fast sources.** Fast sources need no W restriction: by (1), their
  quorum trims conflicting older locks from label + 1 on, which gives their BallotAbove.
- **The restructuring.** Split the family by lock kind:
  - fast members: full BallotAbove from label + 1, via (1);
  - slow members: `BallotAboveFrom W` (§18).
- **`sourcesComparable_before` then uses only the fast branch.** The cast-anchored consumers
  (`StatusCover`, `StatusConfirmNoSplit`, `statusLockNoSplit_of_sources_by`) use the slow branch
  only at casts of slot `≥ W`.

### Verdict

- **(C) is repairable,** but its fast-optimistic case depends on decision 1. With (a′) or (b)
  adopted, (C) holds as refined.
- **Without a decision-1 fix, (C) fails for optimistic fast locks, and so does (B).** Shifting the
  reset cut does not stop optimistic renewal through unresolved FULL votes. So (B) is not a
  substitute for decision 1.
- **Recommendation:** take (C), conditioned on decision 1. Do not take (B) to fradamt on this
  evidence.
- **Status:** argued, not mechanised.

### 18c. Which steps of (C) are same-caster

- **Same caster: use LockChain, with no floor, no saved read, fast or slow.**
  `Family.frame_wellFormed_atCut` and `AC.live_comparable_of_chain` cover these steps:
  - **The base case,** read per caster: pairwise comparability of the live locks at one honest
    node's first cast of slot ≥ W. Two different casters' locks are not compared there.
  - **The recursion cut,** whenever the parent source L is itself live at the caster's cast, which
    includes L = the caster's own earlier lock that is still live.
  - Under either step, Fact W and the saved-read comparison are not needed.
- **Cross-node or historical: these still need an argument.**
  - **The recursion cut when L is not live at the caster.** L may be another node's lock, or the
    caster's own lock that has expired or been trimmed. The step needs `l₀` (live at the caster)
    against L.
    - If L is fast, use (1) of §18b: L's quorum trims any incompatible older lock at the caster from
      `L.slot + 1` on, and makes the caster's walk extend L. That needs decision 1 for optimistic
      L. And `l₀` is younger than L at that cast, so the comparison runs the other way. It holds
      only if `l₀` was written on an anchor that already extends L, which is L's BallotAbove at
      `l₀`'s writing cast.
    - If L is slow, use `BallotAboveFrom W` at `l₀`'s writing cast (slot ≥ W).
    - So the residual is exactly L's carry at the cast that wrote `l₀`. It is cross-node by nature.
  - **`StatusFinal.sourcesComparable_before`.** The attestation witness is another node's fast
    source, so this is cross-node, through the fast branch of §18b (1).
  - **`StatusCover` and `StatusConfirmNoSplit`.** They compare the caster's walk and confirmations
    with a historical source L, so they are cross-node, through L's carry (fast quorum or slow
    `BallotAboveFrom W`).
- **Net.** SC is right that the same-caster comparison is free. Every remaining step reduces to one
  cross-node fact: the carry of a historical source L at some later honest cast, of slot
  `> L.slot` (fast) or `≥ W` (slow). §18 and §18b supply it, the optimistic-fast case conditional
  on decision 1.

**Update.** Decision 1's (a′) is approved and on main (1e788c7d3a): optimism counts only resolved
votes. The optimistic-fast case of §18b (1) therefore holds, and route (C) is unconditional.
Option (B) stays shelved.

## 18d. SC's floor for genuine slow sources

- **The claim.** A slow (z) lock L with a high target and label q has `q ≥ slot(max g 0) + k + 1`.
  So its first successor is ≥ W.
- **The check:** the claim holds, for a holder honest at `resetCut`.
- **What z requires.** `AC.regular q` writes z only when every label j with `q − k < j < q` has
  `U.saved j = some w` and `Extends Φ y w`, where y is the lock target (`Spec/AC.lean:260-264`).
- **Each saved row is high.** The heights of y's block lie below w's, and heights are fixed per
  block. So y high implies w high.
- **Each saved row was written after `resetCut`.**
  - `saved j` is written only by the node's own `AC.regular j`, which runs at `ts(j+1) + 2Δ`.
  - `restart` keeps `saved` (it clears only `heads` and `ptc`). A missed call leaves `none`, which
    fails z.
  - At that write the node held w's block in its frame, and the FG store is durable.
  - If `ts(j+1) + 2Δ ≤ resetCut`, the node, honest at `resetCut`, would have `hmax ≥ h(w) > H` at
    `resetCut`, a contradiction. This is `resetCut_lt_of_high`.
  - So `ts(j+1) + 2Δ > ts(slot(max g 0) + 3)`, which gives `j ≥ slot(max g 0) + 2`.
- **The floor.** The earliest such label is `j = q − k + 1`, and the window is nonempty since
  `k ≥ 2`. So `q ≥ slot(max g 0) + k + 1`, and the first successor `q + 1 ≥ W`.
- **Consequence for Joint's run.** A slow high member below `slot(max g 0) + k + 1` cannot be a z
  lock. With `2·49 < c` it is not a regular-fast f lock either. So Joint's below-W slow member does
  not exist as a high source lock. Its high regular result writes a record, not a lock. Any genuine
  slow member already sits at or above W, so the full-window slow carry needs no restriction there.

### §17 (3): the caster's F ahead of the proposer's

- **(1) The lag is reachable.** FG finality bits also come from attestation messages, and a faulty
  validator can deliver its signed attestations to the caster alone. So q can finalize
  `q.F ≻ p.F` while p has not.
  - Under `AlignedStart` the F roots are pinned equal at `ts(k+1) − 1`, but q's F can still advance
    between then and its cast.
  - Under HealthyRun alone, there is no pin at all.
- **(2) D1's fix is sound for membership and for the edges below `q.F`.**
  - **`q.F` is in p's tree.**
    - The cast extends Q, so Q is in q's frame, so `q.F ⪯ Q`.
    - `q.F` is finalized, so its slot is below k+1 and `q.F ≠ Q`. Hence `q.F ⪯ R`.
    - p holds R, and stores are ancestor-closed, so p holds `q.F`.
  - **The checkpoint is well defined.** ap and `⟨q.F, pending⟩` are both ancestors of R's node, so
    they are comparable and their max exists.
  - **Edges below `q.F` are never visited by the cast.** The cast starts at `aq ⪰ ⟨q.F, pending⟩`,
    since the anchor defaults to F and live lock targets lie in the frame above F.
  - **Restricted `hSub` is suppliable.** p-blocks above `q.F` were accepted by p before `ts(k+1)`.
    `NetService.block` puts them at q before the cast, with ancestry since `q.F ⪯ B`. That covers
    score transport and rival reflection above `q.F`.
- **Residual: the split at the checkpoint `q.F` itself, when ap is strictly below `⟨q.F, ·⟩`.**
  - **The asymmetry.**
    - At q, `q.F`'s parent is outside the frame tree, so `parentViable q.F` is false and FULL at
      `q.F` is eligible without a majority.
    - At p, that parent may be a p-viable head, and then FULL needs a strict majority.
  - **If honest slot-k votes cross `q.F`'s status on R's line** (extend `⟨q.F, st_R⟩`), the choices
    agree. For st_R = FULL, p had the majority and q has `e ≤ f`. For st_R = EMPTY, `e > f` at both.
  - **If `e = f = 0` at `q.F`,** q takes FULL whenever `⟨q.F, FULL⟩` is viable at q, while p (with a
    viable parent) takes EMPTY. They diverge if R binds `q.F` EMPTY.
  - **Two ways to close it:**
    - **(a)** Use the §17 (2) height argument in reverse. If `q.F`'s justifying block, at height
      `≥ h(q.F) + 1`, was accepted by an honest node by `ts(k+1) − Δ`, then p holds it at `ts(k+1)`.
      So `q.F`'s parent, at height `≤ h(q.F) − 1`, is not p-viable, and both choices follow `e ≤ f`.
    - **(b)** Use a named premise: honest slot-k votes extend `q.F`'s status on R's line. For
      example, PSP's prefix fact with `ap ⪰ ⟨q.F, st_R⟩`.
  - Without either, this is an open sub-case. I have not built a run for it.

### §17 (3), residual: does `e = f = 0` at `q.F` occur?

- **Finality and heights come only from blocks.** `Store.onAttestation`
  (`Goldilocks/Spec/FG/Store/Handlers.lean:24-25`) only adds to the pool. Chain states, and hence
  `σ.F`, `σ.J` and heights, change only through block attestations in `stateTransition`.
- **So the lag needs a late block.** q's F advanced to T = `q.F` at some accepted block Y whose chain
  finalizes T. "Withheld faulty attestations" means withheld blocks Y that carry them.
  - If an honest node accepted Y by `ts(k+1) − Δ`, relay gives Y to p by `ts(k+1)`, and the lag
    disappears.
  - So in the residual, q accepted Y in `(ts(k+1) − Δ, cast)`. For the same reason, option (a)
    (T's justifying block X reaching p in time) is not guaranteed, because X ⪯ Y may also be
    delivered late.
- **So the residual must be excluded by heights and quorums, as in §14c.** Let `h = h(T)` and
  `H = resetHeight`.
  - **Case `h ≥ H + 1`.**
    - T entered h by justifying its predecessor entry. T's own entry was then justified at some X ⪯ Y,
      so X carries a q-quorum of rows naming T at height h.
    - Above H those are post-reset rows from honest FG sources at or above T on T's entry chain. So
      honest fast locks sit at or above `⟨T, ·⟩`, written from honest votes or optimistic quorums at
      or above T.
    - Relay gives the honest slot-k seats those votes and T before their freeze, so T is eligible
      and best at its parent in their walks.
    - So the seats cross T's status, `e + f > 0`, and with honest seats more than half, the
      majority side wins at both p and q. No divergence.
    - Exception: (C) fails, i.e. the rows come from incompatible honest sources.
  - **Case `h ≤ H`.**
    - T's parent has height `≤ H − 1`.
    - In a drained run at slot `k + 1 ≥ u + 1`, p holds a block of height `≥ H + 1`. By
      `hHigh_of_drained`, an honest ballot of slot `≥ u` names a block b with
      `h(σ b) ≥ H + 1`. Its block is relayed to p by `ts(k+1)`.
    - So `hmax_p ≥ H + 1 ≥ h(parent) + 2`, and T's parent is not p-viable.
    - Both sides then decide FULL by `e ≤ f`, which agree.
    - This needs `Q.slot ≥ u + 1`, i.e. an honest slot-k ballot with `k ≥ u`. At `Q.slot = u`
      exactly, use `resetHeight_le_hmax_after_service` (`hmax_p ≥ H`), which covers only
      `h ≤ H − 1`. The boundary `h = H`, `Q.slot = u` stays open.
- **Verdict.** Excluded under Healthy, relay, the drain and (C), except at the boundary
  `h(q.F) = H` with `Q.slot = u`.
  - D1 can carry that boundary as a named premise, `hmax_p ≥ h(q.F) + 1` at the proposal.
  - Or D1 can require `Q.slot ≥ u + 1` in the replay's uses. Consumers sit at slots well above u.
- **Status:** argued, not mechanised.

## 19. FG timeouts on an adversarial line

The question: §14c assumed that W's step to `h(P) + 2` is a justification. Can an FG timeout raise
heights along an adversarial line `B → … → W` instead, while the honest votes stay at P?

### Stock comparison (Goldilocks)

- **The FG is shared.** `timesOut` needs `q ≤ |prog|` and `ThSlot + δt ≤ s`
  (`Goldilocks/Spec/FG/State.lean:205-206`).
- **Prog bits come only from rows naming the chain's own entry.** That is
  `a.h = σ.h ∧ a.T = σ.Th` (`processAtt`, `validAtt`). Stock's outage geometry
  (`above_of_hi_height_at`, `Lemmas/Growing/Outage/S5Geometry.lean:46`) relies on the same fact.
- **ePBS can mirror this unchanged.**

### (1) Timeouts need the same honest rows as justification

- **A timeout step needs a quorum of rows naming the entry.** For a chain to leave height h by
  timeout, the block needs q rows (target or timeout) naming the chain's entry at h.
- **Each of those rows names its signer's source entry.** Every honest row, target or timeout, names
  its source's entry: `createAtt_names_source_entry`, checked in `scratch/adv2/PersistsFGViability.lean`.
  The timeout variant comes from the same `heightPair` (`Goldilocks/Spec/FG/Client.lean:63-67`).
- **A quorum has an honest row.** `q > faulty` under Healthy (`quorum_has_honest`).
- **So either kind of step needs an honest source on that line at that height.** Raising the
  adversarial line by timeout is no easier than by justification.
- **For general `Q.slot`, including pre-drain and pre-GST, timeouts are not excluded.** Old honest
  rows, from pre-GST camps, stay valid for their entry forever. So an adversarial line can rise
  through heights `≤ H + 1` by timeout using them.
- **For the replay's consumers, with `Q.slot ≥ u + 1`, timeouts are excluded except through (C):**
  - **Steps at heights `≤ H` are irrelevant.**
    - Every honest slot-k ballot has `k ≥ u`, so `hHigh_of_drained` makes it name a block of height
      `≥ H + 1`.
    - Relay gives those blocks to p and to q by the freeze, so both have `hmax ≥ H + 1`.
    - A parent P with `h(P) ≤ H − 1` is then non-viable symmetrically at p and q, so the split
      decisions agree.
    - And the walks follow the honest high votes, not a line stalled at P.
  - **Steps above H need post-reset honest sources on W's line.**
    - A step from `h(W) − 1 ≥ H + 1` (timeout or justification) needs an honest row naming the entry
      X at `h(W) − 1`.
    - That row was signed after the reset signature (F1). Its source is at or above X.
    - `toFG` takes the source as the deepest domain ancestor of a live fast-lock target
      (`Spec/AC.lean:401-407`), so the source lies below some honest post-reset high fast lock.
    - So X lies under an honest post-reset high fast lock. If that lock is off the honest line, that
      is a failure of (C). If it is on the honest line, the honest votes cross B, as in §14c.

### (2) The form OH should state

- **`PostResetCoherent`, derived rather than assumed.** For every block W in an honest store with
  `h(W) ≥ H + 2`, the entry X of W's chain at height `h(W) − 1` lies below the target beacon of an
  honest post-reset high fast lock.
- **Its supply:**
  - `createAtt_names_source_entry`;
  - `quorum_has_honest`, under the Healthy fault bound at the horizon;
  - `toFG`'s fast-lock definition;
  - F1 (no honest signature above H before the reset).
- **What remains is (C)'s compatibility of those locks with the honest line.**
- **Restriction:** `Q.slot ≥ u + 1`, which puts the honest slot-k ballots at `k ≥ u` so that
  `hHigh_of_drained` applies.
- **The boundary `Q.slot = u`** is the same open boundary as in §17 (3).

### (3) No trace

- In the consumers' range, a timeout raise is excluded by the same quorum fact as a justification.
- Outside that range, at `Q.slot ≤ u`, no frozen row consumes the replay.

### §17 (4): viability of shared old line nodes

- **(1) The store-level drop is real, but in a run it needs a newer height carrier at q,** and there
  are only two kinds.
  - **(a) A carrier on the honest line, for example Q itself** (slot k+1, current, so in S).
    - Line nodes below it keep a viable descendant in S, so they stay in `viableTree S` and keep
      domain membership.
    - Any other on-line carrier D with slot `≤ k` and absent from p is an extra block. §11's guard
      gives it a stamp `≥ freeze`, so D ∉ S.
    - D's extra heights above H need honest post-reset rows naming D's entries (§19). Those need
      honest fast locks at or above D, written from early honest votes. Relay would then have put D
      in p's tree, a contradiction. So D adds no height beyond Q's line unless (C) fails.
  - **(b) A carrier off the honest line.** Above H it needs post-reset honest sources there (§19),
    which is (C). At heights `≤ H` it is irrelevant (§19), because the honest slot-k targets at
    `≥ H + 1` dominate both stores' `hmax`.
- **(2) The replay needs q-viability of one witness, not p ⇒ q viability of each line node.**
  - **What it needs:** every line node from the checkpoint up to R in `viableTree S` at q. A single
    q-viable line descendant in S suffices, namely Q.
  - **Q's q-viability** holds unless an extra or off-line block raises `hmax_q` above `h(Q) + 1`
    through post-reset honest rows. Per (1), that is (C).
  - **A line node that is non-viable at q but viable at p only relaxes gates.**
    - Its children become eligible without a majority.
    - The line child still had a strict majority at p (that is why p took it), so it is still best
      at q.
  - **The one place it matters is the older split below that node.** `parentViable` turns false at
    q, so FULL becomes eligible without a majority. This is the §17 (3) residual pattern, and it is
    closed the same way:
    - honest votes cross the status, so the majority side agrees at both; or
    - the height argument: with `Q.slot ≥ u + 1`, both stores have `hmax ≥ H + 1`.
- **Supply list for D1:**
  - Q q-viable, via (C);
  - p's strict majority for the gates;
  - the §17 (3) argument for the older split.

  Per-node p ⇒ q viability is not needed.
- **Status:** argued, not mechanised.

### §17 (4b): head viability of the proposer's tip R at the caster

Stock comparison:
- `viableHeads` is stock: `Goldilocks/Spec/FG/Store/View.lean:19-32` (`IsViable` reads `hmax`, `hj` and `J` over all held blocks).
- Stock reads only block viability (`Goldilocks/Spec/AC/ForkChoice.lean:32`).
- ePBS reads `B ∉ Φ.viableHeads` in the old-child gate (`EpbsGoldilocks/Spec/ForkChoice.lean:100`). That gate is where the head form matters.

Correction to §17 (4): the last edge at R needs `R ∈ q.viableHeads`, as D1 says. The strict-majority remark covers earlier edges only.

Claim: `R ∈ q.viableHeads` holds, under these premises:
- `R ∈ q.tree`;
- `q.F ⪯ R`;
- `h(R) ≥ H+1`;
- fewer than `q` faulty validators;
- honest attestations above H, in blocks q holds, name entries compatible with Q.

The last premise follows from the replay hypothesis "honest heads at slots ≤ k are line nodes ⪯ R". It covers slot-(k+1) attestations because an attestation naming Q counts only in a descendant of Q, which q cannot hold, since future slots are ignored (`Family.lean:243`). The proof does not use p-viability.

Route:
- If `R.slot = k`, apply `mem_viableHeads_of_line_top` (`ProtocolBlocks/.../LineViableHead.lean:32`) at R. Its `hslot` holds because held blocks have slot ≤ k+1.
- If `R.slot < k` (slot k skipped), apply it at Q. This gives `hmax_q ≤ h(Q)+1`. Then step down to R:
  - `h(Q)=h(R)`: R and Q have the same `IsViable`. `J_q = Q` is impossible, because Q entered no height.
  - `h(Q)=h(R)+1`: the top entry at `hmax_q − 1` is honestly targeted and compatible with Q, at height `h(R)+1`. So it is Q. But a quorum naming Q lies in a descendant of Q, which q does not hold. So `hmax_q ≤ h(R)+1`. A justification at `h(R)` is likewise `Th_R ⪯ R`, or else `hj_q + 1 < hmax_q`.

Why "compatible with R" is not enough:
- Take a rival side above R (old D with entry E ⪰ R at height `h(R)+1`) carrying honest attestations naming E.
- A withheld extra block X then completes a quorum at `h(R)+1` and is released only to q. X ∉ S, but `hmax` reads every held block, so `hmax_q = h(R)+2`. Then R is not a viable head at q, and if X justified E, Q is not either.
- This needs honest heads on D's side at some slot in (R.slot, k]. The replay hypothesis excludes that.

Status: argued, not mechanised.

### §20: cross-caster status cover, case B = L's beacon (moot)

**Closed as moot.** `StatusCoverInput` assumes L's beacon is in the cast frame. That frame sits above the cast-store F, so B is never strictly below F. The fix is to restate `hFB` relative to the cast store.

**Side remark, recorded in case the witness comes back.** The candidate witness was a fast lock of slot ≥ c.slot−1 that sources F's justification. It is not guaranteed to exist:
- F's justification can come from much older rows.
- `AttSourcedByLock` bounds the source lock's slot only from below, through `HighSourceFloor`.
- What would be needed instead is a source lock of slot ≥ L.slot+1. Such a lock carries L above it, giving L.target ⪯ l.target as nodes.

### §21: OH's slot-k-lock trace against hHead (older viable-head FULL)

**Stock comparison.**
- Stock gates a candidate child X of a beacon on the head viability of X's own parent (`Goldilocks/Spec/AC/ForkChoice.lean:32`).
- ePBS's older status choice at B gates ⟨B,FULL⟩ on the viability of B's *parent* P (`EpbsGoldilocks/Spec/ForkChoice.lean:44-63`: `parentViable` is described as "the waiver looks up the beacon's parent root").
- So the waiver for a choice made at B reads a node one level further down than stock does. §17 (4b) protects B's head viability across stores. Nothing protects P's.

**Verdict: the trace is valid at run level (argued, not decide-checked).** It refutes hHead/hReach, and with them the replay inputs `hTree` and `hViable`, and `DeadlineCastsTarget`. It does not refute `ProposalReads` (G4(b)), whose HealthyBatch assumes PromptHeads at Q's slot. Whether a frozen Correct row fails depends on the reset route: `HeadsTargetProposal` → `SameReaderReport` → `report_follow`. Not yet traced to a row.

**Trace.** n = 10 validators, 3 faulty (< n/3), FG q = 7.
- Slot k−1: faulty proposer, block B. B enters height h(P)+1 by including a quorum at h(P) for P's entry. B is released late. 3 honest seats vote B and 4 vote P.
- Faulty slot-(k−1) votes for B reach 3 honest nodes before the freeze ("crossers") and are relayed to the other 4 after it.
- Slot k: faulty proposer.
  - The 3 crossers see a majority for B and vote ⟨B,EMPTY⟩. They lack the envelope, because B's builder is faulty.
  - The 4 others stop at P, which is a viable head for them.
  - The faulty seats vote ⟨B,FULL⟩.
  - Faulty votes are also sent to 4 honest nodes before ts(k)+2Δ. Those nodes see the B-subtree at 6/10 ≥ c/2 and take regular fast locks on B. Their FG sources become B, so they target (h(P)+1, B).
- The faulty slot-k proposer builds W (slot k, child of B) carrying 4 honest and 3 faulty rows: a quorum of 7 justifying B's entry.
  - W reaches every honest slot-(k+1) caster q just after ts(k+1). It is outside AlignedStart's t−1 window.
  - W reaches the honest proposer p only after p's read.
  - The builder releases the envelope and data to the casters in time.
- At q: hmax = h(P)+2 and J = B. B is a viable head and P is not.
  - `olderStatus`: f = 3 (faulty), e = 3 (crossers), so the FULL waiver plus `e ≤ f` gives FULL.
  - The walk stops at ⟨B,FULL⟩ (W has no majority).
- At p (no W): P is viable, and FULL needs 10 < 2·3, which fails. So p takes EMPTY *whether or not it is ready*, and Q binds B EMPTY.
- Every honest slot-(k+1) caster votes ⟨B,FULL⟩, so Q gets no honest HEADs.

**(a) The FG quorum is met** with 4 honest crossers-or-lockers plus 3 faulty. Honest rows naming B need only honest fast locks on B, which faulty votes delivered before 2Δ create.

**(b) The split views are reachable after GST.** They need a faulty proposer at k−1, a faulty proposer at k (so no honest view merge), and selective timing of faulty votes around the freeze. Drained, Healthy and Q.slot ≥ u+1 exclude none of these. The replay hypothesis "honest heads ⪯ R" also holds, because P and B are both on the line.

**Correction to §17 (4).** I closed the older split under a non-viable line node with "honest votes cross the status". That is hReach, and this trace breaks it.

**Fix options.**
- (iii), the readiness cut: does not help, because p's choice does not depend on readiness.
- (ii), H > 3F: rules out the slot-k lockers (they need e + f ≥ c/2 with e ≤ f, so f ≥ c/4). Slot-(k−1) locks on B can still source the rows. Not shown sufficient.
- (iv) / premise: parent-viability agreement for line beacons, as `split_replay`'s `hParent` already assumes. As a run-level premise it is unnatural.
- (v), Spec change: key the older FULL waiver on B's own head viability (`¬ B ∈ Φ.viableHeads`), mirroring stock. §17 (4b) then gives agreement: B is a viable head at q under hT relative to Q. This is a protocol change, so it goes to A3 and fradamt. The docstring calls the parent lookup deliberate, and I don't know its reason.

### §22: Refined's witness hW for `fastLocksComparable_of_drained`

**Stock comparison.** Stock's `hdomain` (`Goldilocks/Lemmas/Growing/Healing/Kernel/VoteDomain.lean:33-185`) splits on the voter's justified height:
- high: the justification row is lock-sourced, and the lock is on the line;
- low: F is finalized at most at H, so it lies below every high block (`LowFinalized.lean:136`).

ePBS already has the same split in `voterFinalized_comparable` (`Compat/CarryRun.lean:71`). hW follows that pattern, and nothing ePBS-specific (payload status, PTC, envelopes) enters.

**Verdict: HOLDS (argued).** Witness construction, with p the proposer of C at event i and s = C.slot−1:
- **Low case** (`hj_p ≤ H`): F_p ⪯ every held block of height > H (G1.2, `F_anc_of_hj_lt_h_of_safe`).
  - Take any horizon-honest seat ballot a of slot s (`honest_seat_casts`). Its target Z is high, since post-drain line heights are ≥ H+1.
  - a is cast by ts(s)+Δ, so p holds Z by ts(s)+2Δ ≤ ts(C.slot) (NetService).
  - This also excludes a pre-reset withheld finalized fork: FG safety puts it below every high block.
- **High case** (`hj_p > H`): the justification of J_p has an honest row above H. That row is sourced by a lock l ∈ Q with J_p ⪯ l.target (`AttSourcedByLock`), and l is written before p's read, so l.slot ≤ s.
  - l.slot = s: `CountedHonest` gives a horizon-honest slot-s ballot above l.target, emitted before l's write. So F_p ⪯ J_p ⪯ l.target ⪯ Z.
  - l.slot < s: the joint carry (`hlock`'s first clause for C.slot−k ≤ l.slot ≤ C.slot−2; Joint/BallotAboveFrom for older high locks) puts every honest slot-s ballot above l.target.
- **F leading the ballot** (Z ≺ F_p strictly) is impossible: in both cases F_p ⪯ Z. Directly, finalizing a block of slot s needs a descendant of slot ≥ C.slot, which future-slot gating keeps out of p's store.

**The candidates the manager raised:**
- F finalized from an older justification: covered by the low case, or by the high case's carry.
- The target missing from the proposer's store: excluded by relay (cast by ts(s)+Δ).
- F lagging the lock: harmless, since F ⪯ J ⪯ l.target.
- A slot other than C.slot−1: hW only needs ≥ C.slot−1, so take slot s itself.

**Simplification:** Refined's ¾ / quorum-intersection step is unnecessary. `CountedHonest` supplies the slot-s ballot directly.

### §21b: repair after A3's check; FrameWindow; fixture

**A3's (1), the locks: repaired.**
- At `ts k + 2Δ`, `tick` calls `regular (k−1)` (`Spec/AC.lean:304-310`).
- The source locks are therefore slot-(k−1) regular fast locks on ⟨B,PENDING⟩, read from slot-(k−1) early support before `ts(k−1)+2Δ`.
- That early support has 3 honest B votes, 2 faulty B votes, and 4 honest P votes. The third faulty validator f3 sends nothing early.
- So `getConfirmation` gives a strict majority, 5/9, and the half-committee test passes, 10 ≤ 2·5.
- All 7 honest lock, so B is the FG source of every honest node from `ts k + 2Δ`, and the 7 honest rows alone form the quorum.

**Split slot-k walks** (the freeze is `ts(k−1)+3Δ`):
- f3 sends a P vote to everyone in (2Δ, 3Δ).
- f3 sends a B vote only to the 3 crossers in (2Δ, 3Δ). Their relay arrives after the freeze.
- Crossers see f3 equivocate (wildcard credit), so B has 6/10 and they cross.
- Stoppers see B at 5/10, which is not a strict majority, so they stop at P (P is viable).
- The slot-k proposer must be faulty, so that no view merge carries f3's second vote to the stoppers.

**The guard** `¬previousHeightJustified ∨ hF = hj` (`FG/State.lean:198-200`):
- It holds because the rows carry the honest finality pair (h(P), P). This is decided in `B_state`/`W_state`.

**Simplification.** The faulty W is not needed. The honest proposal Q includes every valid pool row naming B (`proposalAttestations`), so Q itself justifies B and has height h(P)+2.
- The proposer read before Q existed: hmax = 3, so P is viable.
- Each caster that receives Q has hmax = 4, so P is not viable.
- Q binds EMPTY, so receiving Q does not trigger an early cast: the walk ends at ⟨B,FULL⟩, whose slot is not the current one.

**A3's (2), the domain: repaired.**
- The envelope and the sample reach the casters in (`ts k + Δ`, `ts k + 3Δ`), after the slot-k votes and before the slot-(k+1) freeze.
- So `targetStamp ⟨B,FULL⟩ < freeze (k+1)`, which meets the cutoff at `AC.lean:209-216`.
- The faulty slot-k FULL votes then have a finite `headStamp` and are counted.
- `freshFullReady` does not apply, because B is older (B.slot + 1 ≠ k+1).

**A3's (3), FrameWindow: agreed.** No common FrameWindow covers the case.
- The case needs hmax_p ≠ hmax_q, or J_p ≠ J_q at the top.
- Inside a FrameWindow, hmax, top and J are fixed across honest calls, so `IsViable` of a fixed block is the same at p and q. Then `parentViable` agrees, `split_replay`'s `hParent` holds, and hReach is not needed.
- So `report_follow` and `proposal_height` are not refuted, and a replay scoped to the window removes the gap.

**But `heal_after_reset` (`DrainedAt → HealedFrom`, Healing.lean) has no FrameWindow, and it fails in this run** (argued).
- Q (slot k+1) and the next honest proposal C at slot k+2 are honest proposals at or after u.
- Every honest slot-(k+1) caster except p votes ⟨B,FULL⟩, and the faulty validators can as well.
- C's proposer sees FULL as a majority (f = 9, e = 1 from p's own vote for Q). It is unrestricted and ready, so C binds ⟨B,FULL⟩, and Q ⋠ C.
- I found no frozen Correct row (Statements/Protocol.lean) that fails. G4(b) assumes PromptHeads. The Milestone statement ACHealing.heal_after_reset fails.

**A3's (4).** The waiver on the parent is ruled deliberate. Under that ruling, the consequence is the `heal_after_reset` failure above: an honest proposal is reorged in a drained run. Whether that is acceptable, or whether `HealedFrom` should be weakened, is fradamt's call. It is not a proof-cost question.

**Fixture:** `scratch/adv2/OlderWaiver.lean`. It is checked with `lake lean`.
- The FG states are decided: P at height 2, B at height 3, and the carrier W/Q justifies B and enters height 4. Four honest rows alone are short.
- Viability at each store: P is viable at p and not at q; B is viable at both.
- `older_split` gives FULL at q and EMPTY at p, on explicit frames with the same declaration (f = e = 3, 10 participants).
- The scores are hypotheses.

### §23: C-rows' Sleepy next-slot frame premise

**Stock comparison.** Stock's Sleepy line viability is `ProtocolBlocks.mem_viableTree_of_line` (`ProtocolBlocks/Lemmas/Healing/FG/LineViable.lean:166`), applied to an honestly targeted line. ePBS uses the same FG store, so nothing ePBS-specific enters.

**Verdict: HOLDS-WITH-PREMISE** (argued). The premise is that every honest confirmation made before the cast is compatible with ⟨B,PENDING⟩. That is stock's Sleepy vote carry, "honest ballots after an honest confirmation extend it", combined with the row's own premise that all honest slot-s ballots extend B.

**Argument.**
- **B is in the frame.** q is joined, so it is awake from `ts s` on. Under PSync 0, B arrives by `ts s + Δ`.
- **F_q ⪯ B.** F_q is Anchored (AnchoredFrames clause 1), so it is genesis or below a confirmed event x, and x is compatible with B by the premise. F_q ≻ B is impossible: a finalized block of slot ≥ s+1 needs descendants of slot ≥ s+2, which future-slot gating keeps out.
- **A viable head descends from B.** Apply `mem_viableTree_of_line` with W = Pb = B and H = 0 (h(B) ≥ 1).
  - `hq`: Sleepy with θ = ½ at the horizon gives faulty < n/2 < q.
  - `hT`: every horizon-honest row names an entry ⪯ its source. Each source is ⪯ some honest confirmed event, or ⪯ F, or genesis (`SourceProvenance`, plus Anchored F). So every entry is compatible with B: an ancestor of something compatible with B is either below B or comparable with it.
  - This excludes the danger case: an off-line quorum needs ≥ q − f > n/6 honest rows naming an off-line entry.
- **Why the premise is needed.** `EventSafety` gives compatibility among confirmations only, not with B.
  - Honest confirmations from slot s on are compatible with B, because their majorities contain honest slot-s ballots ⪰ B, or slot-(s+1) early casts on slot-(s+1) blocks ⪰ B.
  - Earlier confirmations need the vote carry: slot-s ballots ⪰ x and ⪰ B makes x comparable with B.
- **Without the premise:** an honest node that confirmed a block x off B's line before slot s, with an honest slot-s majority not extending x, would break `hT`. That contradicts Sleepy AC safety, so the premise is the Sleepy safety core, not a new assumption.

### §21c: §21b repaired within faulty < n/3 (adv3)

**A3's objection to §21b stands.** At `ts k + 2Δ`, `regular (k−1)` reads every held slot-(k−1)
ballot as a participant (`Spec/AC.lean:247-249`); only support is cut at `ts(k−1)+2Δ`. f3's two
ballots are both held by then (relayed), so participants = 10, f3 drops out of the
non-wildcard score (`Ballots.lean:120-125`), and B has 5: `10 < 2·5` fails. `getConfirmation`
then returns P's line, and the lock test at `AC.lean:259` ranges over ancestors of that
confirmation, so B is not locked. The f3 equivocation cannot be kept: any slot-(k−1) ballot a
stopper holds before `freeze k = ts(k−1)+3Δ` reaches every locker by `ts k < ts k + 2Δ`.

**Why the crossers/stoppers split cannot be repaired.** A node that locks B at `regular (k−1)`
also crosses to B at its slot-k walk (its walk view holds a superset of the early support, gives
wildcard credit, and has no more participants). So lockers ⊆ crossers. The FG quorum needs
≥ q − F = 7 − 3 = 4 honest lockers, so ≥ 4 honest crossers voting ⟨B,EMPTY⟩, while `e ≤ f`
at the caster needs e ≤ 3 faulty FULL votes. In general it needs q ≤ 2F < 2n/3, which is false.

**Repair: split the slot-k crossers by status, not by beacon.** n = 10, faulty f1–f3, honest
h1–h7, head committee = all 10, FG q = 7 (`FG/State.lean:42`). X = {h1,h2}, Y = {h3..h7}.
- **Slot k−1 (faulty proposer, faulty builder).** B = child of P, height h(P)+1, h(P) ≥ H+2.
  B reaches all honest before `ts(k−1)+Δ`; all 10 vote ⟨B,PENDING⟩ (the faulty ones once,
  before `ts(k−1)+2Δ`). **PTC timing (A3's correction):** an honest PTC YES at `+2Δ` needs a sample
  by `+2Δ`; SampleSound then makes the payload available by `+2Δ`, and ServiceR forces Y's sample
  before `+3Δ = freeze k`. So no honest YES: the PTC has a faulty majority among its
  participants (admissible: `Statements/Protocol.lean:294`; Healthy's committee bound covers only
  the head committee, `participationRole` at `Family.lean:367`). With Δ = 10 and `ts(k−1) = 0`:
  X envelope 19, faulty YES at 20 (honest PTC members vote NO at 20), first availability 22,
  X samples 22, Y envelope 27 (relayed from X, within Δ), Y samples 31. ServiceR for Y:
  a = 22, e₀ = 27 < a+Δ, so d = 32 and 31 < d is allowed; freeze k = 30. PTC seats e.g.
  {f1, f2, h3}: 2 YES of 3 participants is a direct majority.
- **Locks.** `regular (k−1)` at `ts k + 2Δ`: 10 single held ballots, 10 early ballots on B:
  `getConfirmation = ⟨B,PENDING⟩`, `10 ≤ 2·10`, fast lock on ⟨B,PENDING⟩ at all 7 honest
  (6 early B ballots would already do: `10 < 12`). FG updates run at every public time
  (`Family.lean:323-326`), after `acTick` in the same tick, so from `ts k + 2Δ` every honest
  FG source is B (`AC.lean:401-407`) and the 7 honest rows justify B's entry.
- **Slot k (faulty proposer, no block).** Fresh split at B (`ForkChoice.lean:72-79`): slot-(k−1)
  ballots are PENDING origin votes, so e = f = 0 and the PTC decides.
  - X: block, envelope and sample before `freeze k` → `freshFullReady`, FULL in the domain,
    `directMajority` → ⟨B,FULL⟩.
  - Y: sample at 31 > freeze k = 30 (timing above). Observations are local duties, never
    relayed (`Family.lean:82`). `freshFullReady` fails, FULL is not in the domain → ⟨B,EMPTY⟩.
  - f1–f3 vote ⟨B,FULL⟩, delivered before `freeze(k+1)` to everyone.
  - Slot-k votes: f = 5 (2 honest + 3 faulty), e = 5, 10 participants.
- **Slot k+1, honest proposer p.** p's read has no Q: hmax = h(P)+1, P viable, `parentViable B`.
  Older split at B (`ForkChoice.lean:53-61`): FULL needs `10 < 2·5`, false → EMPTY. Q binds
  ⟨B,EMPTY⟩ and carries the 7 rows (`proposalAttestations`), so Q justifies B and has height
  h(P)+2 (decided in `scratch/adv2/OlderWaiver.lean`).
- **Every honest slot-(k+1) caster, p included,** holds Q: hmax = h(P)+2, P not viable, B viable
  with J = B. The anchor is ⟨B,PENDING⟩ (the slot-(k−1) lock; nothing conflicts with it). Older
  split at B: waiver applies, Y's samples are in by `ts k`, `targetStamp ⟨B,FULL⟩ < freeze(k+1)`
  (`AC.lean:215-216`), e ≤ f → FULL. No child binds FULL, so the HEAD is ⟨B,FULL⟩.
- **Delays.** Every honest send and relay is delivered within Δ, so GST can be ≤ ts(k−1)−Δ.
  Heights after the reset climb normally; h(P) ≥ H+2 keeps every honest row above F1's signature.

**Fixture:** `scratch/adv3/Repair21b.lean` (`older_split_55`, `fresh_split_X`, `fresh_split_Y`,
`regular_counts`, plus the decided FG states of `OlderWaiver`).

**Generic shape.** Nothing here is exotic: in a healthy slot the honest proposal Q normally
justifies its parent's entry and raises hmax by one, so Q's grandparent is viable at Q's
proposer and not at Q's casters. Any older split at Q's parent with e ≤ f ≤ participants/2 then
splits them. The faulty builder's sample timing is what produces e ≤ f ≤ c/2 without a beacon split.

### §24: ACHealing.heal_after_reset — FAILS (§21c run)

The guards: `DrainedAt ep r g a u z → HealedFrom r u z` (`Milestones/Statements/Healing.lean:97-98`;
`HealedFrom` at 28-30), no FrameWindow, no HealthyBatch. Take u = drainTime ≤ k−1, Q (slot k+1),
and C = the honest slot-(k+2) proposal, z ≥ slotStart(k+2)+6Δ.
- All 7 honest slot-(k+1) ballots and the 3 faulty ones are ⟨B,FULL⟩. C's proposer (unrestricted)
  sees FULL with a strict majority (`10 < 2·10`), so FULL is eligible whatever `parentViable`
  says, and e = 0 ≤ f. C binds ⟨B,FULL⟩ under B. Also every honest node optimistically locks
  ⟨B,FULL⟩ in slot k+1 (actual 10 ≥ ¾·10), so later anchors sit on ⟨B,FULL⟩ and Q stays orphaned.
- Q ⋠ C with u ≤ Q.slot < C.slot. **`heal_after_reset` is false as stated.**

### §25: dropped

Refined closed NextSlotFastCarry without needing every next-slot target to be high.

### §27: FinalOpeningHeads — FAILS (§21c run)

`FinalOpeningHeads` (`Lemmas/Reductions/FinalHeight.lean:281`): under HealthyRun and
`DrainedAt … Q.slot z`, every honest slot-Q.slot HEAD targets ⟨Q,PENDING⟩.
- In §21c every honest slot-(k+1) HEAD, Q's proposer's own included, is ⟨B,FULL⟩.
- Premises: HealthyRun (GST ≤ ts(k−1)−Δ, 3 < 10/3), DrainedAt at Q.slot = k+1 (drainTime ≤ k+1),
  `max g 0 + 4Δ ≤ slotStart(k+1) ≤ z`. All met.
- **The opening case does not help.** Make Q the first honest proposal at or after drainTime
  (drainTime = k−1, slots k−1 and k faulty). Only h(P) ≥ H+2 is used, which the 2k+5 post-reset
  slots provide. Requiring Q to be the opening does not exclude the run.
- What would exclude it: a premise that pins hmax across Q's arrival (FrameWindow, which fails
  here by construction), PromptHeads at Q's slot (G4(b)'s route), or a Spec change keying the
  older FULL waiver on B's own head viability (§21 option (v)), under which p and q agree
  (B is a viable head at both).

### §26: Sleepy slot-(s+1) restricted walk set keeps the honest slot-s line

**Question.** At an honest slot-(s+1) cast, S = blocks stamped before `freeze(s+1) = ts s + 3Δ`
or below a slot-(s+1) block (`AC.lean:211-214`). x = ⟨X,st⟩ or X, a line every honest slot-s
ballot extends, with no slot-s block on it. Can `viableTree S ≠ ∅` exclude x's line because the
only viable head above it is a late old-slot block?

**Verdict: HOLDS-WITH-PREMISE** (argued). The premise is §23's hT at status level: every honest
FG row signed before the cast names an entry compatible with x as a node. This is the Sleepy
vote carry: an honest fast lock target lies below an honest confirmation, and honest slot-s
ballots extend it.

**Argument.**
- **X ∈ S.** Honest slot-s voters held X by `ts s + Δ`; relay gives it to the caster by
  `ts s + 2Δ < freeze(s+1)`.
- **What makes a block viable is honest-named.** `IsViable` (`FG/Store/View.lean:19-21`) depends on
  hmax, hj and J. With quorum q > faulty, the top entry E at height hmax−1 (if `hj+1 < hmax`) or
  J (if `hj+1 = hmax`) is named by an honest row (target or timeout, §19), and E is viable.
- **E ∈ S.** The signer held E. If it signed before `ts s + 2Δ`, relay puts E in S. If it signed
  later, its source lies below a live fast lock with `l.slot+2 ≥` the current slot. That lock is
  optimistic for slot ≤ s or `regular (s−1)` (`regular s` runs after the cast). Either way it is
  extended by an honest slot-j ballot with j ≤ s (faulty < ½ of participants), whose voter held
  E by `ts s + Δ`. Blocks are accepted after their parents, so ancestors of E are stamped no later.
- **Case split on hT.**
  - E ⪰ x: E ∈ S is viable, and the child of X on E's line is in S, so x is in the domain
    (`AC.lean:128-131`).
  - E ⪯ X: then h(X) ≥ hmax−1 and J ⪯ X or `hj+1 < hmax`, so X is itself a viable head in S.
  - The status-level premise excludes E on the sibling status ⟨X,st'⟩.
- **A late old-slot block D** can raise hmax only through a justified entry E named by honest
  rows, which is in S by the above. D itself need not be in S.

**Residual (same-instant boundary): closed.** The worry was a row signed at exactly
`ts(s+1)+Δ` from an optimistic slot-(s+1) lock, carried in a faulty block delivered at that
instant before the caster's tick. The run model rules out every step of it.
- **Event order.** At equal times, restarts come first, then ticks, then deliveries
  (`Spec/Model/Run.lean:77-83`, `ExecutionValid.sorted`). So every object delivered at time t is
  processed after every node's tick at t.
- **Rows are signed only inside ticks, at public times.** `.attest` is in the tick's duty list
  after `.tick`/`.receive` (`Family.lean:368-371`), not in `deliverDuties`, and acts only when
  `Δ ∣ t` (`Family.lean:323-326`).
- **No optimistic slot-(s+1) lock exists at y's attest at `ts(s+1)`.** y's tick at `ts(s+1)` sees only
  deliveries before `ts(s+1)`. Slot-(s+1) ballots cannot arrive earlier: `Pool.receive` needs
  `v.slot ≤ slot t` (`Ballots.lean:49`).
- So a row sourced from such a lock is signed at the earliest at `ts(s+1)+Δ`, in y's tick. Any
  block carrying it reaches the caster in a delivery event at time ≥ `ts(s+1)+Δ`, phase 2. That
  is after the caster's deadline cast in its own tick at `ts(s+1)+Δ`, and after any earlier
  early cast.
- **Every row in the cast frame is therefore covered by the main argument.** Its source lock is
  `regular (s−1)` or older, or optimistic for slot ≤ s. That lock is backed by an honest ballot
  of slot ≤ s, so the named entry is in S. §26 holds with the status-level premise alone.

**Without the status-level premise** an honest slot-(s−1) lock on ⟨X,st'⟩ would make E sit on
the sibling status: S keeps E and drops ⟨X,st⟩. That is a carry failure, not a late-block issue.

### §28: report_follow's induction (OH) under FrameWindow with a faulty slot-(k−1) proposer

**Question.** Is every horizon-honest slot-k seat ballot above L (target RunExtends
⟨L.root,.pending⟩), where L is the last warm honest proposal, given that the slot-(k−1) ballots are?

**Verdict: HOLDS-WITH-PREMISE** (argued). The premise is (ii)'s threshold: honest seats whose
slot-(k−1) ballot is held *and resolved* at the caster before `freeze k` number more than
committeeSize/2, not just more than the other participants.

**(i) Cover.** Honest slot-(k−1) ballots are cast by `ts(k−1)+Δ` with their target held, so
ballot and target reach the caster before `freeze k`. A FULL target also needs the envelope
stamp (`targetStamp`, `AC.lean:95-98`). That needs envelope relay, or the ServiceR bound with the
voter's own receipt.

**(ii) Unlock (`AC.lean:144-152`).** Only locks with `l.slot < k−1` are trimmed. dest is the
deepest x ⪯ l.target with `2·|conflict(x)| < committeeSize`. Honest ballots above L conflict with
every x incomparable with L. So an incompatible lock is trimmed to the meet iff
2·(honest resolved seats) ≥ committeeSize: **the denominator is committeeSize, not participants.**
CommitteeHonestHalf in the "outnumber the other participants" form is not enough. Example:
c = 10, 4 honest and 3 others present: an incompatible lock survives, the anchor can be off L's
line, and the walk starts there. HeadFaultBound (3F < c) with every honest seat horizon-honest
gives it. Points ⪯ meet survive because faulty conflicts < c/2.
- **Untrimmed slot-(k−1) locks** are optimistic (`regular (k−1)` runs after the cast). They need
  ¾·c actual extenders, so at least one honest ballot above L extends the target, and the target
  is comparable with L.
- **So the anchor is comparable with L.** If the anchor is above L, done.

**(iii) Cast-through (`ForkChoice.lean:86-105`)** from anchor ⪯ L.
- **Beacon edges.** The L-line child has > participants/2 (wildcards add equivocators to every
  child equally), so it passes the gate and strictly beats every sibling. That includes a faulty
  slot-k block, which bypasses the gate via `C.slot = slot` but scores only equivocators.
- **Older splits on L's line.**
  - If L's line takes FULL: f > part/2 makes FULL eligible whatever `parentViable` says, and
    e < f.
  - If EMPTY: e > f, so FULL wins only if ⟨A,EMPTY⟩ is not in the domain.
  - **The parent-viability waiver never decides against an honest majority.** It only matters
    when f ≤ part/2. F7/§21 needs the honest votes split across statuses, which the IH excludes.
  - FrameWindow is used only for the domain (L's line in `viableTree S`, with hmax and J pinned),
    not for the waiver.
- **The domain needs L's FULL ancestors' payloads at the caster:** ReadyPayload, and for the
  restricted walk `targetStamp ⟨A,FULL⟩ < freeze k`. Without them FULL drops out of the domain
  and EMPTY wins against the honest majority. L's proposer held them (SampleSound gives avail by
  ts(L.slot)), and ServiceR delivers the sample within Δ of envelope receipt. The envelope stamp
  before `freeze k` needs envelope relay, as in (i).
- **The fresh split** is at the slot-(k−1) block only. If that block is above L, every status is
  above L. Otherwise the walk never reaches it.
- **tryHead's `ready` retreat** (`AC.lean:291-297`) stays above L for the same payload reason
  (samples before `ts k + Δ`).

**Same-slot earlier casts.** An early slot-k cast happens only when the walk ends at a slot-k
block. The walk passes L's line first, so the cast is above L. Earlier same-slot casts do not
change the slot-(k−1) view, which is frozen at `freeze k`. Only the merged declarations of a
unique slot-k proposal can add slot-(k−1) names, and those add only faulty participants, which
the c/2 margin covers. Per-event induction is needed only to carry the IH's cover; the walk
itself reads no slot-k ballot.

**Supply list:** honest resolved seats > c/2 (HeadFaultBound plus horizon honesty), envelope
relay or ServiceR before `freeze k` for FULL targets and L's FULL ancestors, FrameWindow for
L-line viability, and the IH at slot k−1.

### §24a: §21c / §24 / §27 at run level (for A3)

This answers A3's list for §21c. Times are relative, with Δ = ΔAC = ΔFG = 10 (allowed:
`ΔFG ≤ (4·fgSlots−6)·ΔAC`, Regimes.lean:279) and ts(k−1) = 0. So ts(k) = 40,
freeze k = 30, ts(k+1) = 80, freeze(k+1) = 70, and ts(k+2) = 120.

**(1) The prefix and DrainedAt.**
- **Baseline: synchronous and honest-behaving from time 0.** g = 0, the three faulty validators
  follow the protocol until slot k−2, every proposer up to k−2 behaves honestly, all nodes are
  awake, and nobody restarts. Every message is delivered within Δ.
- **Heights rise one per slot.** In each slot every honest validator votes the proposal, which
  gives an optimistic ¾ lock in its own slot (`AC.lean:236-243`). So the FG source of every
  honest validator is that block from the next public time on (`AC.lean:401-407`,
  `Family.lean:323-333`). Each validator signs one target row for the block's entry
  (`heightPair`, `FG/Client.lean:63-67`). The next proposal includes those rows
  (`proposalAttestations`, `Family.lean:312`), justifies its parent's entry, and enters the next
  height (`heightEvents`, `FG/State.lean:226-235`). The finality pair is the parent's (hj, J)
  (`finalityPair`, `FG/Client.lean:49-53`), so `justifies`'s `hF = hj` guard
  (`FG/State.lean:198-200`) holds after `finalizePrune`.
- **The reset exists.** H = resetHeight (the maximum honest hmax at resetCut = ts(3)). Heights
  keep rising, so some honest validator signs at H+1 at a finite time. a = the earliest such
  signature (`IsReset`, `NetService.lean:99-104`).
- **Choose k with k−1 ≥ drainTime a = slot(a)+2k+5** (`Protocol.lean:196-197`). Take u = drainTime
  and z = horizon ≥ ts(k+2)+6Δ. Then:
  - `fgSlots ≤ timeout` is a parameter choice;
  - `g ≤ ts u − Δ` holds;
  - Healthy holds: 3 < 10/3, and the head committee has 3/10 < ½ faulty (`βK` covers only `c1`,
    `participationRole`, `Family.lean:367`);
  - NetService holds because every honest-admitted object is delivered to every honest node
    within Δ (checked below);
  - CatchRun is vacuous, since nothing is accepted before g = 0;
  - there are no restarts, `a ≤ z`, and some event lies in (resetCut, z].

  So `DrainedAt ep r 0 a u z` holds (`Protocol.lean:208-211`). With slot k−1 ≥ slot(a)+2k+4,
  h(P) ≥ H+2.
- **P** is the honest slot-(k−2) proposal. Its honest builder released promptly, and the honest
  PTC voted YES, so all honest take ⟨P,FULL⟩ at slot k−1.

**(2) Locks are compatible; no veto.**
- **Slot k−1.** The faulty proposer releases B = child of P binding ⟨P,FULL⟩, carrying the honest
  rows naming P's entry, so h(B) = h(P)+1. All 10 vote ⟨B,PENDING⟩ by 10. The optimistic slot-(k−1)
  lock is on ⟨B,PENDING⟩ (actual 10 ≥ 7.5). Every live lock target is ⪯ ⟨B,PENDING⟩.
- **`regular (k−1)` at 60** (`AC.lean:245-264`).
  - V.held has 10 single ballots; the early support (stamp < 20) is all 10 on ⟨B,PENDING⟩.
  - `getConfirmation = ⟨B,PENDING⟩`.
  - The anchor is ⪯ ⟨B,PENDING⟩, so ⟨B,PENDING⟩ is not vetoed (`veto`, `AC.lean:142`).
  - The fast lock is ⟨⟨B,PENDING⟩, k−1, true, e⟩ with e ≥ k+1. Its first term is (k−1)+k ≥ k+1.
    Older live fast locks have expiry ≥ k, so their term is ≥ k+2.
- **Slot k.** The optimistic lock is ⟨B,PENDING⟩ (actual 10; ⟨B,FULL⟩ and ⟨B,EMPTY⟩ have 5 each).
- **Slot k+1, before the cast.** Unlock with batch k trims only locks of slot < k. No slot-k ballot
  conflicts with ⟨B,PENDING⟩, so dest = ⟨B,PENDING⟩ (`AC.lean:144-152`). Anchor = ⟨B,PENDING⟩ at
  p and at every caster.

**(3) The honest rows are signed and carried by Q.**
- From about 20 (the optimistic slot-(k−1) lock), or at the latest 60 (`regular (k−1)`; `acTick`
  precedes `.attest` in the same tick, `Family.lean:368-371`), every honest FG source is B.
- `createAtt` with σe = σ[B]: `heightPair (h(B), B)` signs a fresh target. There is no record at
  h(B), and the lock at h(B) is none. The finality pair is (h(P), P). Each honest validator signs
  exactly one such row (these are `a3` of `OlderWaiver.lean`).
- Rows reach p within ΔFG = 10 (`NetService.signedRow`).
- At 80 p's `.propose` runs `AC.proposal` (`AC.lean:331-341`) with head ⟨B,EMPTY⟩, then builds
  the item with `parentPayload = none` and `proposalAttestations d.head`. All 7 rows are valid
  against σ[B] (`validAtt`: a.h = h(B), a.T = Th = B) and are not on B's chain.
- Q's transition (`FG/State.lean:242-248`):
  - the finality bits for (h(P), P) reach 7 ≥ q, so F := P and hF = h(P) = hj;
  - the target quorum then justifies B;
  - Q enters h(B)+1.

  This is decided in `W_state` on the 3-block chain, and the same counts apply at the run's
  heights.
- **Admissibility.** avail(B's payload) from 22, everything else at release.
  - PtcOracle: the only honest tally with a PTC majority on B is X's voter tally at 50 ≥ 22.
    PTC walk tallies at 20 do not cross B, and Y's `recordedPtc` is none because
    `freshFullReady` fails.
  - HeadOracle: before 22 no honest tally has a FULL actual majority on B (5/10 at slot k+1
    casters; 10/10 only at C's proposer at 120).
  - SampleSound: samples at 22 and 31, both ≥ 22.
  - ServiceR: X d = 32 > 22, Y d = 32 > 31.
  - NetService for non-honest objects:
    - B: accepted by ~5, everywhere by < 15;
    - envelope: X admits at 19, Y holds it at 27 < 29;
    - faulty votes: delivered to all at once;
    - an observation, if it counts as a message: X at 22, Y holds one at 31 < 32.

**(4) The Q and C events.**
- **Q.** Its proposer is honest at 80 and 90 (`HonestProposal`, Healing.lean:14-15), and the
  release has its dependencies held.
- **Slot-(k+1) casters at 90.** Their restricted S contains B. The HEAD is ⟨B,FULL⟩ (§21c). No
  early vote happens, because the walk's beacon is B, of slot k−1 (`AC.lean:292`).
  Ballots arrive at every honest node before 100.
- **Optimistic slot-(k+1) lock** at receipt time < 100 (`AC.lean:238`).
  - ⟨B,FULL⟩ is a Candidate (B.slot = k−1 < k+1).
  - It is not vetoed: the anchor is ⟨B,PENDING⟩ ⪯ ⟨B,FULL⟩.
  - Actual = 10: all held, B ∈ tree, ⟨B,FULL⟩ ⪯ target.
  - So the lock ⟨⟨B,FULL⟩, k+1, true, ·⟩ holds at all honest. The deeper candidates
    (Q-line, slot k+1) have actual 0.
- **C at 120.** The anchor is ⟨B,FULL⟩.
  - It is live: domain ⟨B,FULL⟩ holds because ReadyPayload holds, and B is a viable head with
    hmax = h(B)+1, J = B.
  - It is not trimmed: its slot k+1 is not < batch k+1.
  - `headWalk` starts with initial status FULL (`ForkChoice.lean:91-93`). No child binds FULL, so
    the head is ⟨B,FULL⟩, and C's item has parent B and parentPayload = digest(B).
- C is honest at 130, and slotStart(k+2)+6Δ = 180 ≤ z.
- C's ancestors are B, P, … and do not include Q, so `Anc (HonestBlocks r) Q C` fails.
  **`HealedFrom r u z` fails.**
- For **§27**: the honest HEAD events at 90 are ⟨B,FULL⟩ ≠ ⟨Q,PENDING⟩, at times ≤ z.

**What is still by hand:** the baseline's per-slot height growth, at the level above. The FG
transition at the run's actual heights is argued from `W_state`'s counts, not decided.

### §29: first warm proposal without a seed (report_follow's heads supplier) — FAILS

**Question.** Under report_follow's premises (FrameWindow pins hmax, top and J), for the first
warm honest proposal B, can a caster take FULL at an older viable head X on B's line while B's
proposer, lacking X's sample, binds EMPTY? Equivalently: is HeadsTargetProposal r B true with
no seed?

**Two facts that shape the run.**
- **Viability is upward-closed along a chain** (`IsViable`, `FG/Store/View.lean:19-21`: heights
  are monotone and J ⪯ B ⪯ C). So ¬parentViable X makes every ancestor of X non-viable, and X is
  the lowest viable block on its line. Every beacon gate below X is open
  (`ForkChoice.lean:100`).
- **A non-origin stopped tip is presented as EMPTY** (`AC.lean:123-124, 298`). So any honest
  ballot that reaches X's beacon counts in e or f. e = f = 0 is impossible with honest ballots
  on X's line: an honest ballot that stops below X would have to be at a node in its domain, and
  that forces a viable eligible child in S, which it would have entered.

**Constraint from sampling.** If any honest slot-(b−1) ballot extends ⟨X,FULL⟩, its voter
observed X's sample before `ts(b−1)+Δ`. SampleSound then gives availability, and relay gives
the envelope to B's proposer by `ts(b−1)+2Δ`. ServiceR then gives the proposer's sample by
`ts(b−1)+3Δ < ts b`, and both sides take the same status: parentViable agrees, and the views
agree after merge. **So the failing run has every honest crosser at ⟨X,EMPTY⟩, with e ≤ faulty f.**

**Run.** Committee 10, 3 faulty, Δ = 10, ts(b) = 100, so freeze(b−1) = 50 and freeze b = 90.
- **Branches.**
  - X is an old-slot block, a viable head at height M−1 with top false, under a non-viable
    parent Y0 at height ≤ M−2. X entered M−1 by including old honest rows for Y0's entry
    (§19: they stay valid). Its arrival changes neither hmax nor anything pinned.
  - K is another viable branch, forking below Y0. Every fork below Y0 has an open gate.
- **X is withheld until 49.** It reaches the crossers h1–h3 at 49, before freeze(b−1), and the other
  four honest by relay at 51, after it. Their restricted S at slot b−1 then lacks X
  (`AC.lean:211-214`), and the X line has no other viable block in S, so they walk K.
- **Crossers.** S contains X. With slot-(b−2) scores tied or favouring the X line, they reach X
  through the open gates. FULL is not in their domain (no envelope yet), so they vote ⟨X,EMPTY⟩.
- **Faulty validators** vote ⟨X,FULL⟩ for slot b−1.
- **Envelope and samples.**
  - Casters get the envelope at 85, before freeze b, and avail starts at 85.
  - Caster samples arrive at 92: ServiceR d = 95, and 92 > freeze b, which the voter's
    `ReadyPayload` does not need.
  - B's proposer gets the envelope by relay at 94; its d is 104.
  - If observations are relayed, NetService requires the proposer to hold one by 102. Its sample
    arrives at 101.
- **Slot b** reads the slot-(b−1) ballots: the X line scores 6 (3 EMPTY + 3 FULL) against K's 4.
  The gates are open, so every walk reaches X. At X (older split), e = 3 and f = 3, and
  ¬parentViable holds at both.
  - **Casters:** FULL is in the domain (ReadyPayload; `targetStamp ⟨X,FULL⟩ = 85 < 90`), and
    e ≤ f, so FULL. They vote ⟨X,FULL⟩.
  - **Proposer at 100:** no sample, so ⟨X,FULL⟩ is not in its domain, so EMPTY. B binds
    ⟨X,EMPTY⟩.
- No honest slot-b HEAD targets ⟨B,PENDING⟩. **HeadsTargetProposal r B fails for a first warm B
  without a seed.**
- **Timing checks (A3's points).**
  - The older split does not read the PTC.
  - ServiceR and SampleSound are checked for both sides above.
  - The proposer's late envelope (94 > ts b − Δ) is forced by relay from the casters' 85.
  - All honest relays are within Δ, so this is post-GST.

**With a seed it holds.** If every honest slot-(b−1) ballot lies above an earlier warm honest L
with X ⪯ L, all honest ballots extend ⟨X, st_L⟩.
- If st_L = FULL: honest FULL voters exist, so by the constraint above the proposer has the
  sample, and both sides take FULL.
- If st_L = EMPTY: e ≥ honest > f, so both sides take EMPTY.

So report_follow's base case needs the seed (§28's induction starting from an earlier warm
proposal), not HeadsTargetProposal of the first warm proposal alone.

### §30: RegularConfirmationCarried (Refined, Compat/HealedSources)

**Claim.** An honest `regular m` call at `ts(m+1)+2Δ`, after d, returns x = `getConfirmation`:
x has a strict majority of all held participants on the early support (`AC.lean:247-250`,
`Confirmation.lean:135-136`), and that may be fewer than c participants. Then every honest HEAD
of every slot > m (cast by z) RunExtends x. The slot-(m+1) ballots are cast before the call
records x; the claim is still a claim about them.

**Verdict.**
- **Core m+1: HOLDS-WITH-PREMISE.** Premises: (P1) anchor compatibility, needed only for slow (z)
  locks; and (P2) x's line FG-viable in each voter's restricted set.
- **All later slots: HOLDS** given the core and P2 at each slot. No lock on x is needed.

**What transfers from the reader to every slot-(m+1) voter** (Healthy: full participation, honest
seats > c/2 by βK = ½):
- **Supporters.** An early supporter of x is a ballot the reader held before `ts m + 2Δ`.
  NetService delivers it to every honest node before `ts m + 3Δ = freeze(m+1)` (strict
  deadline). It is single at the reader at `ts(m+1)+2Δ`, so every voter's view holds no second
  ballot from that signer either.
- **Participants.** Voter participants (frozen view plus merged declarations) ⊆ reader
  participants, because anything a voter holds before freeze reaches the reader by
  `ts(m+1) < ts(m+1)+2Δ`.
- **So x-line scores win.** Each x-line node's wildcard score at a voter is ≥ the reader's score of
  x, which is > reader participants/2 ≥ voter participants/2. Every beacon edge on x's line has
  a strict majority (eligible and best), and every older status split on x's line has its x side
  > participants/2.
  - FULL side: eligible whatever `parentViable` says.
  - EMPTY side: e > f.
  - No §21c tie.
- **No fresh split on x's line.** `Candidate` (`Confirmation.lean:120-121`) excludes status
  children of slot-m blocks, so x is at most ⟨B_m,PENDING⟩.
- **FULL readiness.** honest > participants/2, so x has an honest early supporter. Its `ready`
  check (`AC.lean:291`) means it observed every FULL sample on x's line before `ts m + Δ`.
  SampleSound plus NetService (the envelope) plus ServiceR then give every voter the sample by
  `ts m + 3Δ`, and the envelope stamp is before `freeze(m+1)`. So FULL on x's line is in every
  voter's domain, including the restricted cut, and tryHead's `ready` retreat does not drop
  below x.
- **Same-slot early casts** on a slot-(m+1) block C off x's line: C enters through the
  `C.slot = slot` gate but scores 0 against the x-line child's majority, so the walk never
  takes it.

**(P1) The anchor.** Unlock at slot m+1 trims locks with slot < m, and keeps x' only if
2·|conflict(x')| < **committeeSize** (`AC.lean:148-150`). x's supporters conflict with every
x' incompatible with x. But x needs only > participants/2 supporters. With 3 faulty seats
silent (participants 7, 4 supporters), 2·4 = 8 < 10, and an incompatible x' survives when the
other three slot-m ballots are compatible with it.
- **Local failure shape.** An honest v holds a live x' ⋈ x; the three non-x honest ballots of
  slot m sit above x'. Then v's anchor is x' and its slot-(m+1) ballot does not extend x.
- **Which locks can be x'?**
  - **Fast regular locks cannot.** They need c ≤ 2·score (`AC.lean:259`), which is exactly the
    trim threshold. Their supporters trim every incompatible lock at the next slot, every
    next-slot honest ballot then extends them, and unanimity carries them forever. An honest
    supporter of x then makes x comparable with them.
  - **Optimistic locks cannot.** Their ¾·c actual signers share a single-ballot signer with x's
    supporters.
  - **Slow z locks can be weak.** They are built from the node's saved confirmations
    (`AC.lean:260-261`), each only a participant majority. A z ⪯ x_s (s ≤ m−1) is comparable
    with x if x_s carries to slot m, which is this claim at an earlier slot. So P1 is an
    induction on slots.
- **The base.**
  - Pre-GST locks expire by slot(g)+k (expiry ≤ creation + k), and drainTime ≥ slot(g)+2k+8
    (a ≥ resetCut(g) ≈ g + 3 slots).
  - In the window right after GST, z locks built from confirmations made while pre-GST locks
    were live are not covered. I could not close that window. I found no run either: an
    alternating weak-confirmation pattern gives z below the meet, and the weak confirmations
    create no fast locks.
  - So state P1 as a premise, or prove the induction with a base after slot(g)+2k.
- **The manager's question.** Slot-(m+2) ballots with slot m+1 locking nothing on x: they cannot
  leave x's line, given the core at m+1. All honest slot-(m+1) ballots extend x, and honest seats
  > c/2, so at slot m+2:
  - conflicts with any lock incompatible with x are ≥ honest > c/2, so every such lock is trimmed;
  - every split below x has the x side as an honest majority;
  - FULL readiness comes by relay as above.

  Fresh splits above x are irrelevant to "extends x". The same induction covers every later
  slot.

**(P2) Viability.** x is a `Candidate` in the reader's frame, not necessarily viable. Each voter
needs x's line in `viableTree S`. In a drained run this is §17(4)/§19's (C): post-reset heights
above H come only from honest rows below honest high fast locks. It is not derived here.

### §29b: the §29 run against the frozen ACHealing.report_follow — FAILS (argued)

**The conclusion that fails** (`Milestones/Statements/Healing.lean:81-95`): for an honest proposal B
with `s₀ + 2k ≤ B.slot`, `B.slot + 1 ≤ N`, and every y honest at `ts(B.slot+1)+2Δ`:
`∃ j p Φ E R, ReportEntry r y j p Φ E ∧ … ∧ Goldilocks.Anc (HonestBlocks r) B R ∧ ∀ w k …,
ℓ.call = .proposal → … → slotStart r (B.slot+3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧ Goldilocks.Anc (HonestBlocks r) R D`.

**Why it fails in §29's run, extended to N = b+3.**
- **Everyone locks ⟨X,FULL⟩ in slot b.** All 7 honest and 3 faulty slot-b ballots are ⟨X,FULL⟩, so
  every honest node takes an optimistic slot-b lock on ⟨X,FULL⟩ (`AC.lean:236-243`: actual 10 ≥
  7.5; X.slot < b, so ⟨X,FULL⟩ is a Candidate; no veto, since the anchor is ⪯ X).
- **Every later honest proposal stays on ⟨X,FULL⟩.** From b+1 on, honest ballots extend ⟨X,FULL⟩.
  Unlock never trims the lock: all honest ballots extend it, so its conflicts are ≤ faulty < c/2.
  So every honest proposal call in [ts(b+3), ts N] walks from anchor ⪰ ⟨X,FULL⟩, and its
  `d.head` is X or a block binding FULL at X.
- **The required R cannot exist.** R ⪰ B, and B binds ⟨X,EMPTY⟩, so `Anc R D` needs D ⪰ B. D is
  X itself (and B ≻ X strictly) or lies on X's FULL side. **The conclusion is false for any
  ReportEntry R.** It does not matter whether a report R ⪰ B exists at y: the ∃ fails either way.
- **Is B eligible?** report_follow quantifies over every HonestProposal B with
  `s₀+2k ≤ B.slot`, not over first warm proposals. Take s₀ = b−2k with
  `max g 0 + 4Δ ≤ ts s₀`, and an honest proposer at N = b+3. The 2k warm-up excludes nothing:
  the run uses only slots b−2..b+3, and earlier slots can be any healthy history consistent with
  the FG stall below.

**FrameWindow over [ts s₀, ts N + 2Δ].** It needs constant hmax = M, top false, and hj ≤ M−2
throughout. FG stalls as follows:
- **No target quorum on X's line.** Honest validators spent their height-(M−1) targets on another
  entry T''. M itself was reached by a timeout at M−1, not a justification, so top is false. Later
  honest rows naming X's entry at M−1 can only be timeouts (`heightPair`, `FG/Client.lean:63-67`).
- **No timeout fires in the window.** `timesOut` needs `ThSlot + δt ≤ s` with δt = ep.timeout
  (`Family.lean:36`, `FG/State.lean:205-206`). Choose ep.timeout > N+1 − X.slot (report_follow
  places no bound on timeout).
- **X's arrival changes nothing pinned.** It enters M−1 via old honest rows for Y0's entry at M−2.
  That can raise hj to M−2, which leaves top false, and J is pinned only when top holds.
- **K and the slot-b view split** are as in §29: all honest relays are within Δ, so HealthyRun,
  NetService and CatchRun hold.

**Status: argued, not mechanised.** The FG-stall history before s₀ is described, not constructed
event by event. **This is a frozen-row failure:** report_follow is false unless FrameWindow
plus the warm-up somehow excluded an older viable head with ¬parentViable, and they do not.

### §30b: ConfirmationCarried (regular and optimistic)

**Clause 1** (every honest ballot of a later slot cast by z extends the confirmation output x).
- **Regular x:** as §30. The core holds with P2 (viability) and P1 (anchor compatibility for
  **slow z locks only**). Later slots follow from the core.
- **Optimistic x** (`optimisticSelect`, `Confirmation.lean:146-152`: ¾·c actual signers, equivocators
  included; x is not a status child of a slot-m block): **HOLDS-WITH-PREMISE P2. P1 is not needed.**
  - **Relay.** The confirmer held every actual ballot before `ts m + 2Δ`, so it reaches every
    voter before `freeze(m+1)`.
  - **Scores.** Honest actual signers are single. Equivocators are held twice at the voter and
    get wildcard credit on every side (`Ballots.lean:120-125`). So the x-side wildcard score is
    ≥ ¾·c > participants/2 at each beacon edge and each status split below x.
  - **Anchor.** Conflicts with any lock incompatible with x include every actual signer, honest
    (incomparable target) or equivocator (`1 < own.card`). That is ≥ ¾·c ≥ c/2, so unlock trims
    the lock.
  - **Untrimmed slot-m optimistic locks** at a voter share an honest single signer with x
    (¾c + ¾c − c > faulty), so they are comparable.
  - **FULL readiness.** An honest actual signer exists (¾c − faulty > c/4), so samples relay
    as in §30.
- **Refined's re-clipping concern.** Clause 1 never uses the confirmer's lock; `AC.live` can clip
  it below x and nothing changes. The argument uses only the relayed ballots.

**Clause 2** (x comparable with every reset source of slot ≤ m). I read "reset source" as an
honest `toFG` source: the deepest domain ancestor of a live **fast** lock with
`slot t ≤ l.slot + 2` (`AC.lean:401-407`). Slow locks never source. **HOLDS-WITH-PREMISE P2.**
- **Sources are post-GST strong locks.** After the reset, source locks have slot ≥ slot(a)−2 ≥
  slot(g)+1, so they are post-GST strong locks: regular fast (`c ≤ 2·score`) or optimistic (¾·c).
- **Strong carry.** A strong lock y of slot j has ≥ c/2 single supporters or ¾·c actual signers.
  These meet the unlock threshold, so every lock incompatible with y is trimmed at slot j+1.
  Every honest slot-(j+1) ballot extends y (beacon and status majorities, readiness by relay,
  P2), and honest unanimity then carries y forever.
- **Slot j < m.** x has an honest supporter (regular: honest > participants/2) or an honest actual
  signer (optimistic), so x ⪰ y ⪰ source.
- **Slot j = m (same slot): no same_slot_impossible lemma beyond this is needed.** Any two of
  {regular confirmation, regular fast lock, optimistic confirmation or lock} of slot m share a
  signer whose single ballot extends both. Every ballot a confirmer counted is relayed to every
  honest reader before `ts m + 3Δ`. So a signer single at one reader has the same single ballot
  at the other, and the counts overlap: > part/2 + > part/2, or ≥ c/2 + ¾c, or ¾c + ¾c.
- **If "reset source" also covers the reset signature's own source:** it is a toFG source too,
  so the same argument applies.
- **Weak regular confirmations of slot < m** never source FG, so the P1 gap does not reach
  clause 2.

### §31: is P2 (x's line FG-viable in next-slot restricted sets) derivable?

**Verdict.**
- **Derivable from DrainedAt plus relay** (argued), by the same joint induction as strong-lock
  carry.
- **Not derivable from Healthy plus relay alone.**

**Why Healthy alone is not enough.**
- Old honest rows stay valid forever (§19). In a run that is Healthy but not drained, rows from
  pre-GST camps naming an abandoned entry E′ at heights h(X) and h(X)+1 let a faulty block
  raise hmax to h(X)+2 on the abandoned branch. That branch's tip is viable and, if delivered
  before `freeze(m+1)`, it is in S.
- So viableTree S ≠ ∅ while X (at height ≤ hmax−2) and its line are excluded, and nothing in
  Healthy or NetService forbids those rows.

**Derivation under DrainedAt (x confirmed at slot m after the drain).**
1. **x is high.** It has an honest supporter or actual signer, whose ballot names a block of
   height ≥ H+1 (`hHigh_of_drained`). So h(X) ≥ H+1.
2. **Old rows are harmless.** F1 rules out honest signatures above H before the reset. So
   pre-reset rows only build chains to height ≤ H+1. They cannot push hmax above
   max(h(X)+1, H+1), and they cannot move J past post-reset justifications.
3. **Post-reset rows above H name entries below honest fast-lock targets** (§19
   `PostResetCoherent`). `toFG` reads only fast locks with `slot t ≤ l.slot + 2`
   (`AC.lean:401-407`). After the drain these are strong locks: regular fast `c ≤ 2·score`, or
   optimistic ¾·c. By strong carry (§30b), every honest ballot after them extends them. So x
   (honest supporter) is comparable with each such target, and so with each entry the rows name.
   This is the joint induction: carry at slot j uses P2 at j, and P2 at j+1 uses carry up to j.
   That is §22's `fastLocksComparable_of_drained`.
4. **The deciding entry is in S.** E is the top entry at hmax−1 when `hj+1 < hmax`, or J
   otherwise. It is named by an honest row, since q > faulty. As in §26 (including the
   same-instant closure), the signer held E before `ts m + 2Δ`, or its source lock is backed by
   an honest ballot of slot ≤ m. Either way relay puts E in S. A row from a slot-(m+1)
   optimistic lock is processed after the cast.
5. **Case split.**
   - E ⪰ x: E ∈ S is viable, and its ancestors are stamped no later, so x's line is in
     viableTree S.
   - E ⪯ X: h(X) ≥ hmax−1 with `J ⪯ X` or `hj+1 < hmax`, so X is itself a viable head in S.
   - **Status level.** If x = ⟨X,st⟩ and E sits above X, E is on st's side, because entries are
     comparable with x as nodes (step 3).

**Supply.**
- `hHigh_of_drained`
- F1
- §19 `PostResetCoherent`
- strong-lock carry with §22, as one induction on slots
- §26's S-membership argument
- NetService and ServiceR for FULL readiness (§30)

**Residual.** The induction's base is the first post-drain slot. The drain's 2k+5 slots must
already provide carried strong locks there; that is the same base question as §22, not a new one.

### §30c: clause 2 over Refined's ResetSources family

**The family.** `HighSourceLock r (slot(g)+2) H L n`: a SourceLock, i.e. a JointLock (honest fast,
or attest-duty fast) or any honest lock with `slot(g)+2 ≤ L.slot`, with a high target.

**High targets are post-reset-cut objects.** A block of height ≥ H+1 was not held by any node
honest at resetCut, since H is the maximum honest hmax there and stores only grow. So every
high lock was written after resetCut (resetCut ≈ g + 3 slots), from post-GST votes. That gives the
slot floor for JointLock members too.

**(i) Fast locks that no longer source FG: HOLDS (P2).**
- They are strong: regular `c ≤ 2·score` (`AC.lean:259`), or optimistic ¾·c (`Confirmation.lean:151`).
  Unlock and `live` move a target only to an ancestor (`AC.lean:136, 147-151`), and an ancestor
  of a carried node is carried.
- §30b's strong carry then puts every honest ballot of a later slot above the target, so x is
  above it.
- The same-slot case follows from the overlap argument (§30b).

**(ii) Slow z locks of slot < m: conditional on R's lemma.**
- `ballotAbove_of_high_slow_of_reset_floor` plus the status carry put x's honest supporter (or
  honest actual signer) above the target, and that gives comparability.
- I could not find the lemma on any fetched branch, so I have not checked its proof.
- Its content is the P1 induction of §30, whose base I could not close. If R proves it from
  HighSourceFloor, (ii) holds. If not, narrow the family to fast JointLocks: (i) alone is
  unconditional, with P2.

**(ii) Slow z locks of slot m: HOLDS.**
- `regular m` writes z ⪯ its own confirmation x_z (`AC.lean:260-261`: `path y` includes
  `Extends Φ y x`).
- x_z and x are slot-m confirmations, so they share a signer whose single ballot extends both
  (§30b). Hence x_z is comparable with x, and z, as an ancestor of x_z, is comparable with x.
- Later clipping keeps the target below x_z.

### §29c: A3's points on §29/§29b

**(a) Correct; my ServiceR deadline was wrong.**
- With availability 85, the proposer's e₀ = 94 < a+Δ = 95, so d = 95 and the proposer samples
  before 95. It holds the sample at 100.
- **Repair (A3's (b)):**
  - first availability at 92;
  - casters' envelope at 85 (stamp < freeze 90) and sample at 92;
  - proposer's envelope at 94, so `d = a+Δ = 102`, and its sample arrives at 101.
- **No oracle forces earlier availability.**
  - The older split reads no PTC.
  - `recordedPtc` at X's next slot needed ReadyPayload, and no honest node had the envelope then.
  - HeadOracle: no honest tally has a FULL actual majority for X before slot b's casts, which
    happen at ≥ 110 > 92.

**(b) Correct, and it changes nothing that matters.**
- p's own HEAD walk is restricted, and its envelope stamp is 94 ≥ freeze 90, so ⟨X,FULL⟩ is
  excluded. p takes EMPTY and then its current-slot EMPTY-binding child B (`C.slot = slot`
  gate), so p casts ⟨B,PENDING⟩.
- The other 6 honest casters still cast ⟨X,FULL⟩, so **HeadsTargetProposal still fails**.
- ⟨X,FULL⟩ has actual 9 ≥ 7.5, so the optimistic slot-b lock on ⟨X,FULL⟩ still forms, and
  §29b's conclusion failure stands if (c) is met.

**(c) Correct as written: "withhold X until 49" alone does not split the crossers.**
- Under FrameWindow, viability is fixed per block, and a voter can stop only where every child
  is ineligible.
- So honest slot-(b−2) ballots extend some viable W, and at slot b−1 every honest walk follows
  W's majority at the fork unless the honest slot-(b−2) ballots were themselves split.
- **Repair: a perpetual honest split maintained by boundary-timed faulty ballots** (the original
  §21 crossers/stoppers mechanism, which touches no FG state).
  - **Setup.** Three faulty-built viable branches K1, K2, K3 fork at non-viable nodes, so gates
    are open. Honest slot-j ballots split 3/2/2 among them.
  - **Steering at slot j+1.**
    - f1's slot-j ballot on K2 reaches G2 just before freeze; K2's root is lower than K1's, so G2
      ties 3:3 and takes K2.
    - f2 and f3's ballots on K3 reach G3 just before freeze, so G3 has 4 > 3 and takes K3.
    - G1 sees neither, so K1 wins at 3 > 2.
    - Honest relays of those ballots arrive after freeze, within Δ.
    - The 3/2/2 split regenerates every slot.
  - **Locks.** `regular` confirms only the common meet: 7 early > 5, and `c ≤ 2·7`. So fast
    locks land on the meet, compatible with every branch. No branch reaches ¾, so there is no
    optimistic lock on any K. Every lock is on the meet: no K lock exists, so nothing needs
    trimming.
  - **FG stays static.** Honest sources are the meet, whose rows were already signed
    (`heightPair` abstains). So no new honest rows appear, and hmax, top and J stay constant.
  - **Slot b−1.**
    - The faulty slot-(b−2) ballots all target X. They resolve only where X is held before
      freeze, and the crossers hold it at 49.
    - Crossers see X-line 3 against K1 3 and take the X line on the root tie-break; they vote
      ⟨X,EMPTY⟩.
    - The others see K1 3 > 2 and take K1.
  - **Slot b:** the X line has 3 + 3 = 6 against K1's 4, then the run continues as in §29 with
    the (a) repair.
- **Status: a sketch.** Not built event by event: the base of the split at s₀, and the FG stall
  before s₀ (§29b), are described, not constructed.

**§30c, finished with R's lemma** (`ballotAbove_of_high_slow_of_reset_floor`,
`Lemmas/Healing/Compat/SlowCarryLater.lean:941` on `origin/work/epbs-m4-recon` 367938a25a).
- **It does not assume my P1 base; it closes it.**
  - `slowSource_slot_floor` (`:876`): the oldest saved confirmation behind a high slow lock is
    itself high, so it lies after resetCut. That gives `L.slot ≥ slot(g)+k+1`.
  - So the whole saved window `[L.slot+1−k, L.slot]` is after GST, which is exactly the window I
    could not cover.
  - `ballotAbove_of_high_slow` (`:834`) then carries through
    `jointCarryStep_of_rowSources` + `castRowSources_of_drained`: the joint induction, with §31's
    P2 supplied by drained row sources.
- **Clause 2 (ii) at slots < m therefore HOLDS** for the full ResetSources family, with R's status
  carry (`Compat/StatusDrained.lean`) for the refined target.
- **The same pair settles P1 in §30 clause 1 under DrainedAt:**
  - high slow locks are covered by this lemma;
  - non-high slow sources are covered by `slowStatus_of_not_high` (`:989`, needs
    `slot(aR)+k+5 ≤ σ`).
- **Sorry check.** No `sorry` in SlowCarryLater, StatusDrained or CastRows. The only `sorry` under
  `EpbsGoldilocks/Lemmas` on that branch is `Sleepy/Invariant.lean:2975`, which no Healing file
  imports directly. Transitive axioms were not printed.

**§29 parked.** A3 accepted (a), (b), and (c)'s 3/2/2 step, but initial reachability is open.
Missing pieces:
- M reached by a timeout;
- every competing sibling above the same F;
- live anchors at or below the fork, and an initial 3/2/2 batch;
- no advancing honest proposal in the window.

A3's fine points:
- the faulty slot-(b−2) X ballots should be EMPTY;
- the faulty slot-(b−1) FULL ballots should arrive after all honest ballots are held and before
  freeze;
- watch HeadOracle's actual-held denominators at intermediate reads.

OH keeps the seed as a named input. Reopen only with a direct construction of the base.

### §32: FloorNotPast (lane A) — HOLDS (proved by lane A in `FinalitySlot.lean`)

My independent check agrees with lane A's argument.
- **Finality needs two later blocks.** A finalized F ≻ C needs F justified and then its finality
  pair counted, i.e. two descendant blocks. Each has a strictly larger slot (`stateTransition`
  needs `σ.s < B.slot`, `FG/State.lean:242`). So the holder has a block of slot ≥ F.slot+2 ≥ C.slot+3.
- **Such a block cannot be held yet.** `ingest` drops future-slot items before processing
  (`futureSlot`, `Family.lean:165-178`). By `ts(C.slot+1)+2Δ` only slots ≤ C.slot+1 are held.
- `updateFinality` moves F only to a held chain state's F (`FG/Store/Handlers.lean:34-52`).
- An F strictly above C from earlier rounds is impossible: it would be a descendant of C, with a
  larger slot.

### §33: F2's `WindowLockLine` (⟨X, EMPTY⟩ lock by presentation) — HOLDS from the seed; the scenario is excluded

Context: `nextSlotFastCarry_of_window` (work/epbs-m4-h-fcarry 9587d65afd,
`Compat/NextSlotWindow.lean:231`), which already has the seed `hSeed` (an honest proposal `B`,
`s₀ ≤ B.slot`, `B.slot + 1 < Q.slot`, `HeadsTargetProposal r B`).

**Spec facts, checked.**
- *Equal-time order:* `Event.phase` (`Spec/Model/Run.lean:72-75`): restarts, then ticks, then
  deliveries. A sample delivered at `ts(s)+Δ` is processed after the deadline tick, which votes
  (`AC.lean:309`, `tryHead` sets `voted`), so a receive cannot precede the tick at the same instant.
- *But the ⟨X, EMPTY⟩ ballot needs no such race.* Without X's sample at the tick, ⟨X,FULL⟩ is not
  in `domain` (`ReadyPayload … A.sampled`, `AC.lean:127-131`). `olderStatus` then gives PENDING
  when ⟨X,EMPTY⟩ is not viable either (`ForkChoice.lean:53-63`), `headWalk` stops at ⟨X,PENDING⟩
  (`ChildBinds _ _ .pending = False`), `ready` holds, and `present` shows ⟨X,EMPTY⟩ since
  `X.slot ≠ s` (`AC.lean:123-124, 295-298`). With a sample processed exactly at the deadline the
  retreat (`observed` needs `u < deadline`) lands on the same ⟨X,PENDING⟩.
- *Presentation feeds a fast lock:* yes. `optimisticSelect` (`Confirmation.lean:37-43`) counts
  `actual` signers whose target extends the candidate, with `Candidate` admitting ⟨X,EMPTY⟩ for
  `X.slot < s`, and checks no domain. `live` (`AC.lean:133-137`) later truncates such a lock to
  ⟨X,PENDING⟩ where ⟨X,EMPTY⟩ is outside the domain, but the raw lock stays in `locks`.
- *Heights:* with no honest sample of X before about `ts(s)−Δ` (ServiceR plus envelope relay), no
  honest lock crosses ⟨X,FULL⟩, so no entry in X's FULL subtree gets a quorum (an att names the
  entry block of its source's height, `Duties.lean:21-23`, `Client.lean:81-87`). That subtree
  stays at height ≤ σ(X).h+1, so "X not viable, D viable" needs hmax (or a height-(M−1)
  justification) on a branch disjoint from X's subtree, carried by ≥ q−f honest rows there, while
  ≥ ¾c − f honest seats vote X's line in slot s. That is what the seed rules out.

**Proof sketch (window analogue of `heldStatusLine_of_highLock`).** Let `a` be the honest slot-s
supporter of `l` (already obtained: `honest_optimistic_supporter`), so `l.target ⪯ a.target`, and
`⟨B,PENDING⟩ ⪯ a.target` (`gapBallotsAbove_of_frameWindow`, already used by
`prevSlotLock_F_of_window`).
1. *B is viable at every honest store in the window.* An honest slot-B.slot cast targets
   ⟨B,PENDING⟩, so B is in the caster's viable tree. At `ts(B.slot)+Δ` no block of a later slot
   is held (`futureSlot`, `Family.lean:165-178`), so B's only descendant there is B: B is viable
   there. `IsViable` (`FG/Store/View.lean:19-21`) reads only σ(B) (block-intrinsic), hmax, and
   (hj+1 < hmax ∨ J ⪯ B). In the window hmax = M, `hj+1 < M ↔ ¬top`, and `J` is fixed when `top`,
   so B is viable at every honest window store holding B.
2. *Viability is upward closed in the window:* Y ⪯ Z, Y viable ⇒ Z viable (σ heights are monotone
   along a chain, and J ⪯ Y ⪯ Z).
3. Refined ancestors of `a.target` form a chain, so `l.target = ⟨X,st⟩` and ⟨B,PENDING⟩ are
   comparable (`nodesComparable_of_common`).
   - ⟨B,PENDING⟩ ⪯ ⟨X,st⟩: X ⪰ B, so X is viable at the proposer (Q.slot ≤ N keeps the read in the
     window). R ∈ viableHeads ⊆ viableTree.
   - ⟨X,st⟩ ≺ ⟨B,PENDING⟩ strictly: X ≺ B. For PENDING, R ∈ viableTree via B. For FULL/EMPTY, the
     refined edge out of ⟨X,st⟩ is ⟨C,PENDING⟩ with `ChildBinds X C st`, C ⪯ B, so C is in the
     viable tree. B is held at the proposer (honest proposal, relayed by `ts(B.slot)+Δ`).

So the F2 scenario fails at "X not viable with no viable child binding EMPTY": the first case
makes X viable, and the second puts X's EMPTY child on B's line. `WindowLockLine` can be proved
inside `nextSlotFastCarry_of_window` from `hSeed`; no new premise is needed. Without a seed I did
not finish a trace. The local mechanics above are reachable; the global obstruction would need a
pre-window branch carrying hmax and all honest switching to X's line with no honest proposal on it.

### §34: OW's R1 `WindowStatusLeftRows` (c962bdc64d) — FALSE as stated; holds with E restricted to window rows

**What is too wide:** E ranges over every entry block of `st.tree` (`σ(E).Th = E`, `1 ≤ h`) that has
a higher descendant Y. There is no height floor, no `F ⪯ E`, and no tie to a row sourced in the
window. The drained proof has the floor "above the reset height", which makes every such row
lock-sourced.

**Run.** n = 10, faulty f1–f3, q = 7. Before GST, honest h1–h4 are partitioned with the faulty
on a side branch K off an entry O (height h₀ ≥ 1): K1 ← O, then K2 includes 7 atts (h₀,O) and
enters h₀+1 (entry K2), then K3 includes 7 atts (h₀+1,K2) from h1–h4 (sourced on K) plus f1–f3,
and enters h₀+2. The main line also passes h₀ and h₀+1 (h1–h4 can time out main's entries:
`heightPair` gives a timeout when a target is recorded, and prog counts timeouts,
`FG/State.lean:162-166`). After GST every honest node is on main. K1–K3 are held and never
pruned from `st.tree`. In the window, take any status-bearing source L on main with block P ⪰ F
and a later honest cast c. E := K2, Y := K3: E ⪯ P fails, and no child of P is ⪯ K2. The variant
with K forking above F (F old) also works, so adding `F ⪯ E` does not help; a "viable" restriction
does not help either, since a pre-GST K can sit at height ≥ M−1.

**Correct scope and sketch.** Restrict E to an entry named by an honest row released in the
window (`≥ ts(s₀)`), sourced at an honest live fast lock `l'` of slot ≥ s₀ (toFG: `x ⪯ l'.target`,
source = beacon x, E ⪯ source).
- `l'.slot ≥ L.slot`: `l'` is written from honest ballots that are earlier casts, so they extend
  `L.target` (`StatusPrior`). `l'.target` is comparable with ⟨P,st⟩, so the source is ⪯ P (then
  E ⪯ P) or ⪰ C, the st-child (then E ⪯ P or C ⪯ E).
- `l'.slot < L.slot`: L's honest supporter ballot is an earlier cast, so it extends `l'.target`
  (`StatusPrior` for a status-bearing `l'`, the window beacon carry for PENDING). Both targets are
  below that ballot, and the same case split applies.
- W ∈ S: take W := the target block of `l'`'s counted honest ballot (⪰ source ⪰ E). An honest voter
  held it by `ts(l'.slot)+Δ`, so the caster has it by `ts(l'.slot)+2Δ < freeze(c.slot)` when
  `l'.slot ≤ c.slot−1`. When the row came from a slot-c.slot early lock, its carrier Y has slot
  c.slot, so Y ∈ S. C ∈ S because S is downward closed (parents are admitted first; ancestors of a
  current-slot block). `F ⪯ C` follows from `F ⪯ P`.

The use site then owes "E carries an honest window row": the analogue of "above the reset height".

### §35: OW's R2 `WindowStatusFinalizedPast` (c962bdc64d) — HOLDS (argued, FG quorum intersection plus window constancy)

**Sketch.** c holds P, since P ⪯ c's target (`BallotAbove`) and stores are ancestor-closed. c's
target is in c's frame, so F_q ⪯ it. So P and F_q are comparable, and "P absent from the frame"
means P ≺ F_q strictly. Let C be P's child toward F_q. Suppose `ChildBinds P C st'` with
st' ≠ L's st.
- F_q was finalized at some height h_F by a chain c holds (`updateFinality`). F_q ≻ P, so
  σ(P).h ≤ h_F − 1. The finalizing block is at height ≥ h_F+1, so hmax = M ≥ h_F+1 at c, and
  therefore at every honest store in the window.
- The FULL/EMPTY lock L has an honest supporter whose walk crossed ⟨P,st⟩ inside the window (needs
  L.slot ≥ s₀). P is not a viable head (σ(P).h ≤ M−2), so a viable T ⪰ the st-child exists with
  σ(T).h ≥ M−1.
- If M−1 ≥ h_F+1: T's chain passed height h_F at an entry ≠ F_q, which needs q target or timeout
  atts naming it. Finality of (h_F,F_q) needs q finality pairs. An honest finality-pair sender
  never signs another h_F entry: before, `permits` needs no other target and no timeout at h_F
  (`Client.lean:42-44`); after, `Λ.lock` refuses it (`Client.lean:64`). 2q − n ≥ n/3 > f, so some
  honest validator would do both. Contradiction.
- If M = h_F+1: T is at height h_F, so it needs ¬top or J ⪯ T. At c, (h_F,F_q) is justified, so
  hj = h_F = M−1: top holds, and by the window it holds at the supporter with the same J. J ⪯ T
  forces J ≠ F_q, so two h_F justifications exist, which needs an honest double target at h_F
  (one target per height). Contradiction.

So the child binds st, and `RunExtends r ⟨P,st⟩ ⟨F_q,PENDING⟩`. No reset is needed; this replaces
§22's "FG safety puts a withheld finalized fork below every high block". Scope note: L's
supporter cast and c's cast must both lie inside the window, and `sources` must contain only
window locks.

### §36: Refined's `ConfWalkDomain` (P2) for low ConfLock outputs — HOLDS (argued); §31 step 1 corrected

Context: work/epbs-m4-cac-refined bb89432a1f, `Compat/HealedCarry.lean:316`. ConfLock outputs
x = ⟨X,st⟩ at slot m after the base, with no HighAt. The cast domain `dq` is `inDomain` of the
walk (`AC.lean:213-217`).

**Correction to §31.** Step 1 ("x is high because a supporter's ballot names a block of height
≥ H+1") does not follow: a ballot above x says nothing about σ(X). Low outputs are possible, and
`viable_line_local` cannot be applied to them (it needs `resetHeight+1 ≤ σ(b).h`). The derivation
still goes through for low X, with step 5 split on the height of the deciding entry instead.

**Sketch for low X (σ(X).h ≤ H).** Let E be §31's deciding entry at the cast store: the top entry
at hmax−1 when hj+1 < hmax, else J. E is viable.
- **h(E) > H.** E is named by an honest row of height h(E) > H, so the row is post-reset and is
  sourced by a high joint lock l′ (`AttSourcedByLock`). The joint induction makes `l′.target`
  comparable with x (§31 step 3, unchanged). `l′.target` is high, so it cannot be ⪯ ⟨X,st⟩: it is
  ⪰ the st-child C of X. E ⪯ X is impossible by heights, so C ⪯ E. E ∈ S (§31 step 4), so X and C
  are in viableTree S.
- **h(E) ≤ H.** Then hmax ≤ H+1 (in both cases of E). x's honest supporter (clause 0: regular
  counted signer, or optimistic actual signer) cast a slot-m ballot with target T ⪰ x, and
  σ(T) ≥ H+1 ≥ hmax (`hHigh_of_drained`). So T is viable. The supporter held T by `ts(m)+Δ`, and
  relay gives the caster T by `ts(m)+2Δ < freeze(m+1) ≤ freeze(a.slot)`. So T ∈ S. The supporter's
  ballot extends ⟨X,st⟩, so the child of X toward T binds st and is in viableTree S.
- In both cases every node between ⟨F_q,PENDING⟩ and x lies on that viable line, with each
  intermediate status witnessed by the line's next child, so `domain S` holds.
- **FULL readiness, st = FULL.** The supporter crossed ⟨X,FULL⟩, so it held the envelope and sample
  by `ts(m)+Δ`. Relay and ServiceR give the caster the envelope by `ts(m)+2Δ` and the sample before
  `ts(m)+3Δ = freeze(m+1)`. So `ReadyPayload` holds and `targetStamp ⟨X,FULL⟩ < freeze(a.slot)`.
  `freshFullReady` is vacuous: X.slot < m < a.slot.

"Derivable via the fast-lock machinery" is right for the h(E) > H case. The low case also needs
the supporter-target witness.

### §37: Refined's `hgen` — FALSE (Spec-reachable optimistic output ⟨genesis, EMPTY⟩)

**The Spec does not fix genesis's binding.** The genesis header has `parentPayload = none` and bid
⟨0, key0, 0, 0⟩ (`AC.lean:381-388`). ⟨G,FULL⟩ needs `ReadyPayload G`: an envelope signed by seat 0
that binds G, plus a sample. An honest builder never releases one, because `release` requires
`B.parent.isSome` (`Family.lean:225`). A faulty seat 0 holding the builder role can sign one, and
with `avail` the sample follows. So genesis's children bind EMPTY by default, and FULL becomes
possible when seat 0 is faulty.

**Locks and confirmations differ.** Locks exclude the genesis root (`regular`'s `path` requires
`y.root ≠ genesisRoot`, `AC.lean:257`). Confirmations do not: `getConfirmation` and
`optimisticSelect` only need `Candidate`, which admits ⟨G,st⟩ when F = G (G.slot = 0 < m).

**Run (post-base, drained).** n = 10, f = 3, every slot's committee is all 10 seats.
- FG has not finalized yet, so honest frames have F = G. DrainedAt has no finality clause
  (`DrainedAt`'s fields), and with honest = 7 = q every finalization needs all 7 honest rows.
- The honest line runs through an EMPTY child C0 of G.
- In a post-base slot m, the 7 honest ballots extend ⟨C0,PENDING⟩. f1–f3 cast slot-m ballots
  ⟨G,EMPTY⟩, which are counted: `headStamp` needs only G.slot ≤ m, with G.slot ≠ m.
- At an honest optimistic event before `ts(m)+2Δ` holding all of them,
  `actual(⟨G,EMPTY⟩) = 10 ≥ 7.5`, while every deeper candidate has at most 7 < 7.5. Deepest
  is ⟨G,EMPTY⟩, the veto is false (it is comparable with any anchor on C0's line), and the reader
  is joined.
- So `optimisticSelect = some ⟨G,EMPTY⟩`, and this ConfirmedEventAt is a ConfLock with status
  ≠ pending and genesis root.

**Fix.** Do not exclude genesis. A genesis status output is carried the same way as any other: it
has an honest supporter (an actual signer, since faulty < ½c < ¾c) whose ballot extends ⟨G,st⟩.
`MajorityCastCover`'s genesis exclusion only short-cuts the beacon part (`ballotAbove_genesis`);
the status part at G needs the general status cover with P = G. Alternatively, restate the family
to drop genesis outputs, but then CarriedOn must be shown not to need them.

### §38: OW's follow-ups (fd0d0c639b): the missing step for restricted R1 and for R2 is the seed

**(a) Restricted R1 at its use site.** `castWalkDomain` (`Compat/CastDomain.lean:56`) asks
`hLeft` only of the selected entry E: the entry at hmax−1 below a height-hmax block when
hj+1 < hmax, otherwise J. The window does not make E's row a window row. hmax = M and J are
fixed from `ts(s₀)`, so E and its quorum may predate the window: for example a pre-GST branch K
carrying hmax, as in §34. My R1 sketch sources the row from a window lock, so it does need the
row in the window. But the use site does not need R1. In the window, `castWalkDomain`'s
conclusion (a viable W in S, with P ⪯ W and `good W`) has a direct witness from the seed B
(`HonestProposal`, `HeadsTargetProposal`, s₀ ≤ B.slot < c.slot):
- **B is viable at every honest window store (§33 step 1).** B is in S at the caster: it is an
  honest proposal relayed by `ts(B.slot)+Δ < freeze(c.slot)`.
- **L.target = ⟨P,st⟩ and ⟨B,PENDING⟩ are comparable**, through a common upper bound. For
  L.slot > B.slot this is L's honest supporter ballot (`gapBallotsAbove_of_frameWindow`). For
  L.slot < B.slot it is the honest slot-B casts, which target ⟨B,PENDING⟩ and are earlier casts,
  so they extend L.target (`StatusPrior`). For L.slot = B.slot, L's supporter is a slot-B cast.
  - ⟨P,st⟩ ≺ ⟨B,PENDING⟩: P ≺ B, and the refined edge out of ⟨P,st⟩ is B's ancestor C with
    `ChildBinds P C st`. Take W := B: viable, in S, P ⪯ B, and the status is carried by C ⪯ B.
  - ⟨B,PENDING⟩ ⪯ ⟨P,st⟩: P ⪰ B, so P is viable (window upward closure, §33 step 2). Take
    W := P, a viable head, which satisfies the domain for either status.

**(b) R2's status-preserving witness.** OW is right: §35 used "L's supporter crossed ⟨P,st⟩",
but a counted ballot can be ⟨P,EMPTY⟩ by presentation of a stalled ⟨P,PENDING⟩ (§33). Then
nothing in that walk gives a viable block above an EMPTY child. The witness is again B, and the
seed shortens the argument:
- Case P ⪰ B: P is viable in the window, so σ(P) ≥ M−1. But P ≺ F_q with F_q finalized at h_F
  gives σ(P) ≤ h_F−1 and M ≥ h_F+1 (§35), so σ(P) ≤ M−2. Contradiction.
- Case P ≺ B with B's line through C (`ChildBinds P C st`): c's ballot has slot > B.slot, so it
  extends ⟨B,PENDING⟩ (`gapBallotsAbove`), and it extends ⟨F_q,PENDING⟩ because it lies in c's
  frame. Hence ⟨B,PENDING⟩ and ⟨F_q,PENDING⟩ are comparable.
  - If F_q ⪯ B, F_q is on B's line strictly above P, so it is above C.
  - If B ≺ F_q, then ⟨P,st⟩ ⪯ ⟨B,PENDING⟩ ⪯ ⟨F_q,PENDING⟩.
  - Either way `RunExtends r L.target ⟨F_q.root, PENDING⟩`.

So §35's FG quorum-intersection step is needed only to exclude P ⪰ B, through heights alone.
Both (a) and (b) need the window's seed with s₀ ≤ B.slot < c.slot and L, B, c inside the window.

### §39: Check 5 — frozen `ACHealing.report_follow` without a seed — FALSE (argued; §29/§29b/§29c with the base built before GST)

**Question.** Does `report_follow` (`Milestones/Statements/Healing.lean:81-95`) hold in a frame
window with no honest proposal in `[s₀, B.slot − k]`?

**Verdict: no.** §29b's run, with §29c's repairs (a), (b) and (c), refutes it. A3 parked §29 on
initial reachability. All four missing pieces can be supplied by the history before GST, which
`report_follow` leaves free except for `max g 0 + 4Δ ≤ ts s₀` and `CatchRun`. Status: argued, not
mechanised.

**The four parked pieces.**
1. **M is reached by a timeout, and honest targets at M−1 are spent.**
   - Long before s₀, branch Z enters M−1 at entry E_Z, and every honest validator targets
     (M−1, E_Z).
   - Z's chain has (M−2) justified and not finalized. So `previousHeightJustified` holds with
     `hF ≠ hj`, and the target quorum cannot justify (`justifies`, `FG/State.lean:196-198`).
   - After δt slots the same quorum, counted as progress, times out, and Z's descendant enters M
     (`timesOut`, `:203-206`).
   - Result: hmax = M, hj = M−2, so top is false.
   - Every later honest height pair at M−1 for another entry is a timeout (`heightPair`,
     `FG/Client.lean:63-67`).
   - `ep.timeout` is chosen larger than `N + 1 − X.slot`, so no timeout fires in the window.
     `report_follow` does not bound `timeout`.
2. **Every competing branch sits above the same F.** No fin quorum ever forms (justifications
   alternate with blocked heights), so F = genesis in every honest frame.
3. **Live anchors at the meet, and the initial 3/2/2 batch.**
   - Take g = ts(s₀) − 4Δ = ts(s₀−1).
   - Before GST, groups G1 = {h1,h2,h3}, G2 = {h4,h5}, G3 = {h6,h7} each hold only their branch
     K1, K2, K3, which fork at the non-viable meet (height M−2).
   - Each K_i entered M−1 with the old (M−2) rows of the meet's chain, and K1 contains Z.
   - Faulty ballots never put a K_i at ½ inside one group, so the only fast locks are on the meet
     (regular: the meet has c ≤ 2·score), and nothing reaches ¾ for an optimistic lock.
   - The slot-(s₀−1) walks read slot-(s₀−2) views cut at `freeze(s₀−1) < g`, so they see the
     split from before GST.
   - From s₀ on, §29c(c)'s boundary-timed faulty ballots regenerate the 3/2/2 split every slot.
   - `CatchRun` only forces honest-accepted pre-GST blocks to be caught up within 2Δ: all K_i are
     delivered at GST, and X was never accepted by an honest node before GST.
4. **No honest proposal advances anything.**
   - Every proposer in `[s₀, b−1]` is faulty and does not propose: the "no seed" regime.
     An honest proposal there would merge views through its declarations and break the split.
   - B (slot b) and the honest proposal at N = b+3 include only rows that are already on chain or
     are timeouts at M−1, so no quorum advances and hmax, top and J stay fixed through
     `ts N + 2Δ`.
   - B has σ(B) = M−1 = hmax−1 with hj < M−1, which agrees with `proposal_height`.

**Run, slots b−1 to b+3.** n = 10, faulty f1–f3, every committee is all seats, q = 7, Δ = 10,
ts(b) = 100. X is an old faulty block, a viable head at M−1 under non-viable Y0. It entered M−1
with old honest rows for Y0's entry (§19).
1. **Slot b−1.**
   - X is released to G1 at 49 < freeze(b−1) = 50. The others get it at 51.
   - G1 sees the X line and K1 tied 3:3 (the faulty slot-(b−2) ballots are ⟨X,EMPTY⟩) and takes
     X on the root tie-break. FULL is not in G1's domain, so G1 votes ⟨X,EMPTY⟩.
   - G2 and G3 (X not in S) take K1 at 3 > 2.
   - f1–f3 vote ⟨X,FULL⟩, delivered after the honest ballots and before freeze b = 90.
2. **Envelope and samples (§29c(a)).**
   - X's envelope reaches the honest casters at 85, and first availability is at 92.
   - Casters sample at 92: d = 102.
   - The proposer p of B gets the envelope by relay at 94, so d = a+Δ = 102, and samples at 101.
3. **Slot b.**
   - Views: the X line has 3+3 = 6, K1 has 4, and the gates are open, so every walk reaches X.
   - Older split at X: e = f = 3, and ¬parentViable holds at every store (window).
   - The 6 casters other than p: FULL is in the domain (`targetStamp ⟨X,FULL⟩ = 85 < 90`, sample
     held by 110), e ≤ f, so they vote ⟨X,FULL⟩.
   - p at 100 has no sample, so it takes EMPTY: B binds ⟨X,EMPTY⟩, and p casts ⟨B,PENDING⟩
     (§29c(b)).
   - f1–f3 vote ⟨X,FULL⟩. Actual signers of ⟨X,FULL⟩ are 9 ≥ 7.5, so every honest node writes an
     optimistic slot-b lock on ⟨X,FULL⟩.
   - HeadOracle: no honest tally has an actual FULL majority before 110 > 92.
4. **Slots b+1 to b+3.**
   - Every honest anchor is at or above ⟨X,FULL⟩. Unlock never trims it, since conflicts ≤ 3 < 5.
   - The honest proposal call at ts(b+3) = ts N has `d.head` equal to X or a block binding FULL
     at X.
   - Any R ⪰ B lies on X's EMPTY side, so `Goldilocks.Anc (HonestBlocks r) R D` fails for every
     candidate R: the existential conclusion is false for every honest y.

Premises met: HealthyRun (every honest relay within Δ after g, 3 < 10/3, Admissible checked in
§29c), NetService, CatchRun, the FrameWindow over `[ts s₀, ts N + 2Δ]`, `s₀ + 2k = b`, and
`b + 1 ≤ N`.

**(2) is moot.** A first warm honest proposal's own unanimity cannot replace the seed: in this run
B is the first warm honest proposal and is reorged.

**Fixes.**
- **(i) Statement:** add the seed to `report_follow`, as OH's WarmSeed: an honest L with
  `HeadsTargetProposal r L` and `s₀ ≤ L.slot ≤ B.slot − k`. Equivalently, a bounded
  honest-proposal gap that supplies such an L.
- **(ii) Spec, §21 (v):** key the older FULL waiver on the beacon's own head viability
  (`¬ B ∈ Φ.viableHeads`) instead of its parent's. X is a viable head, so the casters would need
  `10 < 2f` for FULL, take EMPTY, and agree with p.

Either fix is a decision for fradamt.

### §39a: does fix (ii) repair the runs, and which frozen statements read the parent waiver

**(ii) repairs both known runs.** (ii) is: the older FULL waiver keys on `¬ B ∈ Φ.viableHeads`
instead of `¬ parentViable Φ B`.
- **§21c / §24 / §27** (heal_after_reset, FinalOpeningHeads).
  - At Q's casters, B is a viable head, so the waiver is off and FULL needs `10 < 2f = 10`, which
    fails. They take EMPTY, which is viable because B is a viable head.
  - At p, B is also viable, so p takes EMPTY as well. The two agree.
  - The casters then take Q, a current-slot child binding EMPTY, and cast ⟨Q,PENDING⟩. No
    optimistic lock on ⟨B,FULL⟩ forms.
- **§29 / §39** (report_follow).
  - X is a viable head, so e = f = 3 no longer gives FULL. The casters take EMPTY, then B, and
    cast ⟨B,PENDING⟩.
  - No ⟨X,FULL⟩ lock forms, and B is not reorged.

**But (ii) is incomplete.** The underlying mechanism is a readiness lag: FULL is in the casters'
domain, the proposer lacks the sample, and only faulty seats vote FULL, so e ≤ f ≤ c/2. That
mechanism survives at a non-viable older beacon X′ whose FULL child and EMPTY child are both in
the viable tree.
- Under (ii) the waiver is on at X′.
- The casters, holding the sample, take FULL (e ≤ f).
- The proposer, without the sample, takes EMPTY. The §29 constraint does not help, because no
  honest node votes FULL.
- Same failure: the existing §29c split, with X′ in place of X.

**Candidate complete fix (sketch, unverified):** `fullEligible := viable F ∧ (¬viable E ∨ 2f >
participants)`, i.e. drop the waiver whenever EMPTY is available.
- If EMPTY is viable, FULL needs a strict majority. That needs honest FULL voters, whose samples
  reach the proposer before `ts b` (§29 constraint), so both sides agree.
- If EMPTY is not viable, a proposer without the sample stops at ⟨X′,PENDING⟩, and its proposal B
  is an EMPTY child of X′. B is a viable, current-slot block in the casters' S, so at the casters
  EMPTY becomes viable and FULL needs a majority. They take EMPTY, then B.
- This also covers §21c and §29. Its liveness cost and the reason behind the parent lookup's
  "deliberate" ruling are for fradamt or A3.

**Frozen statements that read the waiver.**
- `ProposerVotersAgree` (`Milestones/Statements/Agree.lean:81-139`, trusted surface) takes
  `parentViable qp.frame B ↔ parentViable qy.frame B` as a hypothesis for older splits, together
  with two-way readiness.
  - It assumes agreement rather than relying on the waiver, so it stays true.
  - Under (ii), or the candidate fix, that hypothesis must be restated (to `B ∈ viableHeads`
    agreement, or to E-viability agreement), as a trusted-surface edit.
  - Its two-way readiness hypothesis is exactly what §29/§39 violate, which is why this row is
    not refuted while report_follow is.
- `FinalOpeningHeads` (`Lemmas/Reductions/FinalHeight.lean:281`) is a reduction in Lemmas, not a
  frozen row. It fails in §21c (§27), and (ii) repairs that run.
- No other `Statements/` or `Milestones/Statements/` file mentions `parentViable` or
  `olderStatus` (grep on work/epbs-m4-base). The waiver enters frozen conclusions only through
  the Spec's walk.

**Independent read.** Thread T-01a23d27 checked the local mechanism and agrees: the
height/floor shortcut does not exclude a least-warm older FULL rival X (viable head, non-viable
Y below, ¬parentViable waiving the majority, e = f = 3). For an X honestly proposed inside the
window the gap closes; the danger is a pre-window or faulty-built X. It leaves global
reachability open, which §39 claims to supply before GST.

### §39b: A3's read-back of §39 — base repaired (argued)

**(i) Branch isolation: agreed, and the split does not need it.** Stores only grow, so every
signer of (M−1, E_Z) holds E_Z, and E_Z (height M−1, top false) is viable. The repaired base
splits honest walks by *views*, not by blocks:
- All branches are children, binding EMPTY, of one non-viable fork block Φ₀ at height M−2 whose
  chain has its M−2 entry at E_m ⪯ Φ₀:
  - K0 holds E_Z and then Z;
  - K1, K2, K3 each enter M−1 with the rows R1 below;
  - Y0's line holds X.
  Every honest node holds every branch except X (withheld). K0 is viable, and no honest ballot
  ever scores it.
- **Initial split, before GST.** Delivery before GST is arbitrary, ballots included, so the
  adversary chooses which ballots each node holds at each freeze.
  - At a slot t ≤ s₀−2, every honest ballot of slot t−1 is held back past `freeze(t)`, and f_i's
    single ballot on K_i reaches only G_i before it. G_i's walk then meets the open gate at Φ₀
    with scores K_i 1, the others 0, and takes K_i.
  - Older honest fast and slow locks have expired by then (expiry ≤ slot + k, with no renewal
    while confirmations are starved of held ballots). So anchors are ⟨F,PENDING⟩ or ⟨Φ₀,EMPTY⟩,
    below every branch.
  - From slot t+1 on, §29c(c)'s steering keeps the 3/2/2 split (A3 accepted it). Regular fast
    locks land only on ⟨Φ₀,EMPTY⟩: its score is ≥ 7 and each K_i has ≤ 4 < 5. No K_i reaches ¾.
  - With g = ts(s₀−1), the first walks after GST read views cut at `freeze(s₀−1) < g`.

**(ii) Loose BJ: the rows, records and post-prune state.** n = 10, q = 7, honest h1–h7, faulty
f1–f3. Write σ_m for the state at E_m, with h = M−2 and hj ≤ M−4 (M−3 entered by timeout), so
`previousHeightJustified σ_m` is false.
- **R1:** (M−2, E_m, target) by h1–h4 and f1–f3. fin is whatever lower pending pair is permitted,
  so any finality stays below Φ₀.
- **R1′ (the records):** h1–h4 later visit a branch K′ forking below E_m whose M−2 entry is
  E′ ≠ E_m, and sign (M−2, E′, timeout); `heightPair` gives a timeout since target(M−2) = E_m.
  Now Λ.timeout(M−2) = {E′} for h1–h4.
- **E_Z** includes R1. At M−2, `justifies` holds (q targets; ¬previousHeightJustified), giving
  J = E_m, hj = M−2, pending [(M−2,E_m)]. `advance` then gives h = M−1, Th = E_Z, so
  previousHeightJustified holds at E_Z.
- **R3:** (M−1, E_Z, target) by h1–h4 and f1–f3. For h1–h4, `finalityPair σ(E_Z)` asks
  `permits(M−2, E_m)`, which fails because timeout(M−2) ≠ ∅ (`Client.lean:42-44`), so fin = none.
  f1–f3 put fin = none.
- **Z** (on K0, Z.slot ≥ ThSlot(E_Z) + δt) carries R3:
  - after processAtt: target = prog = 7;
  - finalizePrune: fin(M−2) = 0 < 7, so F is unchanged (below Φ₀, hF < M−2) and pending stays
    [(M−2,E_m)];
  - `justifies`: 7 ≥ q, but previousHeightJustified holds with hF ≠ hj, so it fails;
  - `timesOut`: 7 ≥ q and the δt condition holds, so `advance` gives h = M, Th = Z, hj = M−2,
    J = E_m.
  Result: hmax = M, top false.
- **K1, K2, K3 and X** each include R1, so each justifies E_m and enters M−1, with the same J and
  hj. X is the viable head at M−1 above non-viable Y0, Y0 ⪰ Φ₀.
- **No finality ever.**
  - (M−2,E_m) finality pairs can come only from h5–h7 and f1–f3: 6 < 7.
  - Later honest rows: h1–h4 have spent target(M−1) on E_Z, so their rows for (M−1, X) are
    timeouts. h5–h7 target (M−1, X), and with f1–f3 that is ≤ 6 < 7.
  - ep.timeout > N+1 − X.slot, so no timeout fires in the window, and hmax, top and J stay fixed
    through `ts N + 2Δ`.

**Lock carry to b+3: renewal.**
- The slot-b optimistic lock on ⟨X,FULL⟩ has `fastExpiry = min(b+k, b+2) = b+2` (no older live
  fast lock), so it alone would expire at slot b+3.
- Proposers at b+1 and b+2 are faulty and silent. In slots b+1 and b+2 every walk starts at the
  anchor ⟨X,FULL⟩ and stops there (X has no FULL child). All 10 ballots are ⟨X,FULL⟩, so each slot
  writes a new optimistic lock on ⟨X,FULL⟩.
- The slot-(b+1) lock has expiry `min(b+1+k, (b+2)+c) ≥ b+3`, since k, c ≥ 2 (`c = ep.fgSlots`).
  The slot-(b+2) lock likewise lives past b+3, and unlock never moves either.
- So the honest proposal at ts(b+3) anchors at ⟨X,FULL⟩, and its `d.head` is X. Every R ⪰ B
  satisfies R ≻ X, so `Anc R X` fails.

**No invariant found that excludes the no-seed regime.** The only places the regime meets the
protocol's convergence machinery are honest proposals (view merge) and FG progress. Here the
first is absent by the regime itself, and the second is frozen by spent M−1 targets and denied
finality pairs. Status: argued, not mechanised. The parts A3 already accepted (§29c (a), (b),
(c)) are unchanged.

### §40: SC2's `PreBaseTipCovered` against PSP's late-sample run — HOLDS (argued); the lock is not dropped

Context: work/epbs-m4-prebase 4a6f912a6e, `Compat/PreBaseTip.lean` (`preBaseTipCovered_of_parts`,
`belowResetSource_of_writtenLock`, G4 `WrittenLockHeld`); `PreBaseTipCovered` in
`Compat/HealedSources.lean:445`, with b = d = ts(B.slot)+6Δ = ts(s+1)+2Δ, s = B.slot.

**PSP's run is reachable up to the record.** n = c = 10, f1–f3 faulty, the builder of B faulty.
- The envelope reaches every honest node before freeze(s+1). Six honest voters observe the sample
  just before their deadline ts(s+1)+Δ. They stop at ⟨B,FULL⟩ (no slot-(s+1) proposal) and present
  ⟨B,FULL⟩.
- The writer w gets its sample only just before d, so its own deadline ballot is ⟨B,EMPTY⟩. It
  holds the envelope, so FULL ballots are resolved (`targetStamp` needs only the envelope).
- f1–f3 send ⟨B,FULL⟩ ballots to w alone, late. At an event at time t ∈ (ts(s+1)+Δ, d), w holds
  6 + 3 = 9 ≥ 7.5 actual signers on ⟨B,FULL⟩. `optimisticSelect` (`Confirmation.lean:37-43`)
  returns ⟨B,FULL⟩ without a domain check, and w records it.

**The step that fails: "live then drops the lock in the same event".** In the Spec:
- `optimistic` (`AC.lean:236-243`) stores `⟨x, slot t, true, _⟩ :: live A`. `live` is applied to
  the *earlier* locks; the new lock is stored as written.
- The later AC calls of the same engine event (`CallLog.lean`) are:
  - ingest, retry and own records: `onMessage`/`onBlock` = `tryHead ∘ optimistic ∘ receive`
    (`AC.lean:387-396`);
  - `proposal` and `toFG`, which leave `locks` unchanged;
  - the tick duty, which is the first duty of its event. `regular` runs only at t = ts+2Δ, where
    `optimistic` cannot write (strict `t < ts + 2Δ`).
- `optimistic` with `none` leaves `locks` unchanged. With `some y` it pushes y unclipped, and
  y = x for the event's final record:
  - within an event, `actual` only grows (pools, stamps, tree);
  - two ¾c actual sets share an honest single signer (¾c+¾c−c = c/2 > f), so y is comparable
    with x;
  - y ≻ x would rewrite the record;
  - y ≺ x needs x vetoed, which is excluded under DrainedAt because live locks are comparable with
    x (§30b clause 2; F cannot pass B, §32).
- `tryHead` after w's vote or after the deadline (`AC.lean:285`) returns its input unchanged.
- So at cut a+1 (cutTime = t < d ≤ z), w's raw `locks` contains `⟨⟨B,FULL⟩, s+1, fast⟩`.
- `SourceLock` (`SameSlotRun.lean:138`) reads raw `node.ac.locks` at any honest cut, and
  `ResetSources` needs only `cutTime n ≤ z`, not that the lock is still held at z. Slot s+1 ≥
  slot(g)+2, and the target is high (`belowResetSource_of_writtenLock`).
- So the lock is a ResetSources member, and the reader's tip (⪯ record ⪯ target) is covered. The
  clip to ⟨B,PENDING⟩ comes later, at w's `regular` tick at d (`locks := f ++ z ++ live`) if the
  sample is still missing. It does not matter.

**The one in-event clip without a re-push: pre-deadline `tryHead` with `¬mayHead`.** Here w is not
on the slot-(s+1) HEAD committee and the early-vote test passes. It returns `walk`'s
`U = unlock(live …)` (`AC.lean:292`), which clips the new lock to the deepest domain node below x.
- **This branch cannot hit PSP's case.** Before the deadline, honest actual signers are early
  voters. Their targets are current-slot blocks C ⪰ x in w's tree. A C that binds FULL at B is
  admitted only with `ReadyPayload B` (`missingDependency`, `Family.lean`), so the sample is
  there.
- **x ∈ domain then reduces to viability of x's line at w.** That is P2 under DrainedAt (§31,
  §36, argued).
- So a mechanised G4 needs this branch handled by P2, or `domain` shown directly.

**Late release is not ruled out, and no other cover is needed.** Neither honest builders,
ServiceR nor the sampling rules exclude it. Other covers are not needed: other nodes' locks, or a
ConfRecord after d (none need exist when z < ts(s+2)+2Δ).

**G4 is stated too broadly.** It quantifies over every record write of the event. An intermediate
write x₁ followed in the same event by a deeper y can end the event clipped. BelowResetSource only
uses the write that `latestConfirmed_writer` returns, whose value is the event's final record.
Suggest stating G4 for that write, or with `RunExtends x l.target` instead of `l.target = x`.

### §41: SC2's regular-record gap (participants majority without a committee majority) — REACHABLE; `PreBaseTipCovered` FAILS (argued)

Context: work/epbs-m4-prebase 8c8aae05ea, `Compat/PreBaseTip.lean` (`RegularWriteMajority`,
`RegularResultMajority`, `regularWrite_lockHeld`, `preBaseTipCovered_of_parts`); `regular` at
`Spec/AC.lean:243-263`; `getConfirmation` at `Confirmation.lean:25-26`. Q is the honest opening
proposal of slot u (the question's B), b = d = ts(u)+6Δ = ts(u+1)+2Δ.

**Reduction.** A regular record w ⪰ ⟨Q,PENDING⟩ at an event ≤ d is the slot-u regular at d, and
w = ⟨Q,PENDING⟩: a slot-u ballot only resolves on a block of slot ≤ u (`headStamp`), so no
descendant of Q scores, and ⟨Q,FULL/EMPTY⟩ is not a slot-u `Candidate`. Every honest seat casts
(`honest_seat_casts_by`), honestly emitted ballots reach every honest node strictly before
ts(u)+2Δ (`NetService.message` is strict), and the committee has an honest strict majority
(`seatHonestMajority_of_healthy`). So `RegularMajority` on ⟨Q,PENDING⟩ holds **iff** every honest
slot-u HEAD targets ⟨Q,PENDING⟩ (`HeadsTargetProposal r Q`; then `opening_directional_majority`
and `regularLock_of_majority` give the fast lock). The gap is exactly the failure of
`HeadsTargetProposal` for the opening. DrainedAt does not supply it: its suppliers
(`heads_target_proposal_of_window`, `honest_heads_target_proposal_of_inputs`) need FrameWindow, a
warm seed and `DeadlineCastInputsSubset`, and §27 already refuted the DrainedAt-only form
(`FinalOpeningHeads`). §27's run moves *all* honest casters to ⟨B,FULL⟩, so nothing is recorded on
Q. The new point is a *partial* split.

**Run (§21c, with the faulty slot-(u−1) ballots made late).** n = 10, every committee all seats,
honest h1–h7, faulty f1–f3, q = 7, Δ = 10. Slots u−2 = k−1 (B, faulty builder) and u−1 = k (no
block) exactly as §21c: 2 honest ⟨B,FULL⟩, 5 honest ⟨B,EMPTY⟩ slot-(u−1) ballots, envelope and
samples at every honest node by ts(u−1)+Δ, the slot-(u−2) fast lock ⟨B,PENDING⟩ everywhere.
- **Change:** f1–f3's ⟨B,FULL⟩ slot-(u−1) ballots are sent to p (Q's proposer) and to h_a, h_b at
  ts(u)−ε, after freeze(u) = ts(u)−Δ, so they are in no honest frozen view. p's proposer view
  (⊤ cut) has f = e = 5 of 10; `parentViable B` holds at p (§21c), so FULL needs 10 < 10: p takes
  EMPTY, Q binds ⟨B,EMPTY⟩ and carries the 7 rows (hmax + 1). Q's declaration carries the three
  faulty ballots.
- **Casters** (all hold Q, so ¬parentViable B and the older waiver is on; FULL is in every
  caster's domain, §21c). The walk view is the frozen view (f = 2, e = 5) merged with Q's
  declaration, but `Declaration.merge` adds a declared ballot only if the caster holds it
  (`A.heads.counts`, `AC.lean:173`).
  - Y = {h1,…,h4}: Q arrives at ts(u)+1, the relayed faulty ballots at ts(u)+Δ−2ε (< ts(u)−ε+Δ,
    so `NetService` is met). At Q's arrival f = 2 < e = 5 → EMPTY → Q (current slot, eligible) →
    ready → **early** HEAD ⟨Q,PENDING⟩.
  - X = {p, h_a, h_b}: faulty ballots held before Q → f = e = 5, waiver → ⟨B,FULL⟩ (B has no FULL
    child); head slot u−2 ≠ u, so they wait and cast ⟨B,FULL⟩ at the deadline.
  - f1–f3 are silent in slot u.
- **Regular at d, any honest writer W.** Held slot-u ballots: 7 honest, all early. score⟨Q,PENDING⟩
  = 4, participants 7 < 8 → `getConfirmation` = ⟨Q,PENDING⟩. Not vetoed: W's anchor is the
  ⟨B,PENDING⟩ fast lock (no optimistic lock in slots u or u+1: at most 7 actual signers < 7.5).
  Fast lock: committee 10 ≤ 2·score only for ⟨B,PENDING⟩ (7); ⟨B,EMPTY⟩ has 4. Slow lock ⪯ the
  slot-(u−1) saved result ⟨B,PENDING⟩. So W records w = ⟨Q,PENDING⟩ and installs only locks
  ⪯ ⟨B,PENDING⟩. This is SC2's configuration (41/39 of 80 participants scales the same way).
- Admissible as §21c (PTC faulty majority; HeadOracle: the payload is available from slot u−1).

**(2) No reset source covers w.** Take z ∈ (d, ts(u+2)+2Δ) and a ready reader W at a cut in
(d, z]. Slot-(u+1) casters see slot-u e = 4 > f = 3 at B → EMPTY → Q-line, so W's output head
extends Q and `refinedTip` = ⟨Q,PENDING⟩ ≠ floor. Every honest lock at cuts ≤ z (raw locks, the
`tickPre` locks of `JointLock`, slow locks) has target ⪯ ⟨B,PENDING⟩: regular fast locks of slots
≤ u land at ⟨B,PENDING⟩, no optimistic selection reaches 7.5 actual, and the next regular is at
ts(u+2)+2Δ > z. There is no `ConfRecord` in (d, z] either (regulars only at +2Δ ticks, no
optimistic selection). So `PreBaseTipCovered r g d z d P` is **false**, and with it
`RegularWriteMajority r Q d` and `RegularResultMajority r g d`.
- `healedReads_compatible_drained`'s *conclusion* is not refuted by this run: every tip is
  ⪯ ⟨Q,PENDING⟩ or ⪯ ⟨B,PENDING⟩, all comparable (no ⟨B,FULL⟩ record or lock exists). Only the
  route through `HealedQ` covers breaks.

**(3) What would close it.**
- A premise giving `HeadsTargetProposal r Q` for the opening (FrameWindow + seed, or PromptHeads
  at slot u, G4(b)'s route); then the lemma chain above proves `RegularWriteMajority`.
- Or Spec fix (ii) of §39a (older waiver keyed on B's own head viability): X then needs
  10 < 2·5 for FULL, takes EMPTY, and all honest casters target Q.
- Or a different cover for w: none exists in this run up to ts(u+2)+2Δ, so restricting z is no help
  short of z ≥ ts(u+2)+2Δ plus a slot-(u+1) majority, which is again a unanimity premise.

### §41b: Joint's deadline-instant clip of the §40 lock — NOT REACHABLE (event order)

Question: in §40's run, the honest deadline ⟨B,FULL⟩ ballots and the faulty ones reach w exactly at
t = ts(s+1)+Δ in receipt events before w's own tick; w records ⟨B,FULL⟩, pushes the fast lock, and
the same `onMessage`'s `tryHead` (t = deadline, voted ≠ s+1, w off the committee) returns the
walk's `unlock(live …)` state, clipping the new lock to ⟨B,PENDING⟩.

**The ordering is impossible.**
- `ExecutionValid.sorted` (`Spec/Model/Conditions.lean:83`) orders events by `Event.keyLe`, and
  `Event.phase` (`Spec/Model/Run.lean:77-81`) puts all ticks at a time before all deliveries at
  that time. `tick_total` gives w (honest, awake after GST) a tick at t.
- So w's tick at t precedes every delivery at t. Its `tick` runs `tryHead` at t = ts+Δ: not
  voted, `deadline < t` false, so it sets `voted := s+1` before the `¬mayHead` return
  (`AC.lean:286-290`).
- The honest deadline ballots are emitted at their senders' ticks at t (head ⟨B,FULL⟩ has slot
  s ≠ s+1, so no earlier cast), hence reach w at the earliest in a delivery at t, after w's tick.
  The 3 faulty ballots alone are 3 < 7.5.
- At that delivery `optimistic` pushes ⟨⟨B,FULL⟩, s+1, fast⟩ :: live, and `tryHead` returns its
  input unchanged (voted = s+1). No clip; cut a+1 holds the lock, as in §40.
- Pre-deadline crossings are §40's case: only early voters' ballots resolve before t, and they
  target current-slot blocks, which need `ReadyPayload B` to bind FULL.

**Backup cover, even if a clip occurred.** w's sample must arrive before ts+2Δ: honest voters
sampled before t, so availability a < t (SampleSound), and ServiceR gives a receipt cut strictly
before max(a,e₀)+Δ ≤ t+Δ. A receipt after the crossing is an `onMessage (.observation)` at a time
< ts+2Δ, whose `optimistic` re-selects ⟨B,FULL⟩ (actual only grows; ⟨B,FULL⟩ is comparable with
the clipped ⟨B,PENDING⟩ anchor) and re-pushes the unclipped lock. That lock is then held at a cut
< ts+2Δ ≤ d ≤ z, which is a ResetSources member over the record. So G4 (`WrittenLockHeld`) holds
in either case (argued).

### §41c: §41 under (3′) sole-FULL — the split is gone, and no other split was found (argued)

Spec: land/epbs-heal-sole-full-wip 3d489fb1ec, `olderStatus` with
`fullEligible := viable F ∧ (¬viable E ∨ participants < 2f)`; `viable` is the walk's `inDomain`.
This is §39a's "candidate complete fix".

**The §41 run.** At every honest caster, ⟨B,EMPTY⟩ is in the domain: Q binds EMPTY at B, and Q is a
current-slot block, so it and its ancestors are in the restricted set S.
- X = {p, h_a, h_b} sees f = e = 5 of 10, so FULL needs 10 < 10 and fails. They take EMPTY, then Q
  (current slot, eligible), and cast ⟨Q,PENDING⟩.
- Y casts ⟨Q,PENDING⟩ as before. All 7 honest ballots target Q, so the regular at d has
  10 ≤ 2·7 and installs the fast lock ⟨⟨Q,PENDING⟩, u, fast⟩. That lock is a ResetSources member
  over the record, and the §41 `PreBaseTipCovered` failure is gone.
- §21c / §27 (all honest to ⟨B,FULL⟩) and §29 / §39 go away the same way (§39a).

**Why no other older-split disagreement survives (argued).** Compare p (proposer walk, S = tree, ⊤
view at ts(u)) with an honest caster c at the deadline ts(u)+Δ. Early casts are always
⟨Q,PENDING⟩: an early cast needs a current-slot head, and Q is the only current-slot block.
1. **Same counts.** c's frozen view (cut freeze(u)) is inside p's view: whatever c admits before
   ts(u)−Δ reaches p strictly before ts(u). Every ballot p declares, and every envelope p used to
   resolve one, reaches c strictly before ts(u)+Δ (`NetService.message`, p admitted it by
   ts(u)). So at the deadline the merged view (frozen ∪ (declared ∩ held)) is p's declared view:
   the same f, e and participants. §41 needed the early walk of Y, whose head was Q anyway.
2. **Viability transfers from c to p for blocks p holds.** c's store is p's store plus Q and late
   extras, so hmax_c ≥ hmax_p and hj_c ≥ hj_p. Checking `IsViable`'s three cases, a W in p's tree
   that is viable at c is viable at p. The only case that is not immediate is hmax_c = hmax_p =
   hj+1 with J_c ⪯ W, ¬J_p ⪯ W. That needs two distinct justified entries at height hmax−1. They
   would be conflicting, and conflicting entries need q+q−n = 4 > f signers who double-target,
   which honest `heightPair` forbids. A block in c's S off Q's line was admitted before freeze(u),
   so p holds it. Hence: E viable at c ⇒ E viable at p, unless E's witness lies on Q's own line.
   The same holds for F.
3. **Case analysis.**
   - p takes FULL with E not viable. Then E is not viable at c (by 2; Q's line goes through
     ⟨B,FULL⟩). F is viable at c through Q's line, so c takes the sole FULL as well.
   - p sees both viable and takes FULL (2f > P, e ≤ f). If c sees both viable, the same counts
     give FULL. If E is not viable at c, it takes the sole FULL.
   - p takes EMPTY. Then Q is on the EMPTY side, so E is viable at c through Q's line. If F is not
     viable at c, c takes EMPTY. If both are viable, the same counts give EMPTY.
   - p stays PENDING (neither viable at p). Then F is not viable at c (by 2), E is viable at c only
     through Q, and c takes EMPTY, Q's line. Also 2f > P forces an honest FULL voter (honest seats
     are a strict majority and wildcards are faulty), whose sample reaches p before ts(u−1)+3Δ by
     ServiceR. So a missing sample alone cannot leave F out of p's domain while c has it.
4. **Fresh split at Q's parent (unchanged by (3′)).** e = f = 0 (origin votes). If Q binds FULL,
   c has fullBound, counts YES more liberally than p, and holds the sample because it accepted Q.
   If Q binds EMPTY, removing L late-YES-only seats preserves 2yes ≤ participants, so c does not
   flip to FULL.

**What is left (not refuted, not proved).** The agreement still uses the other conjuncts of
`DeadlineCastInputsAt`, which (3′) does not change:
- Q is a viable head at c;
- c's unexpired lock lines extend ⟨Q,PENDING⟩ (CastLockLines);
- extra old blocks stay out of c's walk set (§11).

Its `parentViable p.frame C → parentViable q.frame C ∨ …` conjunct is now obsolete. FrameWindow
was needed mainly to pin hmax for the parent waiver, so a DrainedAt-only `HeadsTargetProposal` for
the opening now looks attainable. I found no run that splits honest slot-u casts under (3′).

### §42: F2's same-slot `ReadHeadCover` after an optimistic record — TRUE via the record's own lock (argued); route (1) is false

Context: work/epbs-m4-h-readext 616399f833, `SleepyRows/ReadHeadWindow.lean`
(`headRead_extends_of_update_window`), `ReadExtension.lean` (`ReadHeadCover`). Setting: SleepyRun,
`ACServiceBefore`, `AnchoredFrames`, event safety. y's record at cut i is c, from an optimistic
selection at slot m+1 (time t_c < ts(m+1)+2Δ). The read x := `confirmedReadAtCut r y i` = `refinedTip` ⪯ c.
The later cut k is in slot m+1 with time ≥ ts(m+1)+2Δ.

**Route (1) is false: an honest slot-(m+1) ballot need not extend c.** Use committee 10 with
f1, f2 faulty, c = ⟨B,FULL⟩, and B of slot m with a faulty builder. Six honest voters get the
envelope at ts(m+1)+Δ−3ε, and the payload is available then. They sample and vote ⟨B,FULL⟩ at the
deadline, and f1, f2 also vote ⟨B,FULL⟩. Honest h′ gets the envelope at ts+Δ−ε by relay. ServiceR
only forces its sample before a+Δ = ts+2Δ−3ε, so h′ samples after its deadline. At the deadline,
`tryHead` retreats to the deepest ready node ⟨B,PENDING⟩ and presents it as ⟨B,EMPTY⟩
(`present`, B.slot ≠ m+1). y holds 8 ≥ 7.5 actual signers on ⟨B,FULL⟩ before ts+2Δ and records c.
So F2's `hheads` with x = c fails. A selection reads one view, and other honest ballots may sit
just below c.

**Route (2) is true: the optimistic lock persists and carries the head.**
1. *The lock is written and kept.* `optimistic` pushes `⟨c, m+1, fast, e⟩ :: live` (`AC.lean:236-243`)
   with e = `fastExpiry` ≥ m+1. Later AC calls of y through k do one of three things:
   - `regular`: `f ++ z ++ live`;
   - `optimistic`: `_ :: live`;
   - `tryHead`: after the deadline it returns its input; before the deadline it applies
     `unlock` with batch m, which leaves a slot-(m+1) lock alone.
   None drops the lock, and `live` only clips its target to the deepest domain node ⪯ c. A
   restart is excluded at ready cuts after the update tick (`no_restart_after_update`,
   ReadMajority). §41b's same-event clip also only clips by domain.
2. *Its clipped target is ⪰ x* if x is in y's domain at k. Then x is a domain node ⪯ c, the
   domain nodes ⪯ c form a chain, and `live` takes the deepest. The lock is live at k: slot
   m+1 ≤ e. If c's root has left the tree, F has passed it on c's line (event safety), and the
   first disjunct of `ReadHeadCover` holds.
3. *The anchor at k is ⪰ x.* `anchor_comparable_atCut_raw` (x below the event c) makes the anchor
   comparable with x. `extends_anchor_of_comparable` (Batch/Locks), with the live lock of step 2
   at or above x, gives x ⪯ anchor.
4. *The head is ⪰ the anchor:* `outputHead_extends_anchor` (Batch/Output). So x ⪯ `headReadAtCut r y k`.

**Premises used.** The only non-local premise is that x is in y's walk domain at k: `AC.domain …
Φ.tree x` in the read frame. This is exactly F2's `hterm`. FULL readiness persists, because x ⪯
the head at i makes the sample held at i, and no restart follows. So the premise reduces to FG
viability of x's line not shrinking between i and k, both inside the slot-m update window. The
lock route needs no `hheads`, no `read_majority` and no `walkSpan_domain`. It works for any cut
k after i at which the lock is still live, so for any k before slot e+1, not only in slot m+1.

**Suggestion for F2.** For the optimistic-record case, prove `ReadHeadCover` by steps 1–4. Keep
`headRead_extends_of_update_window` for the regular-record case. There a regular record has a
committee majority, not ¾ of one view; §41 shows the same caveat for `hheads`.

### §43: ReadHeadCover for a non-pending record c = ⟨X,st⟩ (OH, F2) — TRUE (argued); §43a and §43b

Context: work/epbs-m4-h-readext b31493bfa4, `SleepyRows/ReadDomainInput.lean` (`ReadDomainAt`,
`ReadDomainAlong`). Setting: SleepyRun, `ACServiceBefore`, AnchoredFrames, event safety. y's read
at i is x = c = ⟨X,st⟩ with st ∈ {FULL, EMPTY}, and k > i. Write h = h(X) for X's FG height in
y's store at k.

**Honest FG rows stay on c's line.** c's line is X's ancestors together with the st-side
descendants of X.
- An honest row's source R is the reader's AC report. By `SourceProvenance` it is genesis, below
  the signer's F, or ⪯ an earlier honest confirmation x′.
- By event safety x′ is comparable with c. By AnchoredFrames, F is anchored, so ⪯ an event and
  hence on c's line.
- So R is on c's line, and each row's entry (target or timeout) is an entry of R's chain, also on
  c's line.
- A justification or timeout quorum has q = ⌈2n/3⌉ > f signers, so at least one honest row
  (assumption: f < q; Sleepy bounds faults below the honest awake count).
- So a chain K enters height h′+1 only if K's entry at h′ lies on c's line.

**§43b / OH's case: ⟨X,st⟩ stays in y's domain at k — TRUE.** The domain needs X ∈ viableTree,
X ∈ viableHeads or a viable-tree child binding st, and for FULL `ReadyPayload X`.
- `ReadyPayload X`: it holds at i, because the head at i passes ⟨X,FULL⟩ and the domain checks
  it. Envelopes and observations are durable and survive restarts (`AC.lean:53`, `restart` keeps
  them). So it holds at k.
- X ∈ viableTree: AnchoredFrames with event safety, since ⟨X,PENDING⟩ ⪯ c is compatible with
  every event.
- Suppose X ∉ viableHeads at k (`IsViable`, `FG/Store/View.lean:19`). There are two cases.
  - (A) hmax = h+1, hj = h and J ⋠ X. The store's J is anchored (AnchoredFrames): ⟨J,PENDING⟩ ⪯ x′
    with x′ comparable with c. So J ⪯ X, which is excluded, or J is a strict descendant of X on
    the st side. Then J itself is viable (h(J) = hj = h, h+1 = hmax, J ⪯ J), so the st child
    above it is in the viable tree.
  - (B) hmax ≥ h+2. Take M with h(M) = hmax. M's chain enters heights above h+1, so its entry at
    some height ≥ h+1 is on c's line. Entries at heights ≥ h+1 are not ⪯ X (X has height h), so
    that entry is on the st side. So M ⪰ ⟨X,st⟩, M is a viable head, and X's st child is in the
    viable tree.
- In both cases ⟨X,st⟩ ∈ domain. The other-status-only situation would need an other-side block
  at height ≥ h+2, or a J on the other side. The first needs honest rows whose sources conflict
  with c; the second contradicts J's anchoring.
- With the domain kept, §42's lock route covers k wherever the lock is live. The anchor, via
  `anchor_comparable_atCut_raw` and `extends_anchor_of_comparable`, then `outputHead_extends_anchor`,
  gives c ⪯ head(k).

**§43a: selection before the sample, with the lock clipped before the sample arrives — TRUE in the
same slot.**
- *Sample before ts(m+1)+2Δ.* The sample is received by `onMessage (.observation)`, which runs
  `optimistic` at t < ts+2Δ. The ¾ actual set has only grown, and c is not vetoed (the clipped
  anchor ⟨X,PENDING⟩ is comparable with c). So the selection returns y′ ⪰ c: two ¾ sets share an
  honest signer. It pushes an unclipped lock. The pre-deadline `tryHead` clip goes to the deepest
  domain node ⪯ y′, which is ⪰ c because c is now in the domain. So the lock carries c, as in §42.
- *Sample at or after ts(m+1)+2Δ.* No later optimistic call happens in the slot, and the lock
  stays at ⟨X,PENDING⟩. Here i ≥ sample time ≥ ts+2Δ, so i and k both read with
  `latest = headView (m+1) ⊤`. This is the beacon and status vote set: `headWalk` passes
  `beaconVotes` to `chooseStatus` as `votes`.
  - Every honest slot-(m+1) ballot is held by ts+2Δ (service). Later ballots are faulty: new
    signers or equivocators, and an equivocator gets wildcard credit on both sides.
  - With committee c₀, f ≥ ¾c₀ (the actual set at selection) and e ≤ c₀/4 + F, where F is the
    faulty seats. Sleepy's committee clause (`committee_bound_capped`) gives F < c₀/2, so e < f
    at every cut ≥ ts+2Δ.
  - So the status at X is FULL at k: a fresh split with e < f, or an older split with 2f >
    participants and e ≤ f.
  - At each ancestor, the child toward X has score ≥ ¾c₀ > ½, so it passes the gate. Any rival
    child has score ≤ c₀/4 + F < ¾c₀.
  - The anchor is comparable with c and, being a lock target, never on the other side. So the walk
    from the anchor reaches ⟨X,FULL⟩, given the domain on the path (§43b and `walkSpan_domain`).
  - So c ⪯ head(k).
- Honest late-sample voters showing ⟨X,EMPTY⟩ do not matter. They are counted in e, and the bound
  above already includes them.
- *Later slots:* if the lock was clipped and never re-pushed (the case above), slot m+2 has new
  ballots. That is the cross-slot ReadHeadCover, outside this question. The regular of slot m+1
  at ts(m+2)+2Δ installs a fast lock on c only if 2·score ≥ c₀, which the ¾ set gives (all honest
  slot-(m+1) ballots held, f ≥ ¾c₀). Before that, slot-(m+2) walks read slot-(m+1) views, where
  the same counting applies.

**Effect on frozen statements.** Neither §43a nor §43b breaks the `Extension` field of
`SleepyLayer1`. Both are argued, not mechanised. The lemmas used are `SourceProvenance` and
`EventSafety` (Layer1 fields, used as lemmas), AnchoredFrames (F and J anchoring, the viable tree),
`committee_bound_capped`, `anchor_comparable_atCut_raw`, `extends_anchor_of_comparable`,
`outputHead_extends_anchor` and `walkSpan_domain`. Suggested input: replace `ReadDomainAt` and
`ReadDomainAlong` for non-pending reads with the lemma "X's st child is in the viable tree when
X is not a viable head", proved by (A)/(B) from honest-row provenance.

### §44: SC2's `SlotStartAttestLocks` (c8f32f4230, Compat/WriteBlockInputs) — TRUE at t = ts(s); the definition has no upper bound on t

Let s = C.slot.

**At the tick at ts(s): true, with a sharper bound than SC2's.**
- Attestations need a public time (`Family.act .attest`, `IsPublic`), so before the HEAD deadline
  the only releasing tick at t ≥ ts(s) is t = ts(s) itself.
- `pre` = [tick, propose s (if w proposes), receive ts, release]. `AC.tick` at ts does nothing
  (neither +Δ nor +2Δ). `receive ts` processes an empty inbox: every earlier delivery already ran
  its own `receive`, and deliveries at ts follow all ticks (`Event.phase`).
- w's pool holds **no** slot-s ballot from anyone else, faulty ones included. Before ts,
  `futureSlot` drops slot-s ballots on receipt without queuing them (it is checked before
  `missingDependency`), and `Pool.receive` also needs v.slot ≤ slot t. A restart at ts clears
  `heads`. So the bound is 1, not f+1.
- The only call that can cast or select at the tick is w's own proposal: `recordOwn` → `onBlock`
  → `optimistic` then `tryHead`. `tryHead` can emit w's own ⟨C_w,PENDING⟩ (C_w is current-slot and
  ready), and the next `optimistic` sees one actual signer.
- An optimistic slot-s lock needs 3c ≤ 4·1, so c = 1. With c = 1 the seat is w, the ballot is w's
  own (`honestEmitsOnce`), and the lock target is ⪯ that ballot's target, which is C. Older locks
  have slot < s (`tickPre_lock_slot'`).

**What breaks: the bound lives only in the doc comment.** `SlotStartAttestLocks` quantifies over
every releasing tick j < k with t ≥ ts(s), and `writeBlock_lineTargets` only bounds k by
`cutTime k ≤ z`.
- For a k past ts(s)+Δ, the ticks at ts(s+1), ts(s+2), … are included.
- There, slot-s optimistic or regular fast locks exist, and SC2's argument says nothing about them.
- Their comparability with C needs every honest slot-s ballot on C's line (a HeadsTargetProposal-
  type premise). That is false without one (§41, pre-(3′)).
- Fix: add `t < 4Δ·s + Δ` (equivalently t = ts(s)) to the definition, or prove at the call site
  that `cutTime k ≤ ts(s)`. Then SC2's argument, with the bound above, proves it.

### §45: D1's seedless, drainless bootstrap of `HeadsTargetProposal` for the first honest proposal — FALSE (argued run); fixed by a k-slot margin after GST (conjectured)

Setting: HealthyRun after g, NetService, CatchRun, FrameWindow from ts s₀ with
max g 0 + 4Δ ≤ ts s₀ (so g ≤ ts(s₀−1)), and prog. Q is the first honest proposal in the window.

**`seed` is false without prog (confirmed).** HealthyRun bounds faults and delays, not proposer
honesty. `SelValid` fixes only the committee shape. So all proposers of [s₀, s₀+k] can be faulty
and silent, and no honest L with s₀ ≤ L.slot ≤ B.slot − k exists.

**The run: a pre-GST minority fast lock that is still live at Q's slot.** n = c = 10, all seats on
every committee, honest h1–h7, faulty f1–f3, g = ts(s₀−1), Q.slot = s₀. Z is an old block. Y is a
faulty slot-(s₀−2) child of Z that carries no new FG rows, so h(Y) = h(Z) = hmax, and Z and Y are
both viable heads. This holds through the window (FrameWindow pins hmax and J).
1. **Slot s₀−2 (early cut ts(s₀−2)+2Δ before g).** h1, h2, h3 vote ⟨Y,·⟩. Delivery before GST is
   arbitrary, so they see Y and the others do not in time. f1–f3 send single ballots on Y. The
   adversary delivers these 6 ballots to h1–h3 before the early cut and to h4–h7 only after it.
2. **Regular of slot s₀−2 at ts(s₀−1)+2Δ ≥ g.** All 10 slot-(s₀−2) ballots are held by then
   (relay by g+Δ), so participants = 10. At h1–h3 the early score of Y is 6 and 10 < 12, so they
   record Y. 10 ≤ 2·6, so they install the fast lock ⟨Y, s₀−2, fast, e⟩. With no older fast lock,
   e = min(s₀−2+k, s₀−2+c_FG) ≥ s₀, since k ≥ 2 and fgSlots ≥ 2 (`fastExpiry`, `AC.lean:225-227`).
   At h4–h7 the early score of Y is ≤ 3. They record and lock Z-line nodes only, which is
   comparable.
3. **Slot s₀−1 (faulty proposer, silent).** h4–h7: the anchor is on Z, Z is a viable head, Y's
   score is below a majority, so the gate blocks the descent. They vote on Z, comparable with Y.
   h1–h3 vote Y (anchor Y). f1–f3 vote Y once each. No slot-(s₀−1) ballot conflicts with Y.
4. **Slot s₀, honest proposer p ∈ {h4..h7}.** p's walk is anchored at Z with ⊤ slot-(s₀−1)
   votes: Y has 6 of 10, which passes the gate (10 < 12), so p descends to Y. **Adjust the votes**
   so that p does not descend: f1–f3 vote Z in slot s₀−1, Y's score is 3, the gate blocks, and
   p's head is Z. Q is a child of Z, a sibling of Y.
5. **h1–h3 at Q's slot.** Their live lock is still ⟨Y,…⟩: expiry ≥ s₀, and Y is a viable head, so
   it is in the domain. `unlock` (batch s₀−1, lock slot s₀−2 < s₀−1) counts slot-(s₀−1)
   participants conflicting with Y. That is 0 (Z ⪯ Y; no equivocators), so the lock is kept. The
   anchor is Y, the walk cannot reach Q (Q ⋡ Y), and the deadline HEAD targets the Y line.
   **Three honest slot-s₀ HEADs do not target ⟨Q,PENDING⟩.**

The risk D1 named is real, and fast-quorum intersection does not save it. The lock's quorum is 6
of 10 by *early* support before GST. That intersects no honest view after GST, because the
support cut predates GST.

**Why it cannot last (bounds the attack).**
- The last slot whose early support can be manipulated is s₀−2: from s₀−1 on, the early cut is ≥
  g+2Δ.
- So the pre-window fast and slow locks have slot ≤ s₀−2 and expiry ≤ s₀−2+k.
- Renewing a minority branch after GST needs a regular score ≥ 6 = c/2+1 on it. Every early
  supporter is relayed to every honest node before `freeze` of the next slot, so the neutral
  walkers then pass the majority gate and join it. So no minority lock is renewed without
  convergence.

**Smallest fix (premise).** Q.slot ≥ s₀ + k − 1, so every lock of slot ≤ s₀−2 has expired at Q's
casts (expiry ≤ s₀−2+k < Q.slot). Equivalently, start the window k slots later after GST:
max g 0 + 4Δ(k+1) ≤ ts s₀.
- Not proved: that all in-window honest locks are then on the line of p's anchor.
  - Same-slot regular fast locks after GST cannot conflict: H₁ + H₂ ≤ h < c.
  - Cross-slot agreement without honest proposals is plausible by the renewal argument above, but
    unchecked.
- The alternative premise is the existing warm seed (an honest L with HeadsTargetProposal, k
  slots earlier), which prog supplies only if the window is ≥ k + X slots.

**§45 follow-up (D1).** D1 now proposes stock's form: `HeadsTargetProposal` for every honest warm Q
in the FrameWindow, with s₀ + 2k ≤ Q.slot (stock `honest_vote_heads_eq_at`). The §45 lock (slot
≤ s₀−1) is dead by then. For the open in-window cross-slot case, the prior is §39/§39b: the
run there has s₀ + 2k = b with every proposer in [s₀, b) faulty, and it refutes the old Spec only
through the parent waiver. §39a shows (3′) removes that mechanism. A recheck of §39b's
3/2/2-steered no-seed regime under (3′), against Q at s₀ + 2k, is the natural next attack.

### §45b: warm-margin seedless `HeadsTargetProposal` (FrameWindow(ts s₀, ts Q+Δ), max g 0 + 4Δ ≤ ts s₀, s₀+2k ≤ Q.slot) — FALSE on main's Spec (§39); TRUE under (3′) (argued)

**On origin/main (b0e2ee7ec4, parent waiver still in `olderStatus`): false.**
- The §39/§39b run has exactly these premises: b = s₀+2k, every proposer in [s₀, b) faulty, and
  the FrameWindow through ts(b+3)+2Δ.
- Under it, every honest slot-b caster except B's proposer targets ⟨X,FULL⟩, not ⟨B,PENDING⟩.
- The ePBS FULL/EMPTY split D1 asked about is exactly the mechanism: a readiness lag plus the
  waiver at a non-viable parent.

**Under (3′) sole-FULL (3d489fb1ec): true, argued.**

*Lemma (visible majority).* Let a post-GST honest lock y have support set A:
- a regular fast lock: A is the early single-ballot supporters at the writer n, with c ≤ 2|A|;
- an optimistic lock: A is the ¾c actual set;
- a slow lock: y ⪯ the confirmation x, and A is x's supporters, with |A| > P_n/2.

Then at every honest node o's frozen view for the next slot:
- P_o ⊆ P_n. Anything o holds before freeze is relayed to n before n's regular.
- Every A-ballot is held and resolved at o, by relay of the ballot, block and envelope before
  freeze. So score_o(y) ≥ |A|, with wildcard credit.
- No A-signer equivocates at o, since n would then hold both ballots.

So P_o < 2·score_o:
- the majority gate passes at y's line;
- y's child beats every sibling (≤ P_o − |A| < |A|);
- the status choice agrees under (3′), since f_o ≥ |A| > P_o/2 and e_o ≤ P_o − |A| < f_o. In the
  tie case f = e = c/2 there is no confirmation, so there is no FULL lock;
- FULL readiness holds: A contains an honest voter (|A| > F), so ServiceR gives o the sample
  before ts(σ)+3Δ.

*Clipping.* A conflicting older lock y″ at o, of slot < s−1, is clipped by `unlock` when
2·conflicts ≥ c. A-ballots and equivocators conflict with y″, and c ≤ 2|A| for fast locks. So o's
walk anchors below the fork and enters y's line.

*Persistence.* Once every honest walker votes on y's line, the next frozen view has ≥ h > P/2 on
it, so they stay.

*Assembly at Q.* Every lock live at Q's casts has slot ≥ Q.slot − k ≥ s₀+k (fast expiry ≤ slot+k,
slow = slot+k). The last manipulable slot is s₀−2, so every pre-GST lock is dead before s₀+k.
- Two live post-GST locks are comparable, because an honest A-voter of the later one already
  votes on the earlier one's line.
- p's ⊤ view of slot Q−1 has every honest ballot on the deepest lock line, so p's head extends
  every honest live lock.
- Casters have the same counts as p at the deadline (§41c, item 1). Their anchors are ⪯ p's line,
  so the walk reaches Q, the current-slot child.
- Slow locks with |A| < c/2 (faulty seats abstaining) are not clipped. They need no clipping: by
  persistence, their line is a prefix of every honest vote.

**Not checked.** Viability and domain agreement between p and the casters. This is
FrameWindow's role in stock (extra old blocks, §11; Q a viable head). It is assumed as in stock.

**Decision for the manager.** The stock form holds only once (3′) lands. On the current main it is
refuted by §39.

### §45c: R's objection to §45b's visible-majority lemma — the strict half sits at the confirmation x, and f ⪯ x; repaired

**The direction.** In `regular` (origin/main 34b894c1f, `Spec/AC.lean`), the fast target is
`f := deepest y, path y ∧ c ≤ 2·score(Extends Φ y)`, where `path y` includes `Extends Φ y x`. Here
`Extends Φ ancestor tip` (`ForkChoice.lean:27`), so y ⪯ x. The fast and slow targets are
**ancestors** of the confirmation x = `getConfirmation`, never descendants. R's example (f strictly
below a descendant of x, with 2 of 4) cannot occur. Ancestors only gain score (every ballot
extending x extends y), so score(f) ≥ score(x).

**Repaired lemma.** For a regular lock (fast f or slow z) written by n from slot-σ ballots, take two
early single-ballot supporter sets at n:
- A_x, for x, with P_n < 2|A_x|. This is strict, from `getConfirmation`.
- A_f ⊇ A_x, for f, with c ≤ 2|A_f|. This is non-strict, from the f test, and fast only.

At an honest node o's frozen view for slot σ+1, P_o ⊆ P_n, every A_x- and A_f-ballot is held and
resolved, and none of their signers equivocates (§45b). So:
- **Gate and status, from x:** score_o(y) ≥ |A_x| > P_n/2 ≥ P_o/2 for every y ⪯ x, f included. The
  walk passes the majority gate along the whole path to x, and the (3′) status choices on it agree
  (f_o ≥ |A_x| > P_o/2, e_o ≤ P_o − |A_x| < f_o). Walkers enter x's line, hence pass the lock target
  f ⪯ x. The non-strict 4 ≤ 4 at f is never used for convergence.
- **Clipping, from f:** an older lock y″ conflicting with f is conflicted by every A_f-ballot, and
  equivocators count as conflicts. So 2·conflicts_o ≥ 2|A_f| ≥ c and `unlock` drops it below the
  fork. This needs only the non-strict half, which is what the f test gives.
- **Optimistic locks:** ¾c actual gives 2·(¾c) > c ≥ P, which is strict by itself. **Slow locks:**
  z ⪯ x, so the strict half at x covers them. When no fast lock is written they need no clipping
  (§45b persistence).

**What R needs to transport.** Besides `c ≤ 2·score(f)` (`first_transfer_cover_of_service`), also
the confirmation's own strict condition `P < 2·score(x)` at the same regular call, with `f ⪯ x`.
Both are facts of the logged regular tally (`getConfirmation q.frame q.slot q.heads = some x`; the
f path). With that, §45b's assembly is unchanged. Verdict: the warm form holds under (3′) (argued),
and (3′) is now on main.

**§45c withdrawn.** R corrected its objection: `regular_score_cover_at_any` gives the strict majority at
f, so §45b's numeric step stands.

**§45d: can a pre-window anchor compete at a warm cast (Q.slot ≥ s₀+2k)? No, not directly.**
- `anchor` is the deepest `live` lock target, or ⟨F,PENDING⟩. `live` requires `slot t ≤ expiry`.
- Fast expiry ≤ slot + k (`fastExpiry` is a min with s+k, renewals included). Slow expiry is
  slot + k. Locks survive restarts but do not extend.
- So a lock of slot ≤ s₀+k−1 is dead at Q's casts. A pre-window lock (slot < s₀) has been dead
  since slot s₀+k−1 at the latest.
- The only non-lock anchor is ⟨F,PENDING⟩, which is below every frame node.
- A pre-window anchor can act only indirectly, through the honest ballots it steered while live,
  up to slot s₀+k−1. Those ballots feed in-window locks only via supporter sets A. By §45b, A is
  visible to every honest node, so it forces convergence rather than a competing anchor.
- What remains is R's geometry and domain point: viability and domain agreement under
  FrameWindow, which §45b assumes as stock does.

### §45e: lane A's `WarmAnchor r s₀ N` — FALSE as stated; only a vacuous variant holds, and none is needed

**(1) False.** Take every proposer in [s₀, s₀+k] faulty and silent. Healthy allows this (§45). Then
no block of those slots exists, so no X ∈ HonestBlocks has s₀ ≤ X.slot ≤ s₀+k. Note that
`HonestBlocks` means honestly *held*, not honestly proposed. With silent proposers no such block
exists at all. FrameWindow and (3′) do not change this.

**(2) Variants.**
- *Drop s₀ ≤ X.slot.* The HEAD conjunct must also be limited to window HEADs, since pre-window
  HEADs in [X.slot, s₀) are pre-GST and arbitrary. Then X := the window's finalized block
  (FrameWindow pins it) satisfies it, but the statement only says "F ⪯ frames, and HEADs lie in
  frames", which is vacuous.
- *Any lower slot bound on X* (a recent common beacon by s₀+k): false. §39b's steering is a split
  of beacon views among branches without a majority (faulty ballots timed at the freeze boundary).
  (3′) does not touch it, because (3′) changes only the older FULL waiver. With silent proposers it
  keeps honest votes split 3/2/2 above a meet Φ₀ with Φ₀.slot < s₀. So the deepest common prefix
  of the window HEADs can be pre-window. §45b's convergence starts only when some lock with a
  support set forms, and in a no-majority split none forms above the meet.
- *No seed is needed.* Under (3′), §45b gives `HeadsTargetProposal r Q` directly for every honest Q
  with s₀+2k ≤ Q.slot. The split above is harmless there: the merged view at Q's casts equals the
  proposer's declared view (§41c), and stale locks are dead (§45d). Recommendation: delete the seed
  and state the warm form, rather than replacing the seed with WarmAnchor.

**§45e addendum: R's clipping gap; convergence survives by window overlap, with no clipping
needed (argued).** R is right that `unlock` need not clip an older lock against a slow
or confirmation-only majority with 2|A| < c, for example c = 5, P = 3, |A| = 2. R also confirms
the silent-proposer obstruction to WarmAnchor. The warm form still holds by R's route, the saved
rows.
- *Same-slot confirmations of honest nodes are comparable after GST.* Take writers o and w of slot
  σ with single supporter sets A_o and A_w. Every early ballot is relayed before the other's
  regular, so P_o and P_w both contain A_o ∪ A_w. Then |A_o| > P_o/2 and |A_w| > P_w/2 cannot both
  hold for disjoint (conflicting) sets.
  - An optimistic ¾ set meets a strict regular set in a signer that is single at the writer (¾c +
    P/2 > c, since P > c/2). That signer's ballot is the one the selector held, so the two are
    comparable.
- *Every lock carries a confirmation of each slot in a k-window.*
  - Fast and slow regular targets are ⪯ the confirmation of their own slot σ.
  - A slow target is also ⪯ the saved confirmations of slots (σ−k, σ).
  - An optimistic lock is ⪯ its ¾ selection of slot σ.
- *Two honest locks live at the same slot s are comparable.* Both have slot in [s−k, s−1]. Each
  lock comes with a confirmation (a node it lies below) of some common slot in [s−k, s−1]:
  - for a slow lock, any slot in its window (σ−k, σ];
  - for a fast or optimistic lock, its own slot.
  When at least one of the two is slow, its window contains the other's slot. Two fast or
  optimistic locks of different slots need the support-visibility step of §45b instead: the
  later writer's supporters are on the earlier line.
  So the two locks lie below comparable nodes, and they are comparable.
  - For locks live at Q (slot ≥ Q−k ≥ s₀+k), the windows lie in slots ≥ s₀+1. The early cuts there
    are after g+2Δ, so the visibility facts apply.
- *Assembly.* The live locks at Q form a chain, with deepest element z* ⪯ x* (slot σ* ∈ [Q−k, Q−1],
  strict majority).
  - Every honest anchor is ⪯ z* on the chain. At slot σ*+1 every walker passes the gates to x*.
  - By persistence (h > P/2), every honest slot-(Q−1) ballot extends z*.
  - So p's head is ⪰ z*, and the casters, anchored ⪯ z*, reach Q with p's counts (§41c).
- No unclipped older lock can conflict, because conflict is excluded by window overlap, not by
  `unlock`. This is `firstSuccessor_olderCastLocks_comparable`'s shape. No run found.

### §47: `hFB` (the proposer call floor below every honest HEAD target of the previous slot, warm slot) — TRUE (argued); the fallback-floor worry is moot

**Honest HEAD targets are walk heads, never fallbacks.** `tryHead` retreats (`if ready H then H
else deepest ready ancestor, getD ⟨Φ.F,PENDING⟩`) only when some FULL edge ⟨C,FULL⟩ ⪯ H is
unsampled before the deadline. Every such edge in a node's frame is sampled:
- A block binding FULL at C is admitted only with `ReadyPayload C` (`missingDependency`, as in
  §40).
- A terminal ⟨B,FULL⟩ is in the walk domain only with `ReadyPayload B`.
- The tryHead `observed` set (u < deadline) equals `sampled` at the deadline tick, since
  deliveries at that time come after ticks, and observations are durable.

So `ready H` always holds at an honest cast, the target is `present H`, and R's case (F ⪯ the
viable descendant W, but the target is a fallback floor) never arises. `present` changes only the
status, and hFB is beacon ancestry (`Anc F D` for D with D.root = target root).

**F_p ⪯ walk heads of slot Q−1.** Let F_p be the proposer's pre-call floor at ts(Q), and H the head
of an honest caster v at ts(Q−1)+Δ, with H ⪰ F_v.
- F-values of honest stores are on one chain. So F_p ⪯ F_v (done), or F_v ≺ F_p.
- *No fresh justification inside the window.* FrameWindow fixes hmax = M, top and J.
  - A new justification at height M−1 changes top or J, which is forbidden.
  - An entry E at height ≤ M−2 is non-viable, and so are its M−2 descendants, unless some
    descendant has height ≥ M−1. That needs rows justifying or timing out E, signed by honest
    sources ⪰ E, which must lie in the domain (viable tree). This is circular, so the first honest
    rows on E predate the window.
  - Hence finalizing in the window is possible only for an already justified pair: J at top, or
    a pre-window pending pair.
- *The finalizing signers' sources.* `toFG`'s source is ⪯ a live fast-lock target of slot ≥
  slot(t)−2. Fin rows for F_p signed at t₂ < ts(Q) come from ≥ q−f honest sources ⪰ F_p. So
  honest fast locks ⪰ F_p of slot ≥ Q−3 exist, and their expiry is ≥ slot+2 ≥ Q−1.
- By §45b/§45e, live honest locks form a chain, and every honest slot-(Q−1) ballot extends its
  deepest element. So H ⪰ F_p when F_p was finalized by rows signed after Q−1−k. If its rows are
  older, they are pre-window, processed by every honest node within ΔFG (`signedRow`), and so
  F_v ⪰ F_p.
- Assumed: honest F-chain agreement, `signedRow` and block service, and ΔFG small against the
  2k-slot margin.

**Consequence for the uses.** OlderFastStatusWindow, DeadlinePrefixWindow, WindowConfDomain and
NextSlotWindow can keep hFB as stated. The weaker F ⪯ W is not needed. The fallback-free fact
("honest HEAD targets are presented walk heads") is the reusable lemma.

### §46: OW's `WarmHeldWitness`, terminal same-root case — TRUE for honest counted ballots (argued); false if the counted ballot may be faulty

Take the counted ballot b of the receiving cast c, with target L.target = ⟨P,st⟩, st ≠ PENDING.
b is in c's frozen view, so it has slot c.slot−1.

**If b is honest,** b = present H with H = ⟨P,st⟩ (§47: no fallback). A non-pending status at a
non-origin split is `chooseStatus`'s choice, which is in the walk domain at the voter. So either:
- P is a viable head at the voter. Take W := P. `lineHeight_of_viable` applies, since the voter's
  call (slot ≥ L.slot ≥ s₀+k) is in the window, and W.root = L.target.root. Or:
- a child binding st is in the viable tree. Take W := a viable descendant through it.
  `lineHeight_of_viable` applies again, and RunExtends ⟨P,st⟩ ⟨W,PENDING⟩.
- Held before the freeze: the voter holds W at its cast (≤ ts(c.slot−1)+Δ). Block service relays
  it to c's receiver before ts(c.slot−1)+2Δ < freeze(c.slot). The receiver's F ⪯ W by §47, since
  F ⪯ the target ⪯ W.
- W.slot ≤ c.slot−1, because W was held at the voter's cast and future-slot items are not
  admitted.
- This covers c.slot = L.slot+1 unchanged.
- A presented ⟨P,EMPTY⟩ from a PENDING head occurs only at an origin split (slot ≤ P.slot), which
  `present` keeps PENDING. So it is not a non-PENDING terminal.

**If b may be faulty:** false. A faulty ballot on ⟨P,st⟩ with P of height ≤ M−2 and no viable st
child is counted once P is held. Then no window-height W exists on the st side, and P fails
LineHeight. Fix: OW should take b from an honest emitted ballot (`EmittedAt`), which is
how the warm cast transport counts it (honest supporters).

**I3, `StatusFinalCase` at floor s₀+k: the same argument, TRUE (argued).** Suppose the receiver's F
is a strict descendant of P. L's honest supporters' ballots extend ⟨P,st⟩ and lie in frames ⪰
their F, and F agrees across honest nodes or is carried by §47's finalizing locks. So F and ⟨P,st⟩
are both ⪯ an honest ballot target. They are comparable, and F ≻ P, so F ⪰ ⟨P,st⟩: the strict
F-descendant binds L's status.

**Sanity check of X1 and X2 (artifact rev 7): both true as stated (argued, under (3′)).**
- **X1.** At a cast of slot σ′ > l.slot ≥ s₀+k, live locks have slot ≥ σ′−k ≥ s₀+1. The pairwise
  window-overlap slot is the earlier lock's own slot, which is ≥ s₀+1, after GST (§45e). So the
  chain argument applies. l's support is visible at the next freeze, walkers enter and stay
  (§45b), the (3′) status choices agree, and targets are walk heads (§47). So every honest
  ballot is ⪰ l.target.
- **X2.** By X1, all honest slot-(Q−1) ballots extend l.target (l.slot < Q−1). In the proposer's
  ⊤ view, f ≥ h > P/2 on every node of that path, so its walk passes l.target, and Q, a child of
  the head, has ⟨Q,PENDING⟩ ⪰ l.target. The margin l.slot+2 ≤ Q.slot is needed because a slot-(Q−1)
  lock is written after the proposal.

**§46, OW's precise form: false for an arbitrary X3 witness, true for the refined witness, and
StatusPrior is not the issue.** Claim: for any W with LineHeight, held before the freeze, W.slot <
c.slot and Anc P W, either W = P or RunExtends L.target ⟨W,PENDING⟩.
- *Breaking run (a sibling).* P is honest, with h(P) ≥ M−1 (if top and h = M−1, then J ⪯ P),
  L = ⟨P,FULL⟩, and the honest counted ballot a = ⟨P,FULL⟩.
  - A faulty proposer of slot P.slot+1 releases E, binding EMPTY at P and carrying no rows. So
    h(E) = h(P), and E is delivered to every honest node before freeze(c.slot).
  - Heights agree across stores, so LineHeight E ⟺ LineHeight P, which holds.
  - E.slot ≤ c.slot−1, Anc P E, and E ≠ P. But ⟨P,FULL⟩ ⋠ ⟨E,PENDING⟩.
  - Nothing in the hypotheses (BallotAbove, the emitted tally) refers to W's status edge, so
    StatusPrior-type premises about the receiver's status would not exclude E either.
- *What is true.* The existential with the witness chosen from a's own walk domain (§46 above),
  with no StatusPrior: a = present H with H = ⟨P,st⟩ in the voter's domain. So W := P (P a viable
  head) or W := a viable descendant through the st-binding child. Both satisfy LineHeight, the
  hold and the slot bound, and W = P ∨ ⟨P,st⟩ ⪯ ⟨W,PENDING⟩.
- *Fix.* R's X3 should return that refined W (it has the counted honest ballot, so the domain
  witness is available), rather than OW deriving the refinement from an arbitrary W.

### §48: D1's H2 (strict hFB), Case B — yes, the sourcing lock can have slot Q−1; a lock-free route closes every case (argued)

**The gap is real.** `toFG`'s source is ⪯ a live fast lock of slot ≥ slot(t)−2. For fin rows signed
in slot Q−1 (t ∈ [ts(Q−1), ts Q)), that lock can be an *optimistic* slot-(Q−1) lock (selected
before ts(Q−1)+2Δ). `actual` counts equivocators, so 5 honest plus 3 equivocating faulty signers
reach ¾ of 10 at the honest J-side voters, while the faulty withhold their J-ballots from the
others. X1 then needs l.slot < Q−1, which fails. So §47's "live locks of slot ≥ Q−3, hence X1"
step is wrong for the slot-(Q−1) lock.

**Lock-free route.** Let F_p be finalized at the proposer, with finalized height h_F.
1. *G1.2 at the stores* (`finalized_anc_of_safe`, `ProtocolBlocks/Lemmas/Healing/FG/HeldSafety.lean:53`):
   F_p is a store ancestor of every held W, in any honest store, whose height exceeds h_F. Its
   premises are honest non-slashability (CleanRun, ¬Excuse) and faults < 2q−n.
2. *Every viable head at an honest window store is ⪰ F_p.* `IsViable` with hmax = M (FrameWindow)
   gives h(W) ≥ M−1.
   - If h(W) > h_F, use 1.
   - Otherwise h_F ≥ M−1. F_p is finalized, so it was justified, so hj ≥ M−1, so top holds,
     F_p = J, and a viable W at height M−1 has J ⪯ W.
3. *Honest walks end at viable heads.* `headWalk` stops only where no child is eligible. At a
   non-head node of the viable tree, some status is in the domain, and through that status a child
   in the viable tree binds. With the gate open (B ∉ viableHeads), that child is eligible.
   - A current-slot block in the viable tree has no descendants, so it is itself viable.
   - The restricted walk set S changes nothing: `viableTree S` still ends in viable heads.
4. *Honest HEAD targets are presented walk heads* (§47). `present` keeps the root, and hFB is
   beacon ancestry.

So F_p ⪯ D for every honest slot-(Q−1) target D, whether the finalization is recent or old and
whatever the sourcing lock's slot. Case A, Case B and the lock route are all unnecessary.

**D1's assumptions.**
- *Honest F-chain agreement:* derivable from the same G1.2 lemma (`finalized_anc_of_safe`,
  `F_anc_of_hmax_le_of_safe` at line 73, and `F_anc_of_hj_lt_of_safe` in `StoreCache.lean:35`). The
  route above does not need it.
- *ΔFG bound:* Healthy assumes ΔFG ≤ fgDelay·ΔAC with fgDelay = 4·fgSlots − 6
  (`Statements/Protocol.lean:24`; `Spec/Problem/Regimes.lean:88`, `System.Healthy`). That bounds
  ΔFG by fgSlots slots, not by k. Nothing relates it to k, so "ΔFG ≤ 2k slots" is not derivable as
  such. The route above does not need it.

### §49: an honest voter's deadline HEAD target block is viable in its own cast store — YES (argued); a caveat for OH's lemma

§48 step 3 needs one more case, the **anchor**. `walk` starts at `anchor U` with its status fixed,
but it descends only through `inDomain`, which uses the restricted set S.
- If the anchor's st-side viable descendants were all admitted after freeze(s) and are not
  ancestors of a current-slot block, the walk would stop at a non-viable ⟨B,st⟩.
- This cannot happen at an honest cast:
  - (i) Viability is constant inside the FrameWindow. With hmax, top and J fixed, `IsViable`
    reduces to h ≥ M−1 (¬top), or to h ≥ M ∨ (h = M−1 ∧ J ⪯ W) (top).
  - (ii) Every lock at the cast either was stored clipped by `live` at the previous regular
    (ts(s−1)+2Δ < freeze(s)), with its domain witnessed by blocks already held then, which are in
    S; or was pushed by a slot-s optimistic selection before the cast. A selection before the cast
    needs ≥ ¾c actual, so it has honest early ballots, which target a current-slot block D that is
    a viable head in S.
  - (iii) FULL steps pass the restricted conditions. The child binding FULL was admitted with
    `ReadyPayload` before the freeze, so `targetStamp ⟨B,FULL⟩ < freeze` and `freshFullReady` hold.
  - If `viableTree S = ∅` the walk is unrestricted.
- So the walk ends at a viable head (in S, or in Φ.tree). With §47 (no fallbacks), the target block
  is viable in the cast store, and H2 follows from `floor_anc_of_frameWindow`. No ΔFG bound is
  used, so §47′ is resolved.

### §50: is the walk end H's beacon always a viable head? — NO: the fresh-FULL gate case. Corrects §49 (iii)

**Run (argued).** Slot s, honest caster v, restricted walk (viableTree S ≠ ∅).
- B is of slot s−1 at height M−2, so B is not viable. Its parent P0 is not viable either, so the
  gate into B is open and B is the only child.
- The faulty slot-s proposer equivocates: C and C′ both bind FULL at B. C carries old pre-window
  rows that justify an older M−2 entry E ⪯ B, so h(C) = M−1 and C is viable. This needs ¬top, and
  hj moving to M−2 keeps top false.
- B's builder is faulty and releases the envelope only after freeze(s). So v's observation is
  after the freeze. v admits C only after its sample, but still before ts(s)+Δ.
- At v's deadline walk:
  - ⟨B,FULL⟩ is in `domain`: ReadyPayload holds, and C ∈ viableTree S because C is current-slot
    and viable. The targetStamp clause holds via the current-slot C.
  - But `freshFullReady` fails. B.slot+1 = s, `fullBound` is false because the second receipt
    cancels `uniqueProposal`, and the receipts came after the freeze.
  - ⟨B,EMPTY⟩ is not in the domain: B is not a viable head, and no child binds EMPTY.
  - So `chooseStatus` returns PENDING, the walk ends at H = ⟨B,PENDING⟩ with B not a viable head,
    and `present` emits ⟨B,EMPTY⟩.
- If every honest caster is in v's position, all 7 honest ballots are ⟨B,EMPTY⟩. The regular at
  ts(s+1)+2Δ confirms ⟨B,EMPTY⟩ (a Candidate, since B.slot < s) and writes the fast lock
  ⟨⟨B,EMPTY⟩, s, fast⟩. f needs no domain, so this is a WrittenAny lock with a non-PENDING target.

**Consequences.**
- OH's "beacon of H ∈ viableHeads" is false in this case, so §49's claim (iii) is wrong. The fresh
  gate passes only with `fullBound` (a unique current proposal) or receipts before the freeze.
- OW's (A) fails (B has height M−2, so no LineHeight), and so does (B): B has no EMPTY child at
  all. So **WarmHeldWitness's terminal case is false** for L = ⟨B,EMPTY⟩ produced by presentation.
  The only window-height block above B is C, on the FULL side.
- H2 (strict hFB) survives. F_p ⪯ C by §48 step 2, and C is fresh, so F_p ≠ C, hence F_p ⪯ B.
  OH's lemma should be stated as "the target's beacon is a viable head, or has a viable
  current-slot child in S" (the gate case). D1's assembly needs only F_p ⪯ beacon.
- *Repair options for OW.*
  - (a) Use `live`'s view: this lock is clipped to ⟨B,PENDING⟩ at the next store, and ⟨B,PENDING⟩ ⪯
    ⟨C,PENDING⟩ with C at window height. So state the witness for the *clipped* target, or exclude
    targets whose status came from `present` of a PENDING head.
  - (b) Add a premise excluding this case, such as an honest or unique proposal at the counted
    ballot's slot.
  - Decision for the manager and OW.

### §51: what the §50 run breaks upstream, and whether repair (a) suffices

The §50 run: slot s, every honest caster votes the presented ⟨B,EMPTY⟩, and the slot-s regular
confirms ⟨B,EMPTY⟩ and writes the fast lock on it. At slot s+1 the split at B is older (B.slot =
s−1). FULL is in every honest domain through the viable C, and the fresh gate no longer applies.
EMPTY is still not in the domain. So every honest slot-(s+1) ballot is ⪰ ⟨B,FULL⟩, on C's line,
and the slot-(s+1) regular confirms a node ⪰ ⟨B,FULL⟩.

**(1) Upstream.**
- **HeadsTargetProposal (warm form): not affected.** The raw lock ⟨B,EMPTY⟩ is clipped by `live` to
  ⟨B,PENDING⟩ at every read, so anchors stay ⪯ ⟨B,PENDING⟩. The proposer and all casters walk FULL
  at B, onto C's line, and casters reach Q.
- **X1 (raw target): false.** The slot-(s+1) honest ballots are on C's FULL side, and
  ⟨B,EMPTY⟩ ⋠ them.
- **X2 (raw target): false.** Every later honest Q extends ⟨B,FULL⟩, not ⟨B,EMPTY⟩.
- **I3 (raw target): false.** A later floor F ⪰ C has a FULL edge at B, not EMPTY. My §46 I3
  argument assumed the supporters' targets were in their domains, which presentation breaks.
- Every honest proposal extends the *clipped* target ⟨B,PENDING⟩, and X1, X2 and I3 hold for
  clipped targets.
- **Candidate: frozen `SleepyLayer1.EventSafety` is false.** It needs a separate check in the
  Sleepy setting, but nothing in the run needs FrameWindow or healing. `ConfirmedEvent` counts every
  regular result, so ⟨B,EMPTY⟩ (slot s) and the slot-(s+1) result ⪰ ⟨B,FULL⟩ are two honest
  confirmed events that are not `CompatibleNodes`. The run needs a non-viable B, a viable FULL
  child carrying rows, an equivocating proposer and a late envelope; Sleepy does not exclude any
  of these.
  - Ledger outputs are not affected: `refinedTip` at the writer is ⪯ the record ⟨B,EMPTY⟩ and ⪯
    the head on C's line, so it is ⟨B,PENDING⟩.

**(2) Is (a) enough?**
- (a), the live-clipped target ⟨B,PENDING⟩ ⪯ ⟨C,PENDING⟩, is sound for consumers that read locks
  through `live`: anchor, `toFG` source, walk start.
- It is not enough for raw consumers. `SourceLock`, `WrittenAny` and `ResetSources` read raw
  `node.ac.locks`, and the regular stores the raw f = ⟨B,EMPTY⟩ until the next store. `EventWithin`
  and `ConfirmedEvent` read the raw regular result. Each of these must be restated over effective
  (clipped) targets, or the case excluded.
- **Cleaner: a Spec fix at the source.** For example, `present` maps an older PENDING head to EMPTY
  only when ⟨B,EMPTY⟩ is in the walk domain, and otherwise casts ⟨B,PENDING⟩. Equivalently, the
  regular confirms only domain nodes. Then no honest ballot, confirmation or lock names a
  non-domain status, and the raw and clipped targets coincide.
  - This touches the trusted surface (Spec), so it is a decision for fradamt.
  - It also removes the EventSafety candidate. Check it against `present`'s rationale ("never
    cross an edge") before adopting it.

### §51b: OW's sharper questions on the §50 run

**(1) Stored raw.** `regular` stores `locks := f.toList ++ z.toList ++ live`, and the `path` for f
has no `domain` conjunct. So the writer stores ⟨⟨B,EMPTY⟩, s, fast⟩ raw at ts(s+1)+2Δ.
- Clipping happens only when `live` is evaluated:
  - at reads: `anchor`, `toFG`, `unlock` inside `walk`;
  - and permanently at the next *storing* call: an `optimistic` success (`_ :: live`), the next
    `regular` (`… ++ live`), or a `tryHead` that returns the walk's U (`unlock (live …)`), when it
    votes or off the committee.
- So raw cuts show ⟨B,EMPTY⟩ from the write until the writer's next storing call. That is at the
  latest its slot-(s+2) cast at ≤ ts(s+2)+Δ, about 3Δ. `SourceLock`, `WrittenAny` and
  `ResetSources` see it.

**(2) `StatusDomainInput` (StatusParts.lean:131) is FALSE in this run.**
- Take the first honest slot-(s+1) emission c, at ≤ ts(s+1)+Δ. It comes before the write, but
  the definition quantifies over every c with L.slot < c.slot.
- `BallotAbove` holds, since c is on C's line, above B. `StatusPrior` is vacuous for L, because no
  earlier honest ballot has slot > s. It holds for the other sources by the normal carry.
- But c's walk domain lacks ⟨B,EMPTY⟩: B is not a viable head (viability is constant in the
  window), and B has no EMPTY child. The same holds at every later cast.

**(3) Warm `HeadsTargetProposal` survives.**
- The effective (live) target ⟨B,PENDING⟩ is what anchors read.
- Every honest slot-(s+1) ballot, and so every later honest proposal, is ⪰ ⟨B,FULL⟩ ⪰ ⟨B,PENDING⟩.
- §45b's convergence runs on effective targets, so it is unchanged.
- *Attack checked and failed: a late viable EMPTY child E′.* E′ arrives after the slot-(s+1) casts
  and before freeze(s+2). Before the next store it makes ⟨B,EMPTY⟩ a domain node, so
  `live` would keep the raw target. But at every slot-(s+2) cast, `unlock` (batch s+1 > L.slot = s)
  counts all honest slot-(s+1) ballots, which are on the FULL side, as conflicts, and
  2·7 ≥ c (honest > c/2). So it clips L to ⟨B,PENDING⟩ before the anchor is taken, at casters and
  at the proposer alike.

**(4) Repair: carry the effective target; a "never binds" invariant is not cheaper.**
- The raw target never anchors an honest cast after its slot:
  - casts of slot s+1 precede the write;
  - from slot s+2 on, the raw lock is clipped by `live` (no EMPTY domain) or by `unlock`.
- But proving that in general needs the honest-ballot carry for the *effective* target (to get
  ≥ c/2 conflicting slot-(s+1) ballots), which is the same induction.
- Recommendation:
  - Define the effective target, `live` applied at the writing cut, which equals the raw target
    except in the presented-PENDING case.
  - State `StatusDomainInput`, `StatusPrior`, X1, X2, I3 and `WarmHeldWitness` over it,
    equivalently over locks whose target is in the writer's own domain at the write.
  - Raw-reading consumers (`SourceLock`, `ResetSources`, `EventWithin`) need the same treatment, or
    the Spec fix of §51 (`present` keeps PENDING when EMPTY is not in the domain), which makes raw
    = effective and also removes the EventSafety candidate.

### §52: the EventSafety candidate (§51) under Sleepy — NOT a counterexample (argued); the §50 mechanism needs B non-viable, which Sleepy excludes before any first violation

**What §50 needs.** At the slot-s deadline casts, ⟨B,EMPTY⟩ is not in the caster's domain. That
requires B ∉ viableHeads, with no EMPTY child, while C ⪰ ⟨B,FULL⟩ (slot s) is viable. Let h = h(B).

**Under Sleepy, B is a viable head at the slot-s casts, unless EventSafety has already failed
earlier.** Suppose every pair of honest events before the casts is compatible.
- *Honest rows lie on B's line.*
  - An honest FG row's source is genesis, below the signer's F, or ⪯ an earlier honest
    confirmation (`SourceProvenance`, a Layer1 field proved for CleanRun). F is anchored
    (AnchoredFrames).
  - Before slot s, B has no descendants, so every source is ⪯ B or comparable with an event ⪰ B.
  - Quorums need q = ⌈2n/3⌉ > f signers, so every justification or timeout quorum contains an
    honest row on B's line.
- *So hmax ≤ h+1.* Take a block M off B's line, forking at a block of height ≤ h.
  - Entering height h′+1 needs rows on M's chain entry at height h′.
  - Entries beyond the fork have no honest rows, so M's height is at most (shared entry
    height)+1 ≤ h+1.
  - B's own descendants have slot ≥ s and are single steps above B (C carries one advance), so
    their height is ≤ h+1.
- *B is viable.*
  - If hmax ≤ h, B is viable.
  - If hmax = h+1 and hj+1 < hmax, B is viable.
  - If hj = h, then J is an entry at height h, and J's pending node is anchored ⪯ an event
    (AnchoredFrames). That event is comparable with B, so J ⪯ B: J cannot be a strict descendant
    of B at B's own height. So B is viable.
- So ⟨B,EMPTY⟩ ∈ domain: B ∈ viableTree S (B is in S and is its own viable head) and B ∈
  viableHeads. Presentation never emits a non-domain EMPTY, and §50 cannot be the first violation.

**Concrete parameters.**
- n = c = 10, faulty f1–f3, Δ = 10, ts(s−1) = 0, freeze(s) = 30, envelope at 31, C and C′ at 40.
- No choice of these works: B's non-viability needs a K-justification (J off B's line,
  contradicting J's anchoring) or a branch at h+2 (which needs honest rows beyond the fork).
- In the healing setting (§50) it does work: rows from before GST carry no event constraint
  (§39b).

**The proposed `present` fix.** The change: an older PENDING head is exposed as EMPTY only when
⟨B,EMPTY⟩ ∈ the walk domain d, and otherwise cast as ⟨B,PENDING⟩.
- *It closes the gap.* No honest ballot names a non-domain status, so confirmations and raw locks
  equal their effective targets. That fixes X1, X2 and I3 (raw), `StatusDomainInput`, the raw
  consumers (`SourceLock`, `ResetSources`, `EventWithin`) and §50's healing-setting EventSafety
  instance.
- *"Never cross an edge" is preserved.* ⟨B,PENDING⟩ crosses no edge, and `headStamp` admits a
  PENDING target of an older slot.
- *Liveness is unaffected.*
  - The fix changes behaviour only when EMPTY is not viable at B.
  - There, the old ⟨B,EMPTY⟩ vote could never be followed: no viable EMPTY side.
  - Under (3′), a sole viable FULL is taken without votes, so a PENDING vote costs nothing at the
    next older split.
  - Honest-proposal slots (G3) cast current-slot origin votes, which are unchanged.
  - The only difference: such a vote supports neither status in `score`, but it is a participant.
    In a later split where EMPTY becomes viable, FULL needs 2f > P with this voter abstaining.
    That is no worse than the old vote, which counted for an EMPTY that was not viable.
- It is a trusted-surface Spec change, so it is fradamt's decision.

### §52b: SC2 — an equivocating slot-s proposer splits the honest early HEADs — RegularResultMajority is FALSE as stated; the lock survives

- *Run.* The faulty slot-s proposer releases C1 and C2, both children of P, binding the same
  status st. C1 reaches h1–h4 at ts(s) and C2 reaches h5–h7 at ts(s). Each honest node casts early
  on receipt, before the other proposal arrives, because a current-slot head is eligible at once.
  This holds post-GST and under DrainedAt.
- At the slot-s regular, the early supports are C1 = 4 and C2 = 3, and all 7 extend ⟨P,st⟩
  (⟨P,PENDING⟩ if the statuses differ). `getConfirmation` = ⟨P,st⟩, since 7 > P/2.
- `RegularMajority` requires early HEADs with `a.target = b` exactly. No honest ballot targets
  ⟨P,st⟩, so `RegularResultMajority` is false.
- The f test needs only `score(Extends Φ ⟨P,st⟩) ≥ c/2`, which is 7, so the fast lock ⟨P,st⟩ is still
  written. `WrittenSourceLock`'s conclusion holds.
- Fix: restate RegularMajority with "early ballots *extending* b" (`Extends Φ b a.target`) in place
  of `a.target = b`. `regularLock_of_majority` should go through, since score counts extensions.

**§51/§52 addendum (OW's two points).**
- *I3 with its `StatusPrior` premise is not refuted by the §51 run. Only the raw, unconditional
  form is.*
  - The floor case needs the receiver's F ⪰ C. Finalizing C needs honest rows from sources ⪰ C,
    after slot s. So every event j where F ⪰ C comes after the honest slot-(s+1) ballots that are
    above B and on C's FULL side.
  - Those ballots falsify `StatusPrior r Q z j` for L = ⟨B,EMPTY⟩. So conditional I3 holds
    vacuously at every such floor.
  - By contrast, `StatusDomainInput` stays false (§51b). At the *first* honest slot-(s+1) emission,
    `StatusPrior` is vacuous for L, and the domain lacks ⟨B,EMPTY⟩.
- *Raw = live at later cuts is not needed under the `present` guard.*
  - The consumers (SourceLock, WrittenAny, ResetSources, the X1/X2/I3 users) use extension and
    comparability facts about raw targets, never raw = live itself.
  - Under the guard every honest ballot target is a node in its caster's domain. Ancestors of a
    domain node along its path are domain nodes in the same store: the path child is in the
    viable tree, and FULL readiness follows from admission.
  - So a regular f or z is ⪯ honest ballot targets, and §45b's visibility, persistence and window
    overlap give X1/X2/I3 for the *raw* target directly.
  - Expiry is harmless: persistence keeps the honest votes on the line whether or not the lock is
    live.
  - A missing root means F has passed the target on its line, which is the existing "target below
    F (carried)" split.
  - So state the exports over raw targets with the guard, rather than proving raw = live.

### §53: does any FROZEN statement fail without the `present` guard? — None found (argued); the guard is a proof-economy change

Scope: the frozen statements on work/epbs-m4-base, Milestones/Statements/{Healing, ReadPoint,
Sleepy, Batch, Correct, Agree, Economics, Service}.lean.
- Origin/main carries only Agree, Batch, Correct and Economics for ePBS. The healing, read-point
  and Sleepy statements live on the M4 base.

**Why the §50 run does not touch them.**
- Read-based statements quantify over `confirmedReadAtCut` / `confirmedRead` (`refinedTip`),
  `OnChain` and `chain`. These are: HealthyReadPoint.healed/proposal/finalized
  (Healing.lean:103-133), LocalReadPoint and OutageReadPoint (ReadPoint.lean), the Batch rows, and
  the Correct laws.
  - `refinedTip` is ⪯ the record *and* ⪯ `outputHead`. `outputHead` is a raw walk over `domain`,
    which never reaches a non-domain status, and `present` is applied only to the boundary `head`
    beacon, whose root is unchanged.
  - In the run the record ⟨B,EMPTY⟩ is always read as ⟨B,PENDING⟩, since the head is on C's FULL
    line. No read exposes ⟨B,EMPTY⟩.
- ACHealing.report_follow and heal_after_reset (HealedFrom), and HealthyReadPoint.proposal, are
  about honest *proposals*. In the run no honest proposal lies on B's EMPTY side.
- Economics reads ballot targets by root only (Economics.lean:35, :118, :158), so presentation is
  irrelevant.
- `ProposerVotersAgree` (Agree.lean:81) fixes early targets to ⟨C,PENDING⟩ and compares walk
  splits, so `present` does not enter.
- `SleepyLayer1.EventSafety` (Sleepy.lean:73) reads raw `ConfirmedEvent`s, but §52 shows that
  Sleepy excludes the §50 premise (B non-viable) before any first violation. `SourceProvenance`
  is unaffected.
- So without the guard, the only statements that fail are Lemmas-level named inputs over raw
  records and locks: `StatusDomainInput`, raw X1/X2/I3, `WarmHeldWitness`, and in the healing
  setting the raw-source families below. Those are ours.

**Rough size of "carry effective targets" (no guard).**
- Define eff(L, n) := L's `live` clip at the writing cut. It equals the raw target unless the target
  came from presenting a PENDING head. Then restate every consumer over eff:
  - **R (core):** `WrittenAny` in X1 and X2, with the windowFastCarry and olderFastBeaconCarry warm
    lemmas over eff, plus a lemma `eff ⪯ raw ∧ (raw ∈ writer domain → eff = raw)`. Medium.
  - **OW:** `StatusDomainInput` (false as stated) and `WarmHeldWitness`, already in progress
    via repair (a). Medium.
  - **A:** `StatusPrior`, `StatusAnchorInput(IH)` and `StatusFinalCase`, consumed by
    `statusCarryStepIH_writtenAny_warm`, OlderFastStatusWindow, DeadlinePrefixWindow and
    NextSlotWindow. Medium to large, since the induction carries the source family.
  - **D4:** `olderSlowCarry_of_window_warm`, insofar as it reads raw slow targets. Small to medium.
  - **SC2 / healing prebase:** `SourceLock`, `ResetSources`, `WrittenSourceLock` and
    `WrittenLockHeld` read raw `node.ac.locks`, so `resetSources_compatible` and
    `healedQ_compatible` need eff, or a carve-out for raw presented-EMPTY sources in the healing
    setting (§50 is a healing run). Medium.
- In total about 6–8 named inputs across 5 lanes, plus one shared eff lemma. With the guard, none
  of these change, because raw targets are domain nodes and their path ancestors are too (§52
  addendum).

### §54 (pre-check): writer-indexed or receiver-indexed `effTarget`? — neither clip is enough; use a supporter-indexed demotion

**Writer-indexed fails (a variant of §50).**
- A viable EMPTY child E′ of B arrives after freeze(σ+1) but before the write at ts(σ+1)+2Δ.
- At the write, ⟨B,EMPTY⟩ ∈ the writer's domain, so the writer's clip gives eff = raw = ⟨B,EMPTY⟩.
- But the honest slot-(σ+1) casts (≤ ts(σ+1)+Δ) saw no E′. Their domains lack ⟨B,EMPTY⟩, so they
  vote on C's FULL side.
- `StatusDomainInput` and X1 quantify over every cast with L.slot < c.slot, including these.
  Both fail for writer-eff. The window does not help: E′ is a held block, and viability is
  constant.

**Receiver-indexed fails too.**
- At a slot-(σ+2) cast after E′, the receiver's clip of raw is ⟨B,EMPTY⟩, since it is in that
  domain.
- But `unlock` clips the lock (all honest slot-(σ+1) ballots conflict, 2·7 ≥ c), and the cast
  walks FULL, so X1 for receiver-eff fails there.
- Neither clip tracks what the honest later ballots actually extend. They follow the
  *supporters*: §45b visibility of the slot-σ support set, and §46 relay of the supporters'
  domain witnesses before freeze(σ+1).

**What works: supporter-indexed demotion.** Let A_h be the honest early single-ballot supporters of
the regular that wrote L, and H_a each one's unpresented walk head (`present H_a = a.target`).
- Define eff(L) := raw if every H_a ⪰ raw, else ⟨raw.root, PENDING⟩.
  - `present` changes only a final PENDING to EMPTY at the same root, so these are the only two
    cases.
  - A_h is nonempty, since |A| > f.
- Properties:
  - eff ⪯ raw.
  - eff = raw whenever raw is PENDING, or is a status actually chosen by every honest supporter
    (in particular under the guard).
  - eff ⪯ ⟨H_a⟩ for every honest supporter. Each H_a is a domain node at its caster, with a
    window-height witness held by ts(σ)+Δ and relayed to every honest node before freeze(σ+1).
  - It is fixed at slot σ, independent of any later frame and of the writer's clock.
- Consumers:
  - **OW, `StatusDomainInput` over eff:** the relayed witness puts eff in every later receiver's
    restricted domain (§46 argument, FULL readiness by admission). The only case left is
    "eff's root is below the receiver's F", which is the existing carried split.
  - **A, `FastLocksComparable`, carries, StatusPrior/AnchorInput:** comparability and X1 over eff
    follow from §45b. These are statements about honest ballots, which extend every H_a.
  - **SC2/Joint, `ResetSources`, `healedQ_compatible`:** sources over eff are ⪯ honest heads, so
    the same comparability holds.
  - When F later finalizes past eff's root, no reader re-clip is needed: RunExtends eff
    ⟨F,PENDING⟩ lands in the "carried below F" case that the consumers already split on.
- *Optimistic locks:* the ¾ actual set. Define eff the same way over its honest members' heads.
  *Slow locks:* use the supporters of the confirmation they lie below.
- *A reader-transport lemma* is still needed for the anchor uses: a reader's live clip of raw is
  ⪰ eff or comparable with it. That follows from eff ⪯ raw and live ⪯ raw on one line.

### §54: D1's `effTarget` (EffTarget.lean, ecdd1be1f3) — TRUE and sufficient for X1_eff and StatusDomainInput; it over-demotes, which matters only for coverage consumers; suggest the existential form

**(2) The PENDING-stop fact holds.** In `headWalk` the status is `chooseStatus …` whenever
`initial = .pending`, and otherwise it is the anchor's own status. So a final ⟨B,PENDING⟩ comes
only from `chooseStatus`.
- Older split: PENDING only in the `else if viable E … else .pending` branch, so ¬dq ⟨B,EMPTY⟩.
- Fresh split: in the FullHeld branch the result is never PENDING. In the else branch PENDING
  means ¬viable E.
- Origin split (slot ≤ B.slot): PENDING, but `present` keeps it PENDING (beacon slot = s), so it
  never yields an EMPTY target.
- D1's encoding direction "chose EMPTY ⇒ dq ⟨B,EMPTY⟩" holds for statuses that `chooseStatus`
  picked: older and fresh splits return EMPTY only when E is viable.
- One extra case, harmless for soundness: a walk may *start* at a live anchor ⟨B,EMPTY⟩ (its
  status is fixed). `live` uses `domain` over Φ.tree, and dq uses the restricted S. Then
  H = ⟨B,EMPTY⟩ ⪰ raw while dq ⟨B,EMPTY⟩ can fail, if the only EMPTY-side witness arrived after
  freeze(s). So "H ⪰ raw ⟺ dq raw" holds only in the ⇐ direction. D1's definition then demotes,
  which only lowers eff.

**(1) The superset quantification.**
- *Sound for X1_eff and StatusDomainInput.* Demotion gives ⟨B,PENDING⟩.
  - Every later honest ballot above B's beacon extends ⟨B,PENDING⟩ (beacon carry).
  - ⟨B,PENDING⟩ ∈ d whenever B ∈ viableTree S. That holds by the relayed witness, or is the
    carried-below-F case.
  - So a demoted eff makes both easier.
- *Cost: over-demotion.* An honest exact-target ⟨B,EMPTY⟩ ballot with EMPTY ∉ its dq demotes the
  lock even when other supporters chose EMPTY. It may come from a non-supporter, or from a
  supporter in a *mixed* case: E′ is released at freeze−ε to some honest nodes only, and the S
  sets differ.
  - In the mixed case the raw target is fine. The choosers held E′ at their casts, it reaches all
    honest nodes before freeze(σ+1), and at slot σ+1 EMPTY is viable everywhere with e > f, so
    every honest node goes EMPTY.
  - But eff = ⟨B,PENDING⟩. A coverage consumer that needs "tip ⪯ eff" (PreBaseTipCovered /
    BelowResetSource / WrittenLockHeld-style `RunExtends x l.target`, healedQ coverage) then loses
    this lock as a cover for a reader tip ⟨B,EMPTY⟩. Such a tip exists for readers with E′ in
    their domain.
  - This is not a counterexample to a frozen statement. Later EMPTY-side locks cover the tip, but
    possibly only after the window those consumers use.
- *Suggested refinement:* make `SupportersChoseTarget` existential. Demote only if *no* honest
  exact-target ballot of slot l.slot has l.target in its dq.
  - X1_eff stays true. A chooser's EMPTY witness is held at its cast (≤ ts(σ)+Δ) and relayed
    before freeze(σ+1). So at slot σ+1, EMPTY is viable at every honest node, and the raw
    confirmation's majority extends ⟨B,EMPTY⟩, presented ballots included. That gives e > f, so
    under (3′) the older split takes EMPTY, and the fresh rule (e > f) takes EMPTY. So every
    slot-(σ+1) ballot is ⪰ ⟨B,EMPTY⟩.
  - It keeps eff = raw in the mixed case, and still demotes in §50 and in both §54 E′ variants,
    where no supporter held an EMPTY witness at its cast.
- E3 (eff ⪯ H for every honest exact-or-above supporter) is true for both forms. A demoted eff is
  ⪯ ⟨B,·⟩ ⪯ H. A raw eff ⪯ H holds when H passes through ⟨B,EMPTY⟩ or above.

**(3) X1_eff is true (argued), including the §54 E′ variants.**
- Demoted: beacon carry (R's ⟨root,PENDING⟩ ⪯ a.target).
- Raw EMPTY with a chooser: the existential argument above.
- Raw FULL: always a chosen status. FULL needs dq (domain plus readiness), so §45b applies
  directly.
- §54 E′ after freeze(σ+1) and before the write: no slot-σ supporter has E′, so eff is demoted, and
  the slot-(σ+1) FULL ballots extend ⟨B,PENDING⟩.
- E′ after the slot-σ casts and before freeze(σ+1): eff is demoted, the slot-(σ+1) casters have E′
  in S, e > f, so they take EMPTY, which is ⪰ ⟨B,PENDING⟩.
- Slow and fast targets strictly below x (no exact-target ballots, so eff = raw): x's supporters
  walked *through* ⟨B,EMPTY⟩. Their path status was chosen or came from an anchor whose witnesses
  are in S (§49(ii)). So raw is safe.
- E1, E1a, E1b, E2 and E4 are immediate from the definition and `Coherent`.

### §55a: D1's existential `SupportersChoseTarget` (4093ce1807), keeping raw when no honest exact-target ballot exists — SOUND (argued)

- The raw lock target ⟨B,EMPTY⟩ is the confirmation x itself, or ⪯ it (fast f, slow z). Its
  single-ballot supporter set A (for x) has |A| > P/2. After GST every honest seat participates, so
  P ≥ h > F, and A contains an honest member. For an optimistic lock, the ¾c actual set does too.
- With no honest exact-target ballot, every honest supporter's target is *strictly* above
  ⟨B,EMPTY⟩. So its walk took the edge from B to an EMPTY child E1 (`present` changes only the
  last node). That step needs ⟨E1,PENDING⟩ ∈ dq, i.e. E1 ∈ viableTree S. So an EMPTY-side witness
  in S was held at the cast (≤ ts(σ)+Δ). This holds both when B's status was chosen and when it
  came from an anchor.
- That witness is relayed before freeze(σ+1). So ⟨B,EMPTY⟩ is in every later honest receiver's dq
  (`StatusDomainInput`, §46 argument). At slot σ+1, e > f gives EMPTY at every honest node (X1_eff,
  §54 (3)).
- A faulty-only exact-target lock with honest supporters above it through a different path is
  impossible: "different path" would have to pass B's EMPTY edge to extend ⟨B,EMPTY⟩, which is the
  case above.

### §55b: SC2 — silent faulty seats, honest split 4/3 — (1) correct; (2) safe (no frozen read statement breaks); (3) WrittenSourceLock needs the carried form

**(1) Correct.** `getConfirmation` uses `V.participants` = the held signers at ⊤. With silent
faulty seats that is 7, and score(⟨C1,PENDING⟩) = 4 > 7/2, so x = ⟨C1,PENDING⟩ and every honest
regular records it. Every honest node holds the same honest early support (relayed before
ts(s)+2Δ). f is the deepest y ⪯ x with c ≤ 2·score(y): C1 gives 10 ≤ 8, false, and ⟨P,st⟩ gives
7, true. So f = ⟨P,st⟩, which is not on C1. My §52b assumed participating faulty seats (P = 10),
which gives x = ⟨P,st⟩. With silent faulty seats SC2's reading is the right one.

**(2) Safe: the threshold is safe because the participants are a subset (§45b), not because of
the committee bound.**
- Every honest frozen view for slot s+1, and the slot-(s+1) proposer's ⊤ view at ts(s+1), is ⊆
  the writer's held set at ts(s+1)+2Δ: anything held earlier is relayed within Δ.
- So any view that saw faulty slot-s ballots makes the regular's participants ≥ that view's, and
  then 2·4 > P fails, so C1 is *not* recorded (x = ⟨P,st⟩).
- Conversely, if C1 is recorded (P_regular = 7), every honest view at s+1 has P ≤ 7 and C1's
  score ≥ 4. So the gate passes for C1 only (C2: 3 < 3.5), and every honest caster and the proposer
  go to C1.
- Attempt: faulty C2 ballots sent only to the proposer at ts(s+1)−ε. They reach the writer by
  ts(s+1)+Δ < ts(s+1)+2Δ, so P_regular = 10 and C1 is not recorded.
- Reads are ⪯ the record and ⪯ the head, both on C1. No later honest opening or confirmation
  builds on C2 while a record sits on C1. HealthyReadPoint, LocalReadPoint, the Correct laws and
  Sleepy EventSafety are unaffected.

**(3) What `WrittenSourceLock` should assert.**
- As stated, "a reset source above w" is false at this write: f = ⟨P,st⟩ ≺ w = ⟨C1,PENDING⟩. The
  slow z is also ⪯ x.
- A lock ⪰ C1 appears only at the slot-(s+1) regular (all 7 honest on C1, 10 ≤ 14). That is too
  late if z < ts(s+2)+2Δ.
- Suggested statement: ∃ l with ResetSources l, l.target ⪯ w, and *every honest ballot of slot >
  l.slot (here > s) extends w*. That last part is X1 for the confirmation, which holds by
  visibility of its strict support.
- This gives the compatibility consumers what they use: w is comparable with every later honest
  record. The carried cover replaces "w ⪯ l.target".
- Equivalently, treat a pre-base regular record as a source node in its own right, as `ConfRecord`
  already does after the base.

### §56: D4's gap in §49 (ii), fresh raw regular locks — closed by eff plus unlock (argued); (b) holds in the window

D4 is right: `regular` prepends the fresh f and z *raw*, and only the carried locks pass through
`live`. Take the fresh lock L of slot σ written at ts(σ+1)+2Δ, with raw target t on B's line
(B.slot ≤ σ−1). The first honest cast that reads it is at slot σ+2: the slot-(σ+1) casts come
before the write. At that cast the anchor is `anchor (unlock (live …))`, where `live` clips t to
the deepest `domain`(Φ.tree) node ⪯ t, using witnesses that may have arrived after freeze(σ+2)
and so lie outside S.

**Case eff(L) = raw (some honest exact-target chooser, or supporters strictly above; §54, §55a).**
- A chooser's domain witness was held at its cast (≤ ts(σ)+Δ) and is relayed to every honest node
  before freeze(σ+1). Its stamp at every receiver is < freeze(σ+2), so it is in S.
- Viability is constant in the FrameWindow, so that witness keeps t (and every node of its path)
  in `domain` S.
- The anchor walk starting at ⪯ t therefore has an S-witness. The supporters' FULL steps also pass
  the restricted gates (the targetStamp clause holds by admission; `freshFullReady` is relevant
  only for B.slot+1 = σ+2, and then t has slot-σ supporters crossing it, so the receipts predate
  freeze(σ+1)).

**Case eff(L) demoted (raw ⟨B,EMPTY⟩ from presented ballots only, the §50 type).**
- The danger is a late viable EMPTY child E″ of B that arrives after freeze(σ+2). Then `live` keeps
  ⟨B,EMPTY⟩, but E″ ∉ S.
- `unlock` at the σ+2 cast (batch σ+1 > σ) counts the slot-(σ+1) honest ballots. By X1_eff they all
  extend ⟨B,PENDING⟩. Each passes B with a status `chooseStatus` picked: at σ+1 the split at B is
  older, so there is no fresh gate, and B ∈ viableTree S through the slot-σ supporters' witness. So
  each ballot is ⪰ ⟨B,FULL⟩ or ⪰ ⟨B,EMPTY⟩.
  - If ≥ c/2 are FULL-side, then 2·conflicts ≥ c, `unlock` clips L to ⪯ ⟨B,PENDING⟩, and the walk
    chooses at B over S, so (b) holds.
  - Otherwise some honest slot-(σ+1) ballot is EMPTY-side (h > c/2). Its EMPTY witness was held at
    its cast (≤ ts(σ+1)+Δ < freeze(σ+2)), so it is in S, and the anchor ⟨B,EMPTY⟩ has an S-witness.
- So a §50-type raw EMPTY fresh lock cannot start the anchor walk at a node with no S-witness.
  (b) holds.

**Later casts.** Every later lock is a *stored* clip. A clip stored at time t (the regular at
ts(s′−1)+2Δ, or a cast at ts(s′)+Δ) uses witnesses held at t, and the next cast's freeze is after t,
so those witnesses are in S (§49 (ii)). Pre-cast optimistic pushes are covered by §49 (ii) as well,
through the current-slot D.

**Dependence.** The argument uses FrameWindow viability constancy. Outside the window a witness can
lose viability between storage and cast. That is not part of (b)'s scope.

**§56 addendum: E3 under the existential form.** D1 is right, and §54's "E3 is true for both forms"
is corrected: E3 (eff ⪯ every honest supporter's head H_a) holds only for the universal form. In the
mixed case eff = ⟨B,EMPTY⟩ ⋠ H₂ = ⟨B,PENDING⟩. D1's E3a/E3b are the right replacements. No consumer
needs eff ⪯ H_a for *every* supporter:
- **X1_eff** uses the chooser's relayed EMPTY witness plus e > f at σ+1. e counts ballot *targets*:
  a₂'s presented ⟨B,EMPTY⟩ extends ⟨B,EMPTY⟩. Heads are not used.
- **StatusDomainInput** uses the chooser's witness, relayed before freeze(σ+1) (§55a).
- **FastLocks and status carries (A)** compare honest ballot targets with lock targets. For an exact
  supporter, a.target = raw = eff, and later ballots are covered by X1_eff. Heads are not used.
- **D4's anchor witness (§56)** uses the chooser's witness when eff = raw, and `unlock` or an honest
  slot-(σ+1) EMPTY ballot when eff is demoted.
- **One care point, OW's `WarmHeldWitness` (§46 refined witness):** when the counted honest ballot is
  a presented one (a₂-type, H = ⟨B,PENDING⟩) and eff = ⟨B,EMPTY⟩ by a chooser, W must be taken from
  the chooser's relayed witness, not from the counted ballot's own domain.

### §57: extending SlotStartAttestLocks to t < ts+2Δ (Joint) — TRUE against the write's *target*; FALSE against an arbitrary supporter's ballot target

- In [ts, ts+2Δ) the only slot-s fast locks are optimistic ones. The slot-s regular runs at
  ts(s+1)+2Δ, and the regular at ts+2Δ writes slot-(s−1) locks. Releasing attest ticks happen at
  public times, so t ∈ {ts, ts+Δ}.
- *Target form: true.* The attester's lock x₁ and the write x₂ each have ≥ ¾c actual signers. Two
  such sets share ≥ c/2 signers, and drained (Healthy) committees have < c/3 faulty seats, so they
  share an honest signer h. h emits one slot-s ballot, and both selectors count that same held
  ballot, so its target extends x₁ and x₂, and x₁ and x₂ are comparable. Proposer equivocation
  (§52b, §55b) does not change this, since only the shared honest ballot matters.
- *Supporter-target form: false.* Take 10 seats, 7 honest and 3 faulty. The equivocating proposer
  releases C1 and C2, children of P. Honest early ballots: 5 on C1, 2 on C2.
  - The faulty seats send C1 ballots to attester A before ts+Δ, so A's C1 actual is 5+3 = 8 ≥ 7.5,
    and A locks ⟨C1,PENDING⟩.
  - The faulty seats send C2 ballots to writer W. W writes in [ts+Δ, ts+2Δ), before A's relay
    arrives (≤ ts+2Δ−ε). W's C1 actual is 5 and C2's is 5, so W selects P (10 actual).
  - A supporter h′ of W's write targets C2, and ⟨C1,PENDING⟩ ⋠ C2.
- So Joint should state the extension against the written node x₂, or against a supporter in the
  shared honest set, not against an arbitrary supporter's ballot target.

### §58: F2's item 10, second conjunct over the pre-cast `A.locks` — FALSE (run); true over the post-unlock live set (argued)

**Run.** This is §50 in the warm window, with Q the honest slot-(σ+2) proposal.
- B has slot σ−1. At slot σ every honest ballot is the presented ⟨B,EMPTY⟩, and at ts(σ+1)+2Δ every
  honest regular writes the raw fast lock L = ⟨⟨B,EMPTY⟩, σ, fast⟩ (demoted eff).
- At σ+1 there is no EMPTY witness, so all 7 honest ballots are on C's FULL side.
- The proposer p at ts(σ+2) has no EMPTY-side block. `live` clips L to ⟨B,PENDING⟩, p takes the
  sole FULL, and Q is on the FULL side.
- A faulty, viable EMPTY child E″ of B (with rows and window height, which is allowed under ¬top)
  reaches the honest casters after ts(σ+2) and before their deadline. It is in Φ.tree but not in S.
- At a caster's deadline cast, `A.locks` still holds the raw L, since nothing has been stored since
  the write. `AC.domain … Φ.tree ⟨B,EMPTY⟩` holds through E″, and Q ⋡ ⟨B,EMPTY⟩. So the second
  conjunct fails.
- The cast itself is fine. `unlock` (batch σ+1 > σ) counts 7 FULL-side conflicts, 2·7 ≥ c, and clips
  L to ⟨B,PENDING⟩ *before* the anchor. The caster then walks FULL over S and reaches Q.

**True form: over U = `unlock (live A)`, the lock set that the anchor actually reads.**
- Claim: every unexpired U-lock whose target is in `domain` Φ.tree is ⪯ ⟨Q,PENDING⟩.
- p and the casters hold the same lock family. Their `unlock` counts agree: the merged deadline
  view is p's declared view (§41c).
- Case unlock clips at both. Then the targets are ⪯ ⟨B,PENDING⟩ ⪯ Q, by the beacon carry.
- Case unlock keeps L at both (conflicts < c/2). By §56, some honest slot-(Q−1) ballot is EMPTY-side,
  and its witness was held before ts(Q) and relayed to p. So ⟨B,EMPTY⟩ ∈ p's domain, p's `live` also
  keeps ⟨B,EMPTY⟩, p's anchor is ⪰ ⟨B,EMPTY⟩, and Q lies on the EMPTY side.
  - Every honest slot-(Q−1) walk passes B with a chosen status: the split is older and B is in
    viableTree S.
  - So "no EMPTY witness at p" forces all honest ballots to the FULL side, and then the lock is
    clipped.
- Recommendation: state item 10 over U (equivalently `live` after `unlock` at the cast's batch), or
  add the hypothesis "not clipped by `unlock` at this cast".

### §59: reusing `carriedOn_confLock_drained` (base b ≥ max g 0 + 10Δ) before the base — no real-time use of 10Δ; simplest route is b := ts(B.slot)

**The 10Δ margin is never used as distance from GST in the carry; only slot-level facts are.**
- Regular confirmation at ts(m+1)+2Δ > b ≥ g+10Δ. That gives g < ts(m−1), which is what
  `slowCarry_regularSupporter` needs for slot-m supporters (g ≤ ts(m−1)).
- Optimistic confirmation at t ∈ [ts(m), ts(m)+2Δ). That gives g ≤ ts(m), for
  `committeeHonestHalf_of_healthy_gst` and `optimistic_supporter_emitted`.
- `confLock_slot_floor_p` and `confLock_gst_le` give the slot floor slot(g)+1 and g ≤ ts(l.slot).
- `sameSlotConfirmationsComparable_of_drained` uses b ≥ g+6Δ, again to get g ≤ ts(m) for the relay
  of honest slot-m ballots before the early cut.
- Delivery facts use `NetService` deadlines max(t, g)+Δ. With g ≤ ts(m) they land before the same
  cuts as post-base, so there are no pre-GST message or ΔFG catch-up uses.
- The strict-vs-≤ edge at ts(B.slot) = g+4Δ does not arise, because records above the opening have
  m ≥ B.slot ≥ u, and the drain gives far more (next item).

**Simplest: instantiate the existing lemma with b := ts(B.slot).**
- `gst_margin_of_drained` (OpeningBatch.lean:162) gives max g 0 + 10Δ < ts(u) ≤ ts(B.slot)
  (u ≤ B.slot, since the drained slot is 2k+8 past GST's). And 4Δu ≤ ts(B.slot) holds.
- A record extending ⟨B,PENDING⟩ is written strictly after ts(B.slot). It needs slot-B.slot (or
  later) ballots, and the early ones exist only after B is received.
- So every pre-base record that SC2 needs lies in (ts(B.slot), d] and is a post-base confirmation
  for this b. No new lemma is needed.
- Records in (resetCut, ts(B.slot)] cannot be above the opening.

**Clause 2 for these records, including §55b's C1/P: holds.** With b = ts(B.slot) these are ordinary
post-base confirmations, covered by `confirmation_honestSupporter` plus `LaterCarry`. For §55b
specifically, the record ⟨C1,PENDING⟩ (4 of 7 participants) is extended by every honest slot-(m+1)
ballot. Every honest frozen and proposer view at m+1 is ⊆ the writer's participants (7), so the
gate passes for C1 only (§55b (2)).

### §60: the proposer's anchor x versus effTarget (lane A, ec8f6e0c54)

**For the proposer itself, x ⪯ eff is the wrong requirement, and x ⪯ Q is automatic.**
- The proposer's walk applies `unlock` too: `walk` with proposer = true uses
  U = unlock (views true = ⊤ slot-(Q−1)), and the anchor is `anchor U`.
- The walk extends its anchor (`outputHead_extends_anchor` has the same shape for `headWalk`), and Q
  is a child of the proposer's head. So x ⪯ ⟨Q,PENDING⟩ always.
- What the deadline-prefix theorems really need is that the casters' honest line agrees with x,
  that is, the HeadsTargetProposal side.

**When every honest node holds L, the §58 argument closes it.** Take a demoted L (raw ⟨B,EMPTY⟩, eff
⟨B,PENDING⟩) and Q ≥ σ+2.
- By X1_eff every honest slot-(Q−1) ballot passes B, with a status chosen at an older split.
- If all of them are FULL-side, conflicts ≥ h > c/2, and `unlock` clips L at the proposer and at the
  casters alike.
- Otherwise some honest EMPTY-side ballot exists. Its witness reaches the proposer and the casters
  before ts(Q) and is in S. All of them keep L and anchor ⟨B,EMPTY⟩, and Q is on the EMPTY side.
- So the case "the proposer keeps L, its clip is ⟨B,EMPTY⟩, and the honest heads are FULL-side" is
  impossible when all honest hold L.
- All honest hold L whenever every honest regular of slot σ sees the same participants. That holds
  unless faulty seats deliver late second ballots to some writers only.

**Open candidate (not verified): honest holders and non-holders of L.**
- *Setup at slot σ.* The faulty seats send single EMPTY-side ballots early, so they are counted at
  every writer. They send second ballots to some writers only, just before ts(σ+1)+2Δ, which is too
  late to be relayed to the others.
  - Writers without the second ballots (holders) see score 3 honest + 3 faulty = 6 > P/2 = 5 and lock
    L (10 ≤ 12).
  - Writers with the second ballots (non-holders) see the faulty seats as equivocators, get score 3,
    and do not lock.
- *Steady state from slot Q−1 on.* The faulty seats are silent, so P = 7.
  - The 3 holders keep L (FULL conflicts 4 < 5), have EMPTY in their domain, and vote EMPTY-side.
  - The 4 non-holders choose by counts: f = 4, e = 3, P = 7, so FULL is eligible (7 < 8) and wins
    (e ≤ f).
  - At Q a holder proposer anchors ⟨B,EMPTY⟩, so Q is EMPTY-side. The non-holder casters choose FULL
    and do not target Q, so **HeadsTargetProposal fails**.
- *What is not checked.* Initiating the split at σ+1/σ+2. L is not yet held at σ+1, so a split there
  needs freeze-boundary steering of the slot-σ counts (§29c(c)). I have not built that step, so this
  is a candidate, not a run.
- *If it holds, the fix direction* is to make lock holding uniform across honest writers: for
  example, the regular's participant set cut at the same point as the support. That is a Spec change
  for fradamt. The alternative is a proof that non-holders' counts always follow the holders.

### §61: the holder/non-holder run, built — EXISTS (argued), under (3′), warm or drained. A frozen statement fails: `HealthyReadPoint.proposal`. Fix: the §52 `present` guard (the participant cut does not suffice)

**Parameters.**
- n = c = 10, and every committee is all seats. Honest H = {h1,h2,h3} (the holders, including the
  slot-(σ+2) proposer p) and N = {h4,…,h7}. Faulty f1–f3. Δ = 10, k = fgSlots = 3 (timeout ≥ 9).
- FG: hmax = M from an old branch, ¬top, J fixed. B (slot σ−1) is at height M−2 and not viable, as
  is its parent P0, so the gate into B is open.
- The faulty slot-σ proposer equivocates with three contents:
  - C: binds FULL at B and carries old pre-window rows (justifying an M−2 entry ⪯ B), so h(C) = M−1
    and C is viable;
  - C′: non-viable, used only as a second receipt;
  - E′: binds EMPTY at B, carries the same rows, so h(E′) = M−1 and E′ is viable.
- B's builder is faulty. The envelope is released after freeze(σ) = ts(σ−1)+3Δ and before
  ts(σ)+Δ, and every honest node samples it before ts(σ)+Δ.
- The window holds: hmax, top and J are constant, and σ ≥ s₀+2k−2 so that Q.slot = σ+2 ≥ s₀+2k.
  DrainedAt at Q.slot is compatible with this (an earlier reset, long healthy).

**Slot σ (deadline ts(σ)+Δ).**
- Everyone holds C before the deadline: it is admitted after the sample, and it is in S as a
  current-slot block. C′ reaches only H, at ts(σ)+Δ−2ε. H's relay arrives after the N ticks at
  ts(σ)+Δ (deliveries follow ticks).
- **N**: `uniqueProposal` C holds, so `fullBound` and `freshFullReady` hold, FULL ∈ dq, and N votes
  ⟨C,PENDING⟩ (FULL side).
- **H**: not unique, and the receipts came after freeze(σ), so `freshFullReady` fails. EMPTY ∉ dq,
  because B is not a viable head and no EMPTY child is in S (E′ has not been released). So the status
  is PENDING and H casts the *presented* ⟨B,EMPTY⟩ (§50).
- **Faulty**: each sends one ⟨B,EMPTY⟩ ballot early to everyone, relayed in time. Later, at
  ts(σ+1)+2Δ−ε, each sends a second (FULL-side) ballot to N only. N's relay reaches H after H's
  regular.

**Regular for slot σ at ts(σ+1)+2Δ.**
- **H**: participants 10, early single EMPTY-side supporters 3+3 = 6 > 5, so x = ⟨B,EMPTY⟩ (a
  Candidate, B.slot < σ, not vetoed). f = ⟨B,EMPTY⟩ (10 ≤ 12), so the raw lock L = ⟨⟨B,EMPTY⟩, σ,
  fast⟩. Expiry: min(σ+k, σ+c) = σ+3.
- **N**: f1–f3 are equivocators and drop out of the non-wildcard score. EMPTY gets 3, FULL 4, of
  P = 10, so x = ⟨B,PENDING⟩ (7) and N locks ⟨B,PENDING⟩.

**Slot σ+1 (the start, by freeze-boundary steering).**
- E′ is released to H at freeze(σ+1)−ε = ts(σ)+3Δ−ε. H's relay reaches N after freeze(σ+1). So E′ ∈ S
  at H but ∉ S at N.
- The faulty second ballots arrive after freeze(σ+1), so every frozen view has e = 6, f = 4, P = 10.
  The split at B is older (σ+1 = B.slot+2).
- **H**: both statuses viable; FULL needs 10 < 8, which fails, so EMPTY. H votes on E′'s line.
- **N**: EMPTY ∉ dq, so the sole FULL is taken (3′). N votes on C's line.
- The faulty seats are silent from slot σ+1 on. L is written only at ts(σ+1)+2Δ, after these casts.

**Slot σ+2 = Q.slot (steady state).** E′ is now in every S (stamp < freeze(σ+2)), so both statuses
are viable everywhere. The slot-(σ+1) counts are f = 4, e = 3, P = 7.
- **The proposer p ∈ H**: its walk applies `unlock` with batch σ+1. L has 4 conflicts and 2·4 < 10,
  so L is kept. `live` keeps ⟨B,EMPTY⟩ through E′. So the anchor is ⟨B,EMPTY⟩, p's head is on E′'s
  line, and Q is built there.
- **H casters**: the same anchor. The walk reaches Q (a current-slot child), and they vote
  ⟨Q,PENDING⟩.
- **N casters**: the anchor is ⟨B,PENDING⟩. The merged view equals p's declared view (7, 4, 3).
  Under (3′) FULL is eligible (7 < 8) and e ≤ f, so they go to C's line and **do not target Q**.
- At slot σ+3 the same holds: L is live until σ+3, H keeps it (4 conflicts), and N goes FULL.

**(1) The run exists** under Healthy, FrameWindow, max g 0 + 4Δ ≤ ts s₀, s₀+2k ≤ Q.slot and (3′),
drained or not (argued, not mechanised). Every honest send and relay is within Δ after g. The
faulty seats are 3 < 10/3, and the faulty timing is legal.

**(2) What fails.**
- **Warm `HeadsTargetProposal r Q`** (the Lemmas target): false.
- **FROZEN `HealthyReadPoint.proposal`** (Milestones/Statements/Healing.lean:115, work/epbs-m4-base)
  is FALSE under DrainedAt at Q.slot with a ready proposer.
  - At t = ts(Q)+6Δ = ts(σ+3)+2Δ, an N reader's head uses `latest` = the slot-(σ+3) ⊤ ballots:
    4 FULL against 3, P = 7, so FULL at B. Its record is on C's line (N's slot-(σ+1) regular
    confirms C's line, 4 > 3.5, not vetoed at N).
  - So `confirmedRead` ⋡ ⟨Q,PENDING⟩.
- **FROZEN `ACHealing.heal_after_reset`** (Healing.lean:97): likely FALSE. The next honest proposal by
  an N proposer at σ+3 builds on C's line, so Q ⋠ it and HealedFrom fails.
- **`ACHealing.report_follow`** (Healing.lean:81): likely FALSE, by the same divergence of honest
  proposals.
- **`HealedSafe`, ledger-level** (Correct.lean:90): survives. H's confirmed read is ⟨B,EMPTY⟩
  (records on C's line are vetoed at H, and H's own line gets 3 < 3.5), and EMPTY contributes only
  B's input to the ledger. So H's ledger is a prefix of N's, and node-level divergence never shows
  up as conflicting ledgers.
- **HealthyReadPoint.healed** is vacuous here (its HealedFrom premise fails). **Agree** is
  unaffected.

**(3)** Since a frozen statement fails, a weaker Lemmas target cannot rescue the route.

**(4) Cheapest Spec fix: the §52 `present` guard.**
- *Why it closes the run.* L needs ≥ 2 honest EMPTY-named singles. Under the guard H casts
  ⟨B,PENDING⟩ at σ, so H's EMPTY score is 3 faulty < 5, and there is no L. In general, every honest
  EMPTY-named ballot then carries a domain witness relayed before freeze(σ+1). So at σ+1, EMPTY is
  viable at every honest node, N's counts give e ≥ hE+3 > f, and everyone takes EMPTY. Persistence
  follows (§45b).
- *The participant cut alone does not close it.* Cutting `regular`'s held set at ts(s)+2Δ still
  leaves single-versus-equivocator asymmetry: faulty second ballots delivered to N just before the
  cut are relayed to H after it.
- Exact change, EpbsGoldilocks/Spec/AC.lean:296 (origin/main), inside `tryHead`:

```
-  let x := present x ((beacon sp Φ x).slot == s)
+  let emptyOk : Prop := ∃ a d, U.tallies.head?.bind Tally.walkDomain = some (a, d) ∧
+    d ⟨x.root, .empty⟩
+  let x := present x ((beacon sp Φ x).slot == s || !decide emptyOk)
```

  - `tryHead` is already `open Classical in`. U's head tally is the walk's tally, with
    `walkDomain = some (a, inDomain)` (AC.lean:221).
  - An older PENDING head whose EMPTY is not in the walk domain is cast as ⟨B,PENDING⟩.
- For A3's review: the liveness and "never cross an edge" assessment is in §52.

**§53 corrected by §61.** §53's "no frozen statement fails without the guard" is wrong. §53 checked the
single-presentation run of §50. The holder/non-holder run of §61 combines presentation with a
faulty-induced split in lock holding, and it falsifies `HealthyReadPoint.proposal` (and likely
`heal_after_reset` and `report_follow`). So the guard is a correctness fix, not proof economy.

### §62: reconciling §61 with A3 — A3 is right on DrainedAt; frozen `report_follow` (non-drained) appears false

**(a) Accepted: DrainedAt excludes the §61 run, so HealthyReadPoint.proposal and heal_after_reset
are NOT falsified.**
- `heads_target_proposal_of_drained` (Lemmas/Service/HeadsAssembly.lean:63, work/epbs-m4-base) is
  proved with no named inputs and no sorry in Lemmas. It gives HeadsTargetProposal r Q for every
  honest Q with u ≤ Q.slot, which §61's slot-(σ+2) N casters contradict.
- A3's direct route (refinedCarry_of_boundedHighSource) also forces N's slot-(σ+1) ballot to extend
  ⟨B,EMPTY⟩.
- So some ingredient of §61 is impossible after a drain. I have not pinpointed which. The most likely
  candidate is the FG one: B non-viable at height M−2 while C and E′ are viable through old rows
  above the reset seed.
- §61's frozen claims for `HealthyReadPoint.proposal` and `heal_after_reset` are withdrawn, and so
  is the §53 correction derived from them.
- A3's point (1) is accepted. `unlock` counts out of committeeSize: §61 used 2·4 < 10, so this holds.
  H must receive C′ before admitting C: deliver C′ to H before C's sample-gated admission.
  Otherwise H's walk sees a unique C and casts early irrevocably.
- Point (3) is accepted: the guard removes L, and without L the σ+1 split converges at σ+2.

**(b) Non-drained (FrameWindow): §61 still breaks the warm HeadsTargetProposal (argued).** In
addition, it breaks the *frozen* `ACHealing.report_follow` (Milestones/Statements/Healing.lean:81).
- report_follow's premises are HealthyRun, NetService, CatchRun, FrameWindow,
  max g 0 + 4Δ ≤ ts s₀, s₀+2k ≤ B.slot, and B.slot+1 ≤ N. There is no DrainedAt.
- Its conclusion asks, for *every* honest y at ts(Q+1)+2Δ, for a report R with Anc Q R.
- For y ∈ N, `toFG`'s source is the deepest domain node ⪯ a live fast-lock target of slot ≥
  slot(t)−2. N's only such lock is ⟨B,PENDING⟩: N's C-line confirmations have 4 < 5 and write no
  fast lock. So every N report is ⪯ B, Q ⋠ R, and the ∃ fails.
- This is exactly main's `seed` consumer: Proofs/Correct/Main.lean:135-158 feeds `seed` (and
  `kept`) into `acHealing_report_follow_of_earlySeed`. So the non-drained report_follow, and with it
  the seed, would be false. This needs A3's independent check.
- Caveat: the excluded drained ingredient might also be excluded in the window. If A3 finds that the
  FG step (B non-viable, C and E′ viable via old rows) is impossible under FrameWindow too, both
  claims fall.

**(c) Main's `seed` consumer is not under DrainedAt.** Main.lean:135-151 quantifies over HealthyRun,
NetService, CatchRun and FrameWindow, and feeds report_follow. So `heads_target_proposal_of_drained`
cannot replace it directly. The warm (non-drained) form is what report_follow needs, and §61, if it
survives (b)'s caveat, refutes it there.

### §63: lane E's `outage_restored_cast_extends` — no break found; the §50/§61 shapes are excluded or harmless

- *Presentation is harmless when the holder's anchor is ⪰ c := confirmedRead x T.* `present`
  changes only a final PENDING. A head strictly above c stays above c after presentation, a head
  equal to ⟨Y,PENDING⟩ = c becomes ⟨Y,EMPTY⟩ ⪰ c, and an anchor with a fixed non-PENDING status is
  never presented.
- *§61 before b₀ is excluded by the premise.* `PrefixKernel.voteLine`
  (Lemmas/Sleepy/Invariant.lean:379) asks every origin to be extended by every later honest HEAD
  before b₀. The holder origin ⟨B,EMPTY⟩ against the non-holders' FULL ballots violates it.
- *Residual risk, not a run:* after the outage, c ⪰ ⟨B,EMPTY⟩ while B's EMPTY side has lost
  viability. Under (3′) honest casters would then take the sole FULL, and v.target ⋡ c. §43's
  row-provenance argument (honest rows lie on c's line, so the st-side stays viable) closes this,
  provided honest confirmations after b₁ stay compatible with c. That is the induction E's proof
  carries.
- Recommendation for E: prove that the holder's live anchor stays ⪰ c (the lock carry), and use §43
  for domain persistence of c's status.

### §64: which §61 ingredient DrainedAt kills, whether FrameWindow kills it, and the guard versus the σ+1 split

**The killing step.** In the drained route, the status carry for the reset-high family is
`statusCarryStep_of_drained_resetHigh` (Compat/StatusDrained.lean:129). Its walk-domain part is
`statusDomainInput_of_drained_by` (Compat/StatusDomain.lean:79), with no named inputs. At N's first
slot-(σ+1) cast (StatusPrior vacuous for L = ⟨B,EMPTY⟩) it concludes `d ⟨B,EMPTY⟩`. That
contradicts §61's "EMPTY ∉ N's dq at σ+1". The proof builds an S-witness W on L's status side as
follows:
- `relay` / `line_stored_before_cast_freeze` together with `counted_held_early`: the counted honest
  supporter's block P (= B) is stored before the cast's freeze, so P ∈ S.
- `cast_rows_of_slot_start_proposal_by` with `attSourcedByLockBy_resetHigh` (supplied as `hA`): every
  honest FG row above the reset height that the cast store uses is sourced by a reset-family lock.
- `castWalkDomain`, `cast_left_entry_row` and `binding_child_on_entry`: the entry above P of any
  viable descendant has an honest row whose source lock K is comparable with L
  (`sourcesComparable_before`). So either the entry is ⪯ P, or K ⪰ L.target, and then the entry
  path leaves P through a child that binds L's status.
- So P is a viable head, or a child binding EMPTY is in viableTree S, and ⟨B,EMPTY⟩ ∈ d.
- **What dies is the FG ingredient.** §61 needs B non-viable, its viability coming only from C and
  E′, which are lifted by *old* rows, with hmax from an unrelated old branch. Under DrainedAt every
  honest row above the reset height has a reset-family source comparable with L. So heights cannot
  be raised off L's line, and C (FULL side) cannot be the only viable descendant. This is the drained
  analogue of §43/§52's row-provenance argument.

**FrameWindow + HealthyRun/CatchRun/NetService (Main.lean:135-158) does not kill it.**
- There is no attestation-provenance premise there. Rows above the window's heights may be pre-GST
  rows with arbitrary sources (§19, §39b), and FrameWindow only freezes hmax, top and J.
- CatchRun and NetService govern delivery, not row provenance.
- So the §61 FG setup (B at M−2, C and E′ at M−1 via old rows, hmax = M from an old branch, ¬top) is
  admissible in the window. §62(b) stands as argued: the warm HeadsTargetProposal and frozen
  `ACHealing.report_follow` fail without the guard. A3's check is pending.

**Guard versus the σ+1 split: both statements are right.**
- A3 is right that the guard does not remove the σ+1 split. That split comes from E′'s S-timing:
  in S at H, not at N.
- My claim "without L it converges" is about σ+2. E′ is then in every S, there is no anchor
  asymmetry, and the counts f = 4, e = 3, P = 7 give FULL everywhere (3′).
- With an honest proposal at σ+1, even the σ+1 split is harmless. Under the guard the H proposer
  sees e = 3 (faulty singles only) and f = 4 of 10, so FULL is ineligible and it takes EMPTY, Q on
  E′'s side. The N casters then have E′ ∈ S as an ancestor of the current-slot Q, take EMPTY by the
  same counts, and target Q.
- So under the guard the split lasts at most one slot, never meets an honest proposal on the wrong
  side, and writes no lock.

### §65: the full window prefix for §61 (A3's three gaps) — constructed (argued) on top of §39/§39b's no-seed regime

**Base (§39b, already reviewed by A3).** n = c = 10, honest h1–h7, faulty f1–f3, q = 7, Δ = 10,
k = fgSlots = 3, timeout > (N+1 − window start). The regime holds before GST and through the window
[ts s₀, ts N + 2Δ]:
- *FG state* (rows R1, R1′ and R3, Z, and E_Z, as in §39b).
  - Branch Z enters M by timeout, so hmax = M. The meet Φ₀ is at height M−2, with its M−2 entry
    E_m ⪯ Φ₀ justified, so hj = M−2, J = E_m, and top is false (hmax ≠ hj+1).
  - No fin quorum ever forms, so F = genesis in every honest frame.
  - The honest M−1 targets are spent (on E_Z), so no new honest quorum forms in the window.
  - hmax, top and F therefore stay constant (J is irrelevant since top is false). This is
    FrameWindow (Healing.lean:19-26).
- *Branches.* K1, K2 and K3 are EMPTY-binding children lines of Φ₀. Each carries R1 (the M−2
  justification rows on E_m), so each is at M−1 and viable (¬top: hj+1 = M−1 < M). Φ₀ is not
  viable, so the gate at Φ₀ is open.
- *Locks.* Only regular locks on ⟨Φ₀,EMPTY⟩ (score ≥ 7, while each K_i has ≤ 4). No K_i reaches ¾.
- *Steering.* §29c(c) boundary-timed faulty ballots keep the honest votes split 3/2/2 over K1, K2
  and K3 every slot.
- *No seed.* Every proposer in [s₀, σ+1] is faulty. Healthy says nothing about proposer honesty.
  There is no honest proposal in [s₀, s₀+k], so HeadsWindow:21-34's unanimous-seed exclusion does not
  apply. Main's section (Main.lean:135-158) has no prog premise.

**Gap (1): rows making C and E′ viable.**
- P0 is a faulty EMPTY child of Φ₀ and B (slot σ−1) is a faulty child of P0. Neither carries rows,
  so both stay at height M−2 (entry E_m) and are not viable.
- The faulty slot-σ proposer releases C (binding FULL at B), C′ (a bare second receipt) and E′
  (binding EMPTY at B). C and E′ each carry R1, the *same common old rows* the K_i used.
- Processing R1 on C's chain re-justifies E_m (q target rows, ¬previousHeightJustified, as for the
  K_i). So C enters M−1, and E′ likewise.
- So h(C) = h(E′) = M−1 and both are viable. Nothing changes the global hmax, hj, J or top.

**Gap (2): the honest walks reach B at σ, not the old viable branches.**
- At σ−1, B's line is not in any viable tree, so the honest votes stay 3/2/2 on K1, K2 and K3. The
  faulty seats vote one single ⟨B,PENDING⟩ each, delivered early and relayed, so every frozen view
  at σ is uniform.
- At the σ casts, every honest anchor is ⟨Φ₀,EMPTY⟩. The eligible children of Φ₀ are K1, K2, K3 and
  P0. P0 is now in viableTree S through B and C, since C is a current-slot block and viable.
- Scores: P0 3 (the faulty ballots extend ⟨P0,PENDING⟩), K1 3, K2 2, K3 2. Φ₀ is not a viable head,
  so the gate is open and the tie P0/K1 is broken by root. The faulty P0's content is ground so that
  P0.root < K1.root.
- So every walk goes to P0 and then to B (the only child, gate open, B ∈ viableTree S via C), and the
  fresh split at B proceeds exactly as in §61 slot σ (H presented ⟨B,EMPTY⟩, N on ⟨C,PENDING⟩).
- An honest walk can never stop at a non-viable node except at a PENDING origin (§48). That is why
  B can only be reached through the scores at the open gate. The faulty tie-break supplies this.

**Gap (3): cache stability through Q+1's 2Δ call.**
- No honest quorum is possible. H's and N's FG sources are ⪯ their live fast-lock targets
  (⟨B,EMPTY⟩, ⟨B,PENDING⟩, ⟨Φ₀,EMPTY⟩), all at height ≤ M−2. Their rows are at M−2 on E_m (already
  justified) or are M−1 timeouts on spent targets.
- With f = 3 < q, faulty rows alone do nothing. ep.timeout exceeds the window, so no timeout fires.
- So hmax = M, top false and F = genesis hold at every honest call through ts(Q+1)+2Δ = ts(σ+3)+2Δ.
- Viability is constant, so C and E′ stay viable and B stays non-viable.

**Slots σ to σ+3** are as in §61. At σ+1 E′ is in S at H only (released at freeze(σ+1)−ε). From σ+2,
H keeps L and votes EMPTY, and N votes FULL by counts (f = 4, e = 3, P = 7). Q = slot σ+2 is
proposed by a holder.

**report_follow (A3's argument, confirmed).**
- At Q only H's 3 ballots extend Q: below the 5 needed for a regular fast lock and the 8 for
  optimism. At Q+1 the 7 honest seats cannot reach ¾ with the faulty silent.
- N's ⟨B,PENDING⟩ lock (slot σ) is outside `toFG`'s `slot t ≤ l.slot+2` at σ+3. Slow locks do not
  source reports.
- So no N node has a timely report R ⪰ Q, and frozen `ACHealing.report_follow` (Healing.lean:81)
  fails in this run, which satisfies HealthyRun, NetService, CatchRun, FrameWindow,
  max g 0 + 4Δ ≤ ts s₀ and s₀+2k ≤ Q.slot.
- CatchRun: X-style withheld blocks are not needed. All honest-accepted blocks are relayed within Δ
  after GST.
- Status: argued, not mechanised. The FG base is §39b's construction, accepted earlier by A3. The
  new parts are the P0/B/C/E′ insertion and the root tie-break at Φ₀.

### §66: viability of an earlier read's line at a later healed cut (blocks b1, HealedReadCovers) — TRUE by row provenance (argued route (a)); no ballot control in [b.slot, m] is needed

**Setting.** Drained and healed (DrainedAt, Admissible). x is z's earlier ready read after d, with
¬ x ⪯ F_k. The question is whether x's beacon X has a viable descendant in z's frame at the later
ready cut k.

**Route: prove viability directly from FG row provenance**, the drained analogue of §43 and §52,
the same shape as `castWalkDomain` inside `statusDomainInput_of_drained_by`
(Compat/StatusDomain.lean:79). Do not go through ballots.
1. *A source above x.* `healedQ_of_nonfloor_read` (Outcome/ReadCoverage.lean:383) gives x ⪯ x′,
   where x′ is an effective reset source or a post-base confirmation of slot m.
2. *Every honest row above the reset height is sourced by a family lock.*
   `attSourcedByLockBy_resetHigh` (Compat/StatusCutBounded.lean:226) gives a bounded high-source
   lock K whose target is ⪰ the row's source block.
3. *Those sources are comparable with x.* `healedQ_compatible` (Compat/HealedSources.lean:513), via
   `resetSources_compatible` and `source_record_comparable` with `carriedOn_confLock_drained`, makes
   K.target comparable with x′.
   - If K.target ⪰ x′ ⪰ x, it is comparable with x.
   - If K.target ⪯ x′, then K.target and x both lie below x′, so they are comparable.
4. *Heights off x's line stay low.* Let h = h(X) in z's store at k. A chain enters height h′+1 only
   through a quorum on its entry at height h′. Each quorum has an honest row (f < q), whose source is
   comparable with x by step 3.
   - An entry at height h′ > h cannot be ⪯ X, since X is at height h.
   - So an entry above h on any chain is ⪰ x, which means it is on x's line beyond X.
   - So every block of height ≥ h+2, and every *entry* at height h+1, lies on x's line.
5. *X has a viable descendant.*
   - If hmax ≤ h, X itself is viable.
   - If hmax ≥ h+2, the block at hmax is ⪰ x by step 4 and is a viable head.
   - If hmax = h+1 and hj+1 < hmax, X is viable.
   - If hmax = h+1 and hj = h, then J is a justified entry at height h. Its justifying quorum's honest
     source is comparable with x, so J ⪯ X, since an entry at X's own height cannot be strictly above
     X. Hence J ⪯ X and X is viable.
   - That descendant extends F_k: F_k and x are comparable by G1.2 (`finalized_anc_of_safe`), and
     ¬ x ⪯ F_k, so F_k ⪯ X.
- So the witness for b1 is X, or the hmax block on x's line. The ballot conditions ("every
  horizon-honest ballot of slot ≥ b.slot comparable with b") are not needed. Viability is the
  conclusion, and it comes from rows, not ballots. If SC2's `laterWalk_of_line` requires the ballot
  form, its consumer should be restated to take viability (`HasViableDescendant` at k) instead.
- **Run invariant used:** honest-row provenance after the reset (`AttSourcedByLockBy` for the
  bounded high family), plus pairwise compatibility of that family with post-base records. Both are
  proved on the drained route. The rows z's store uses at k are honest rows signed by cutTime k ≤ z,
  which falls in the AttSourcedByLockBy range.
- **One check for the formalizer:** rows below the reset height. A low entry (≤ resetHeight) can
  only matter if h ≤ resetHeight. But x ⪰ ⟨B,PENDING⟩, B is above the reset seed
  (`height_lt_of_highAnchor`), so h > resetHeight, and every entry above h is above the reset height.

**(b) No breaking run found.** Frozen `HealthyReadPoint.healed` is not threatened by this gap. The
gap is one of proof route: ballot control in [b.slot, m] is missing, but viability does not need it.

**Stock comparison (from my reading; not re-verified line by line).** Stock Goldilocks closes read
coverage in the healed regime the same way: the FG/AC interface makes honest attestations sourced
by AC locks (stock's attestation-provenance lemma, mirrored here as `AttSourcedByLock`), and G1.2
together with "heights only rise on the honest lock line" gives the viable descendant. Stock has no
FULL/EMPTY split, so its step 4 needs only beacon ancestry. Here step 4 is also beacon-level, so the
status split does not enter.

### §67: Sleepy deadlineCast families (OH 5e371921c1, DeadlineCastSleepy.lean) — Q1 and Q2 both TRUE (argued); no FG safety needed

Premises: SleepyRun, ACServiceBefore at the horizon, AnchoredFrames, and the frozen Layer1 fields
EventSafety and SourceProvenance (used as lemmas). There is no f < n/3.

**Q1, cast-viable ⇒ proposer-viable for old heads X (slot ≤ k) of the proposer's tree.**
- *Store inclusion.* Every block the proposer holds at ts(k+1) is relayed to the caster before
  ts(k+1)+Δ (ACServiceBefore). Heights are a function of the chain. So hmax_c ≥ hmax_p and
  hj_c ≥ hj_p.
- *Case analysis on IsViable at the caster.*
  - h(X) ≥ hmax_c ≥ hmax_p: X is viable at the proposer.
  - h(X) = hmax_c − 1 and hmax_c > hmax_p: then h(X) ≥ hmax_p, so X is viable at the proposer.
  - hmax_c = hmax_p = h+1 and hj_c + 1 < hmax: then hj_p ≤ hj_c, so X is viable at the proposer.
  - hmax = h+1, hj_c = h and J_c ⪯ X. If hj_p < h, X is viable. Otherwise hj_p = h, and this is
    where stock uses FG safety (unique justified entry per height). Here instead:
    - AnchoredFrames anchors ⟨J_p,PENDING⟩ and ⟨J_c,PENDING⟩ below honest events x₁ and x₂ (or at
      genesis).
    - EventSafety makes x₁ and x₂ comparable, so J_p and J_c lie on one chain.
    - Two *entries* of the same height on one chain coincide, so J_p = J_c ⪯ X.
- *Breaking attempt that fails.* With f ≥ n/3 the faulty seats can double-sign and justify
  conflicting E1 and E2 at height h, with the proposer's J = E2 and the caster's J = E1. That makes
  E1 and E2 anchored below incompatible events, which EventSafety excludes. So a counterexample to Q1
  would first need an EventSafety violation.

**Q2, B viable at the caster, and no earlier-labelled event incompatible with B before the first
cast.** The argument is by induction on the first incompatible event.
- *Events of slot ≤ k−1 (regular at ≤ ts(k)+2Δ, or optimistic).*
  - The writer's supporter set A is visible at the slot-k freeze (§45b), and every honest frozen
    view's participants ⊆ the writer's held set (relay before the writer's regular).
  - So every awake honest slot-k cast enters x's line.
  - The (3′) status choice agrees: §52 shows x's status is in every honest domain under Sleepy
    before a first violation, so no presented-EMPTY gap arises.
- *Optimistic events of slot k:* ¾ actual, the same visibility.
- *The proposer at ts(k+1)* reads the slot-k ⊤ view. The honest slot-k ballots extend x, and Sleepy's
  committee clause (`committee_bound_capped`: ready honest > compromised in the committee) gives
  them > P_p/2 even with every faulty ballot counted.
  - So the proposer's walk passes x (the gate and status as above), and B ⪰ x.
- *B viable at the caster.*
  - By proposal_height (pre.hmax − 1 ≤ h(B), pre.hj < h(B)) B is viable at the proposer.
  - At the caster, hmax can rise only through rows of chains whose honest sources are ⪯ honest
    confirmations (SourceProvenance), all compatible with B by the above. So, by §43's row-provenance
    argument, any block at height ≥ h(B)+2 is ⪰ B, and a justified entry at h(B) is ⪯ B.
  - So B is still a viable head (or has a viable descendant). For B ∈ q.frame.viableHeads exactly:
    a descendant of B before the cast would be a current-slot block, and none other than B exists,
    because the proposer is honest and unique. So B itself is viable.

**Effect on statements.** No counterexample, so `SleepyReadInputs.deadlineCast` is not threatened.
The proofs need EventSafety and AnchoredFrames in place of FG safety.

**Stock comparison (from my reading, not re-verified).** Stock's Sleepy read path also has no
f < n/3. Its frame premise (stock's anchored frames) plays the same role: justified and finalized
anchors sit under agreed events. Stock has no FULL/EMPTY split. Q2's (3′)/domain step is
ePBS-specific and is supplied by §52.

### §68: lane E's outage Persists invariant — a proposed strengthening, preserved under one quantitative check on the Outage regime

E's checked in-window invariant (work/epbs-m4-e c79c0b0e55, Proofs/Correct/Persists.lean) is:

    Inv i := OutageHolderLine … a i ∧ ∀ k ≤ i, OutageLiveFastCompatible r a k

That is: retained-ready holders' actual ballots extend a, and live fast locks are compatible with a
at `.toFG` calls. Two pieces are open: (V) the actual-live veto comparator at the writer's first
regular call, and (S) the status/domain carry after expiry.

**Proposed Inv⁺ i** (all four parts quantify over events < i):
- (A) E's OutageHolderLine, unchanged.
- (B) *Live comparator at every honest AC call, not only `.toFG`:* ∀ l ∈ `AC.live sp (eraseState e.acPre)
  (eraseFrame ℓ.frame) t`, `CompatibleNodes r a l.target`.
  - This is downward closed along a target's line. A `live` or `unlock` clip is ⪯ the stored target,
    and if target ⪰ a then the clip and a are both ⪯ target, so they are comparable.
  - So it suffices to prove it for *stored* targets, which is what (B′) does.
- (B′) *Every honest confirmation event (regular result, vetoed or not, or optimistic selection) is
  comparable with a.* Stored targets are ⪯ such confirmations, or are carried clips of them.
- (C) *Every honest FG row's source is comparable with a.* By SourceProvenance the source is ⪯ an
  honest confirmation (so (B′) applies), or below F, or genesis.
- (D) *Status side.* If a = ⟨X,st⟩ is non-pending, then in every honest store X is a viable head or
  has a viable st-child. Heights only rise on lines comparable with a, so (C) and §43 give (D).

**Preservation.**
- (B′) at a new confirmation x:
  - A regular x has |A| > P/2 single supporters at the writer. An optimistic x has ¾c actual signers.
  - Outage includes `CommitteeSleepyOn θ` for every lookback δ ≤ η (Spec/Problem/Regimes.lean:295-306):
    in every committee, the η-retained honest seats exceed the rest.
  - With (A) (retained holders' ballots ⪰ a), A, or the ¾ set, contains a retained holder. Its single
    ballot is held at the writer, so x and a are both ⪯ that ballot's target, hence comparable.
  - Proviso: the retained holders' ballots must be in the writer's view. ACServiceBefore and
    PostStopService give that before b₀ and after b₁+Δ. *During* the outage (OutageNet only) a writer
    may lack them. See the check below.
- (C) follows from (B′) and SourceProvenance. (D) follows from (C) and §43, given f < q.
- (A) at a new holder cast follows from E's replay, now with (B) as the actual-live comparator at the
  cast's anchor, and (D) for the status choice.
  - Under (3′), when both statuses are viable, FULL needs a strict majority of votes. Retained holders
    (⪰ a) are a majority of the committee, so they decide the side. When only a's side is viable, it
    is taken.
  - This closes E's "critical test" (a ⪰ ⟨B,EMPTY⟩, ⟨B,FULL⟩ becomes visible, and EMPTY loses
    viability). EMPTY can lose viability only through heights raised off a's line, which (C) excludes.
- (V) is then (B) at the writer's first regular call. `effTarget` is not needed: (B) is about actual
  live clips, and it holds for them because it is downward closed.

**The one check that decides it: the FG quorum during the outage.** (C) and (D) need that no FG quorum
can form from sources incomparable with a. During [b₀, b₁] a non-retained honest node with a partial
view (OutageNet) can make a confirmation x′ incomparable with a, from its own small participant set,
and then sign rows sourced by x′.
- *Safe* if non-retained honest plus faulty < q = ⌈2n/3⌉, i.e. retained-ready honest ≥ n − q + 1
  overall (not just per committee). Then no off-line quorum exists, (C) and (D) hold, and Inv⁺ is
  preserved.
- *Breaking run, if the parameters allow* retained < n − q + 1: during the outage, non-retained honest
  plus faulty (≥ q) confirm x′ off a's line in partitioned views and sign quorum rows on x′'s line.
  Heights there pass a's line, a's status side (or X) loses viability, and after b₁ every restored walk
  leaves a. That would falsify frozen `OutageReadPoint.protection` as well, so I expect the Outage
  parameters to exclude it.
- E should check `EtaSleepyOn θ` (Regimes.lean:297-299): whether θ gives retained-ready honest
  ≥ n − q + 1 over the FG population, or only per AC committee. If only per committee, (C) needs an FG
  analogue: either a lemma that FG rows during the outage come only from retained signers, or a
  premise.

**§68b (E's reply).** E's two objections are accepted:
- θ = 1/2 compares the retained-ready set H with the charged union only, so it does not give
  H ≥ n − q + 1.
- (B′) at arbitrary transitional regular calls fails, because the denominator is the actual
  participants, which selective delivery or a restart can strip of holders.

So the target is the weaker invariant: (C) source provenance plus (D) viability, together with the
exclusion of the one conflicting live branch at the arming writer, via the fast half-committee and
¾ actual-holder witnesses.

**Stale-row quorum test: excluded by the contract numbers, with one check left.**
- `epbsContract` is `Params.standard 19 (4k+6) (4k−5) …` (Protocol.lean:20; Regimes.lean:111
  ordering: catchUp, lag, budget), with η = 12k+7.
- `OutageTimes` gives b₁ ≤ b₀ + budget·Δ = b₀ + (4k−5)Δ < b₀ + ηΔ.
- An FG quorum *off a's line* has no honest row signed before b₀: those rows have sources ⪯ events
  by b₀, which are compatible with a (PrefixKernel.origins and readOrigin, plus SourceProvenance).
  It has none signed after b₁+Δ either: service plus holder lines.
- So its honest off-line rows were all signed in [b₀, b₁+Δ], within one η-lookback of any endpoint
  in [b₁+Δ, b₀+ηΔ]. All those signers are charged at that endpoint. E's route (charged non-holders
  O < H and H + O ≤ n, so O < n/2 < q) then meets H.
- The remaining check is the faulty signers. A faulty validator could pre-sign rows and then not be
  "lookback-awake" at the endpoint. If faulty validators are charged at every endpoint (as faulty
  rather than as awake), the bound holds. If the charge only covers retained-faulty ones, stale
  faulty rows plus charged honest non-holders could reach q. E should read the charged-union
  definition (Basic.lean:191-194) for the faulty case.

**§68c.** E confirms that faulty signers are charged at every endpoint (Basic.lean:153-154: `retain d`
fixes `faultyAt` to `p.faultyAt d`). E's remaining worry is post-service rows from honest non-holders.
They do not need a general non-holder confirmation theorem:
- An honest FG row's source comes from `toFG`, which reads only *live fast* locks:
  `∃ l ∈ AC.live …, l.fast ∧ slot t ≤ l.slot+2 ∧ Extends x l.target` (Spec/AC.lean, `toFG`).
- A fast lock is either a regular f with c ≤ 2·score(f), or an optimistic ¾c selection.
- Either support set has ≥ c/2 seats. `CommitteeSleepyOn` gives > c/2 retained holders in the
  committee, so the two sets meet by counting alone, with no turnout assumption. The supporter's
  ballot is held at the writer by the definition of score or actual.
- So every honest row source, after b₁ as well as during the outage, is ⪯ a fast-lock target that is
  comparable with a. That is exactly the fast-witness case E already has, and regular non-fast
  confirmations never source rows.
- One proviso: the meeting holder must satisfy OutageHolderLine at that slot, i.e. be retained-ready
  at the committee's endpoint. That is the same qualifying-endpoint condition E uses.

**§66 stock cross-check (done; consistent, nothing to report).** Stock closes read coverage through
`healthy_current_record_viable_at` (Goldilocks Lemmas/Growing/Obligations/Healthy/CurrentChecks.lean:156,
on work/epbs-m4-base).
- A looked-up record that is not below F is put in the viable tree by
  `guarded_seed_ancestor_candidate_at_state_covered_at`. Its inputs are the record's compatibility
  with every high origin before b (`clean_source_compatible_high_origin_at`, these origins being the
  sources of honest high attestations) and the held reset seed (`reset_seed_held_at_read_at`).
- So the mechanism matches §66: attestation/row provenance plus compatibility gives viability.
  Stock does not use ballot control.
- Stock packages the height argument as one frame lemma ("compatible with all high origins and above
  the seed ⇒ ancestor candidate") rather than §66's explicit hmax/J case split. Its seed plays the
  role §66 gives to h(X) > resetHeight.
- An ePBS port of that frame lemma would serve b1 directly.

### §68c addendum (from E)

- **E's correction.** CommitteeSleepyOn bounds the *charged opponents* below the holders. It does
  not say holders exceed half of all assigned seats. The counting step of §68c should therefore
  read: every counted writer supporter is charged through its pool/seat proof, and opponents are
  fewer than half the assigned seats. E's intersection lemma already proves this.
- **E's state.** At 25548503c4 E proves `outage_fg_quorum_holder_of_charged` and
  `outage_cache_has_good_row`. Still open there:
  - good `toFG` provenance for the rows of retained holders;
  - a lower bound on the release time of bad honest rows;
  - for terminal EMPTY: the beacon is a viable head, or it has a viable child that binds EMPTY.

### §69: Sleepy `DeadlineReplayCompare` and the two open `DeadlineViable` conjuncts (OH 6c62e58ded, in base 8ebe0f25b9) — every conjunct TRUE by a Sleepy route (argued); no failing run. One healthy supplier *premise* (`hHalf`) is false under Sleepy.

**Setting.** The family's premises are SleepyRun (PSync 0, SleepyOn, and CommitteeSleepyOn with
θ = ½), ACServiceBefore at the horizon, and AnchoredFrames. The proposal Q has Q.slot = k+1, is
ready and held at ts(k+1), and the caster y is honest at ts(k+1)+Δ.

Three timing facts hold throughout:
- **The caster has joined.** It casts, so `AC.joined` holds: restartTime ≤ ts(k) (Spec/AC.lean:118,
  283). So every ACServiceBefore deadline toward y is at most max(t, ts(k)) + Δ.
- **The proposer has been awake since ts(k).** It is ready at ts(k+1) with catchUp = 19
  (Proofs/Correct/Laws.lean:23), so it is awake on [ts(k), ts(k+1)]. Its restarts come before that
  (`ready_restart_le`).
- **With g = 0, healthy timing carries over.** NetService's deadline `max(t, g) + Δ` and
  ACServiceBefore's `deadline r y j t Δ` agree. Every healthy timing argument below therefore ports;
  only the shape of the conclusion (ServedBy) and the awake/restart premises change. This is how OH
  ported score agreement (`headRelayRow_of_service`, `envelopeRelayAt_of_service`).

Shared new ingredients:
- **N1, honest majority of the caster's slot-k view.** In q.heads (cut freeze(k+1) = ts(k)+3Δ),
  the participants who stay honest through d outnumber the others, and each holds one ballot.
  - Every member ready at ts(k)+Δ casts (`ready_seat_casts`).
  - Its ballot reaches y before ts(k)+2Δ < freeze (y has joined).
  - `committee_bound_capped` (ReadMajority.lean:53) supplies the count.
  - So this is `read_majority`'s argument at the caster instead of at a ready reader. Readiness of y
    is not needed, only that it has joined.
- **N2, the proposal extends earlier honest confirmations (§67 Q2).** Every honest confirmation x
  with batch slot ≤ k−1, and every honest optimistic confirmation of slot k, satisfies:
  - every honest slot-k HEAD extends x (`SleepyReadInputs.headExtends` when batch < k; N3's quorum
    when x is optimistic at slot k);
  - the proposer's walk passes x, by N1-style majority in its ⊤ view;
  - so ⟨Q,PENDING⟩ ⪰ x, and the proposer's walk tip ⪰ x.
  - **Caveat.** headExtends is a sibling field of `deadlineCast` in SleepyReadInputs. If headExtends'
    supplier uses deadlineCast, the two must be proved in one strong induction over slots, as
    `deadlineCast_of_sleepy` already does over cast events.
- **N3, the relayed ¾ quorum.**
  - Let x be an honest optimistic selection of slot k, made at writer w at t < ts(k)+2Δ
    (Spec/AC.lean:236).
  - Its ¾c singleton supporters were admitted by w before t. ACServiceBefore delivers them to y
    before t+Δ < freeze(k+1).
  - At y, each supporter seat either still holds one ballot ⪰ x, or equivocates. The walk's score
    is wildcard (`score … true`, Spec/ForkChoice.lean headWalk), so an equivocator still counts for
    every node.
  - So at y, score(⪯ x) ≥ ¾c, a rival sibling scores ≤ c − ¾c + f_eq, and f < c/2 under
    CommitteeSleepyOn. That gives both a strict lead and a strict majority of participants (≤ c).
  - **Breaking attempt that fails.** Try to make x's quorum seats equivocate at y so that x loses
    its majority there (c = 100, 40 faulty, honest 35 on D and 25 on E). Wildcard credit keeps
    score(D) = 75 > 50 and score(E) = 65 < 75.

**DeadlineReplayCompare, conjunct by conjunct** (numbering as in DeadlineCastSleepy.lean:213).

- **R1 `CastLiveBelow` — (a).** Use `castLockLines`' decomposition (CastLockLines.lean:561), with two
  supplier changes.
  - *`hHalf` is FALSE under Sleepy as a premise.* It charges at the horizon. Run: committee of slot
    Q.slot with c = 10, 6 honest and ready, 4 faulty. Long after the slot, 2 more members are
    compromised; Sleepy allows this, with other validators keeping the global clause. Then 2·6 ≥ 10.
  - *The same-slot lines don't need it.* A slot-Q.slot lock of the witness comes from a ¾c
    optimistic quorum. Faulty seats *at the cast time* number < c/2 by the committee clause, so the
    quorum contains an honest earlier same-slot cast, which targets ⟨Q,PENDING⟩ (hcasts). Fix: give
    `sameSlotCastLock_below` the look-ahead charge of `committee_bound_capped`.
  - *Older lines.* A stored older lock target ⪯ an honest confirmation (stored-lock provenance), and
    by N2 that confirmation is ⪯ ⟨Q,PENDING⟩. This gives *raw* `FastLocksComparable` and the slow
    analog with no window carry.
    - By `keptDemotedLockBelow_of_raw` it would also give KeptDemotedLockBelow. I only note this;
      that input is left to fradamt.
    - Under Sleepy §52 also makes raw = effective before any first violation.
- **R2/R3/R4 (prefix: status along the path, child lead, status at the anchor) — (a).** Use
  `deadline_prefix_of_cover` (Transfer/DeadlinePrefix.lean:57).
  - Here ap is the proposer's *anchor* (Spec/AC.lean:203, `some (a, inDomain)`), not its walk head.
    It is ⟨F_p,PENDING⟩ or a post-unlock live clip, so it is ⪯ a stored target ⪯ a confirmation x.
  - *Batch(x) ≤ k−1.* The cover is N1, and hCarry (every horizon-honest slot-k HEAD ⪰ ap) comes from
    headExtends on x. This ports `deadline_prefix_honest_cover_of_service`
    (`castViewMajority_above_of_service` → N1).
  - *x optimistic at slot k* (the healthy route's named `hSame`). The cover is N3 (the relayed-quorum
    branch).
  - *ap = F_p.* AnchoredFrames puts ⟨F_p,PENDING⟩ ⪯ some event x, then one of the two cases above.
  - Status domain: §52 (the status of x is in every honest domain under Sleepy).
  - FULL readiness on the line: `DeadlineCastWitness` (`cast_fullLine_ready` shape).
  - **Breaking attempt that fails.** Honest slot-k HEADs split by an equivocating slot-k proposer
    (D early to everyone, E late to G2). This produces a tie *at the proposer's walk*, but R3 only
    covers the segment aq → ap below the anchor, where N1/N3 give strict leads.
- **R5 (fresh FULL, slot k, direct PTC majority ⇒ dp FULL) and R7 (dq EMPTY ⇒ dp EMPTY) — (a).**
  Port `deadline_splits_of_castState` (Transfer/FullParentReady.lean:396).
  - R7's readiness is network-free (`proposalRead_childReady`).
  - R5 needs `freshFull_proposalReady` / `proposalRead_ready_sharp` with ACServiceBefore in place of
    NetService. Its premises become: g := 0, hrs from `ready_restart_le`, and hAwake from catchUp
    19 ≥ 4.
  - Structural premises (hShare, hViable, hRawS) come from the OldTree / Viable(5a) / ScoreAgree
    families, as OH's `deadlineScoreAgree_of_oldTree` takes Mem and OldTree.
- **R6 (older split, OlderFullWins ⇒ ReadyPayload at P) — (a).** Port `olderReady_of_warm`
  (Healing/Report/HeadsSupply.lean:42).
  - `CommitteeHonestHalf` is unavailable. Replace it with N1: the gate's f counts wildcard, and
    f > |P|/2 > |others|, so some honest-through-d participant holds a single ballot ⪰ ⟨C,FULL⟩.
  - That honest slot-k ballot had FULL-line readiness at its cast
    (`payloadSample_of_emittedFull_honestCut`).
  - The envelope is relayed to the proposer by ts(k)+2Δ, and ServiceR samples by ts(k)+3Δ < ts(k+1).
    This is `earlier_full_ready_for_cast`'s argument (Sleepy/EarlierFullReady.lean:324) at the
    proposal read instead of at a cast.
- **R8/R9 (PTC both ways) — (a).** Port `deadline_ptc_of_tick` (Transfer/Refined.lean:2916):
  `frozenPtc_premise` and `livePtc_premise` with ACServiceBefore.message. Admits are relayed
  (SendOrAdmitAt).
  - hrj: y has joined, so restartTime ≤ ts(k).
  - hri: `ready_restart_le`.
  - Timing (frozen direction): a PTC vote stamped at y before freeze(k+1) is served at the proposer's
    PTC-consuming entry before ts(k+1), and the proposer is joined there.
  - Live direction: P's slot-k pool is served at y before ts(k+1)+Δ.
  - The healthy-only step `deadline_cast_is_tick` needs a Sleepy version: a joined caster that is
    honest at ts(k+1)+Δ casts at its duty tick. A restart after ts(k) would contradict joining.

**DeadlineViable, the two open conjuncts.**
- **Parent viable at the caster — (a), F2's route with two checks.** Use
  `parent_mem_viableHeads_of_line` (Service/SharedViable.lean:138) with Hs = horizon-honest seats
  and H = 0.
  - hq: SleepyOn at the horizon gives faulty < ready-honest, hence < n/2 < q = ⌈2n/3⌉.
  - hT: every honest FG attestation's target is the attester's toFG output, which is ⪯ an honest
    confirmation (OutputProvenance). By N2 that target is ⪯ ⟨Q,PENDING⟩, hence comparable with Q.
  - hslot: nothing of slot > k+1 exists at the cast, and Q is unique at slot k+1.
  - hF: F_y is anchored ⪯ an event ⪯ Q (N2), and F_y ≠ Q.
  - **Check:** `hh : 1 ≤ h(R)` fails when R is at FG height 0 (genesis-height parent, early slots).
    That case needs a separate argument, e.g. hmax ≤ 1 directly.
- **Proposer walk tip resolved, or EMPTY-viable — (a).**
  - The tip is ⟨R,PENDING⟩ only if ⟨R,EMPTY⟩ ∉ domain, i.e. R ∉ viableHeads and R has no viable EMPTY
    child.
  - By N2 every honest confirmation is ⪯ the tip, so every honest row source is ⪯ R
    (SourceProvenance).
  - §52's height argument then gives hmax ≤ h(R)+1 (descendants of R are single steps) and J ⪯ R.
    So R ∈ viableHeads and the second disjunct holds.
  - **Lemma needed:** a "line tip is a viable head" variant of `parent_mem_viableHeads_of_line` that
    allows single-step descendants of R (§52). The healthy `deadline_proposer_resolved_or_empty` does
    not port.

**Summary for F2.**
- No conjunct fails. The FrameWindow and network suppliers are replaced by N1 (caster-view honest
  majority), N2 (§67 Q2 plus headExtends), N3 (relayed ¾ quorum with wildcard credit), and
  ACServiceBefore ports with joined/ready timing.
- Do not reuse `castLockLines`' `hHalf` or `olderReady_of_warm`'s `CommitteeHonestHalf`: both charge
  at the horizon, which Sleepy does not bound.

**§69 correction (after F2's Q1 mechanisation at work/epbs-m4-h-readext f5d57f1692).**
- The cast frame is the mid-event call store, which AnchoredFrames does not anchor.
- So the steps above that put the caster's F or J under an event "by AnchoredFrames" (the hF
  premise of the parent-viable route; the ap = F_p case of R2–R4 is the proposer's own read and is
  unaffected) must go the way F2 did Q1. A justified or finalized entry at height ≥ 1 is named by a
  horizon-honest attestation (`J_honest_att`). That target is ⪯ its attest-time lock's anchored
  event, and N2 / EventSafety finish the step.
- At height 0 (genesis) the step is trivial.
- Generic tool: `ProtocolBlocks.isViable_of_relay_targets` (ProtocolBlocks/Lemmas/Healing/FG/RelayViable.lean).

### §70: an optimistic slot-s confirmation x and the next honest proposal C — C ⪰ x HOLDS (argued); C-inv's 8-seat split is not a counterexample

**The threshold is absolute** (Spec/Confirmation.lean:37):
`3·committeeSize ≤ 4·|actual Φ {V with held := V.support} x|`, with committeeSize = min(n, headSeats)
(Spec/Family.lean:47).
- `actual` counts the distinct signers of resolved held ballots extending x.
- So OH's worry does not apply: no small view reaches ¾. Let A be the actual set, |A| ≥ ¾c, held
  at the honest confirmer w at t_opt < ts(s)+2Δ (Spec/AC.lean:236).

C-inv's observation is right that honest ballots alone need not extend x. Take c = 8 with 5
honest and 3 faulty, and A = 3 honest + 3 faulty. Then 2 honest seats vote elsewhere, and
"every honest slot-s HEAD ⪰ x" is false. The proposer's walk passes x regardless. The chain:

1. **Every A ballot reaches the proposer p.**
   - w is honest and admitted each A ballot, which is a `SendOrAdmitAt` (Statements/NetService.lean:48).
   - `ACServiceBefore.message` serves it at p's PTC/HEAD-consuming entry at ts(s+1). The deadline is
     max(t_adm, lastRestart_p) + Δ ≤ ts(s)+3Δ, since p is ready with catchUp 19, so it has no recent
     restart.
   - The served form is `RetainedBefore … = Pool.counts` (Statements/Service.lean): p holds that
     ballot, or a pair of distinct slot-s ballots from the same seat.
   - `Pool.receive` keeps up to 2 ballots per (slot, seat) (Spec/Ballots.lean:46). If the relayed
     ballot is dropped, it is because two others are held, which is again a pair.
2. **A faulty A seat cannot vote against x toward p.** A different ballot shown to p makes a pair
   with the relayed x ballot.
   - The walk's scores are wildcard: headWalk uses `score … true`, and chooseStatus/olderStatus
     use `votes.score … true` (Spec/ForkChoice.lean). `Declaration.score` credits a seat with two
     held ballots for every node.
   - So **every seat of A counts for every node ⪯ x in p's ⊤ view**. That needs x's line to be
     resolved at p: the blocks come through `ACServiceBefore.relay` from w, which held them because
     `actual` requires the target to be in Φ.tree.
3. **Participants ≤ c.** `participants_seats` (SleepyRows/ReaderBatch.lean:562) and
   `Compat.seated_atCut` give that.
4. **Strict leads.** Let E_A be the seats of A that equivocate at p. They are faulty by ts(s+1).
   - committeeAhead = 5 (Statements/Protocol.lean:25), so the committee clause at the duty
     ts(s)+Δ charges compromise through ts(s)+6Δ ≥ ts(s+1). By `committee_bound_capped`
     (ReadMajority.lean:53), faulty < ready-honest, hence E_A ≤ faulty < c/2.
   - *Child step toward x:* score ≥ |A| ≥ ¾c > c/2 ≥ P/2, which is the majority gate of
     headWalk. A rival sibling scores ≤ (P − |A|) + E_A < |A|, because 2|A| ≥ 1.5c > c + E_A.
   - *Status splits on x's line:* the side of x scores ≥ |A| and the other side ≤ P − |A| + E_A < |A|.
     - Fresh split: e < f, or f < e, decides it.
     - Older split: FULL needs e ≤ f, which is impossible when x is via EMPTY. When x is via FULL,
       2f ≥ 2|A| > P and e < f.
   - The domain/viability of x's line at p comes from §52 / the DeadlineViable route (§69).
   - In C-inv's numbers: score_x ≥ 6 > 4, rival ≤ 2 + 3 = 5 < 6, and 12 > 8 + 3.
5. **The proposer's anchor is comparable with x.** ap ⪯ an honest event y (AnchoredFrames or a lock
   provenance), and `sleepy_eventSafety` (Sleepy/CastCarry.lean:2061) makes y and x compatible,
   hence ap and x comparable.
   - If ap ⪰ x, done.
   - Otherwise the walk from ap passes x by step 4, so C ⪰ x.

**Consistency with `sleepy_eventSafety`.** There is no tension. The run "x confirmed, C ⋡ x" is
excluded by the count above. EventSafety concerns confirmation events, not HEADs, so it would not by
itself rule out a conflicting HEAD; the count does the work.

**Consequences.**
- Neither `SleepyReadInputs.deadlineCast` nor any frozen statement is threatened.
- The induction in OH's `deadline_events_compatible` should use the count in step 4: |A| relayed
  with wildcard credit, against P ≤ c and E_A < c/2. It should not use an honest-only count of
  extenders, which is what C-inv's run defeats.

**§70b (narrowed to OH's `olderEvent_cover_of_sleepy` S-cover, header 59b924e03c).**

*(i) The relay-and-count argument holds. A faulty supporter cannot show the proposer a conflicting
ballot without being counted as an equivocator.*
- The honest confirmer admitted the supporter's ballot v. `ACServiceBefore.message`
  (SendOrAdmitAt) serves it at the proposer's consuming entry as `RetainedBefore = Pool.counts v`.
  That means v is held, or two distinct slot-s ballots from v's seat are held. This dichotomy is
  exactly the S-cover's split into extender or equivocator.
- `Pool.receive` (Spec/Ballots.lean:46) holds at most 2 ballots per (slot, seat). It rejects a
  ballot only when it is already held, or when 2 others are already held.
  - So a conflicting ballot w shown to the proposer either sits beside v (a pair), or v was
    rejected because w and w′ were already held (a pair).
  - A single conflicting ballot can never displace v.
- Two other conditions also hold:
  - The receive window `v.slot ≤ slot t ≤ v.slot+1` accepts slot-s ballots at any proposer call in
    slot s or s+1.
  - `restart` clears `heads` (Spec/AC.lean:410). The proposer is ready at ts(s+1) with catchUp 19,
    so it has had no restart since ts(s+1)−19Δ (`ready_restart_le`).
- The supporters' targets also reach the proposer: they are relayed by `ACServiceBefore.relay` of
  the confirmer's acceptances, by the same deadline.

*(ii) The timing is guaranteed for every optimistic event.*
- The only optimistic events come from `AC.optimistic`/`optimisticSelect`, whose guard requires
  t < ts(s)+2Δ with s = slot(t) (Spec/AC.lean:236, Spec/Confirmation.lean:40). The optimistic
  tally records slot s = slot(t).
- Every supporter ballot was admitted at t_adm ≤ t. The proposer's deadline is
  max(t_adm, lastRestart_p) + Δ < ts(s)+3Δ < ts(s+1).
- So the confirmation is more than 2Δ before ts(s+1), more than the 1Δ the argument needs.
- The confirmer is honest at its event, and hence at its earlier admits, by `faultyAt_mono`.
- There is no late-confirmation run. `deadlineCast` and the frozen statements are unaffected.

### §71: `RecentHealedLockDomain` (D3 349a1bd885, Healing/Outcome/HealedReadCovers.lean:74) — the read clause and the EMPTY case hold; the **call clause is FALSE for a FULL step of x**; the cover itself survives, so only the decomposition is affected

**Statement.** There is a seed lock of slot m at y's cut e+1 with x ⪯ seed.target. The clause then
requires two things:
- *(calls)* At every AC call j ∈ [e+1, k) whose cut finality does not cover x, if some
  `{seed with target := w}` with x ⪯ w is in the call's pre-locks, then `AC.domain … x` holds.
- *(read)* At the ready read k, `AC.domain … x` holds.

`AC.domain x` (Spec/AC.lean:131) requires B ∈ viableTree with B.root = x.root, and:
- if x is FULL: `ReadyPayload B A.holds A.sampled`;
- if x is FULL or EMPTY: B ∈ viableHeads, or a viable child binding x.status.

**Run (FULL step, drained, after the reset cut).**
1. X has slot m−1. The faulty builder releases X's envelope at ts(m)−δ only to the slot-m proposer
   and the committee. The payload is available from ts(m)−δ (SampleSound/ServiceR). δ exceeds the
   sampling latency.
2. The honest slot-m proposer samples X by ts(m) and proposes B_m, binding X FULL. B_m is the
   unique proposal, so it is `fullBound` and `freshFullReady` is waived.
3. Honest voters sample X, then cast early at ts(m)+ε (tryHead, Spec/AC.lean:283–290: early when
   B.slot = s and `ready H`).
4. The adversary delivers those casts to y within ε, and delays the relays of X's envelope to y by
   the full Δ. y holds no envelope of X before ≈ ts(m)−δ+Δ, so it samples after that.
5. At ts(m)+2ε (event e), y's `optimisticSelect` selects q = ⟨B_m,PENDING⟩ on ¾c actual signers.
   Its threshold has no payload or domain condition (Spec/Confirmation.lean:37). The lock
   ⟨q, m, fast⟩ is stored.
6. y's next AC call j = e+1 is another HEAD message at ts(m)+3ε < its sample of X.
   - The pre-locks contain the seed with w = q ⪰ x := ⟨X,FULL⟩.
   - F is older, so the finality guard does not hold.
   - `AC.domain x` needs ReadyPayload X at y, which is false. **The call clause fails.**

**Why the cover survives anyway, so HealthyReadPoint.healed is not threatened by this run.**
- Each call rewrites the stored locks through `live`: the deepest domain node ⪯ the stored target.
- The stored target is q = ⟨B_m,PENDING⟩. A PENDING node needs only B_m ∈ viableTree; no payload is
  needed. Its viability at later drained calls is §66's row provenance (healedLine_viable /
  HealedOpening).
- So the live clip stays q ⪰ x, and the seed keeps covering x.
- At the read k (later than ts(m)+6Δ), y holds X's envelope and sample:
  - the relayed envelope arrives by ts(m)−δ+Δ and the sample follows within Δ;
  - there are no restarts after GST in the drained/healthy regime, and envelopes and observations
    only grow.
  - So the read clause holds for FULL x.
- Even a FULL q (q = ⟨X,FULL⟩ selected with no slot-m block) gives no break.
  - Honest slot-m ballots ⪰ ⟨X,FULL⟩ are cast at the deadline (B.slot ≠ s, so no early cast).
  - FULL at a fresh split needs receipts before freeze(m) = ts(m−1)+3Δ, so y samples by
    ts(m)+Δ ≤ t_opt.
  - An older split chooses FULL either by majority, which with CommitteeHonestHalf means an honest
    FULL voter of slot m−1 who was ready a slot earlier, or as the sole viable child. In the second
    case honest rows on C's line put ⟨X,FULL⟩ in an honest confirmed ledger earlier.
  - Either way y is ready before t_opt.

**EMPTY x.**
- `AC.domain ⟨X,EMPTY⟩` needs X ∈ viableHeads, or a viable EMPTY child (B_m, if it binds EMPTY).
- In the drained regime honest row sources are ⪯ honest post-reset confirmations or reset sources,
  all compatible with x (§66, §52 heights). So heights rise only on x's line:
  - X stays a viable head (hmax ≤ h(X)+1, J ⪯ X); or
  - the EMPTY-side child on x's line is in viableTree.
- A faulty FULL child of X cannot gain a justification, because faulty < q.
- The same holds in D3's "same-root finalized PENDING" case (F.root = X.root, x FULL or EMPTY):
  the clause applies, and the same arguments give the domain.

**Fix.** Weaken the call clause to what `live` actually needs: "∃ x′ with x ⪯ x′ ⪯ w and
`AC.domain … x′`".
- `deepest` then returns a node ⪰ x′ ⪰ x, because domain nodes ⪯ w lie on w's chain.
- Supply x′ as the PENDING node of the stored target's beacon (q itself), via §66 viability.
- Keep the read clause for x itself. It holds by readiness by the read time plus the EMPTY argument.

The healedHeadCovers_of_recent_lock consumer (ReadCoverage.lean:346) needs to be checked against the
weakened clause. I have not read its proof.

**§71 addendum (after reading the consumer).**
- `healedHeadCovers_of_recent_lock` (ReadCoverage.lean:346) feeds `calls` into
  `logged_call_keeps_healed_lock`, which keeps the lock above x and needs `AC.domain x`. So
  weakening the clause also means generalising that step to some x′ with x ⪯ x′ ⪯ z.
- In D3's instantiation x is the read value `confirmedReadAtCut r y j`, so the failure needs that
  read value to be a FULL strict prefix of the selection.
- The cases where the clause holds:
  - x = q (PENDING): the domain needs only viability (§66).
  - x = q = ⟨X,FULL⟩: y is ready before t_opt, by the timing above.
- So the decomposition is safe if x is pinned to the selected record's own node, rather than any
  high prefix. Otherwise use the weakened clause.

**§71 resolution.**
- D3 took fix (b). Each call supplies an in-frame domain point a with x ⪯ a ⪯ the stored target.
  Replay at a, followed by transitivity, keeps x covered.
- The final read still requires the domain at x itself. That case holds, by readiness at the read.
- D3 reports that its focused check passes and its fast gate is running.
- Still open: does the §71 trace produce a FULL strict prefix at a later ready cut? `AC.refinedTip`
  bounds by both latestConfirmed and outputHead. This no longer matters for soundness.

### §72: `WarmWindowInputs.walkHeadLines`, same-slot branch (statement at recon-cand c8d20b1105, HeadsWindow.lean:125) — FALSE in both the early and the same-instant case; only the decomposition is affected (argued)

**The clause.** Take a cast a (slot s, at the deadline, not early) with walk input U. For an
unexpired L ∈ U.locks with aq ⪯ L.target, the first disjunct requires every x ⪯ L.target to satisfy
dq x. The second disjunct is an EMPTY target only, so it does not apply to a PENDING target. Here
dq is the voter walk's `inDomain` (Spec/AC.lean:203). For a fresh FULL edge x = ⟨P,FULL⟩ with
P.slot+1 = s it contains:
- `AC.domain x`, which includes ReadyPayload P;
- `freshFullReady s x`: either `fullBound` (a unique slot-s proposal binds P FULL), or block,
  envelope and observation receipts before freeze(s) = ts(s−1)+3Δ.

**Run (healthy warm window; c = 12, 2 faulty seats, honest G1 = 7 and G2 = 3, with a ∈ G2).**
1. The slot-s proposer is faulty and equivocates. It sends C, binding P FULL, to G1. It sends C′ to
   G2 as well as C (relayed).
2. P's faulty builder releases P's envelope at ts(s)−δ with δ < Δ. That is after freeze(s) = ts(s)−Δ.
   It goes to G1 only; G2 gets it by relay at ≈ ts(s)−δ+Δ.
3. G1 sees C as unique, so it is `fullBound` and the freeze receipts are waived. G1 samples P and
   casts ⟨C,PENDING⟩ early at ts(s)+ε (tryHead's early branch: B.slot = s and `ready H`). The 2
   faulty seats also vote ⪰ C. That is 9 = ¾c.
4. a receives these 9 ballots by ts(s)+2ε. `optimisticSelect` has no domain or payload condition,
   so a selects ⟨C,PENDING⟩ and stores L = ⟨⟨C,PENDING⟩, s, fast⟩.
   - CastLockOrigins' same-slot disjunct holds, with b = a G1 early ballot and L.target ⪯ b.target.
5. At a's deadline cast (ts(s)+Δ, before a samples P):
   - `live` uses plain `AC.domain`. ⟨C,PENDING⟩ needs only C ∈ viableTree, so L survives unclipped
     and aq = ⟨C,PENDING⟩ = L.target.
   - But dq ⟨P,FULL⟩ fails: a saw C′, so it is not `fullBound`; the envelope came after the freeze;
     and ReadyPayload P does not hold.
   - The first disjunct fails, and the second (EMPTY target) does not apply. **The clause is false.**
6. In the same run a's own HEAD retreats. P is unsampled, so a uses the deepest ready node
   ⟨P,PENDING⟩, which `present` turns into ⟨P,EMPTY⟩. This is the deadline retreat, the same
   mechanism as §50/§53.
- *Same instant.* Let G1 cast at the deadline instant instead of early, with zero delay to a. Then
  G1's uniqueness and readiness still do not transfer to a's state, and the same failure follows.
- *Clip.* The clip (`live`/`deepest` over `AC.domain`) keeps ⟨C,PENDING⟩, so it does not help. The
  missing part is the fresh-FULL and readiness part of `inDomain`, which `live` never checks.

**Frozen statements: none broken that I can see.**
- a's ballot ⟨P,EMPTY⟩ is presented in a's domain: P is a viable head. So `walkHeadViable`'s
  conclusion (the presented head or a current-slot child is viable) plausibly holds. Only the route
  through hLines fails.
- The slot-s proposer is faulty, so no HeadsTargetProposal claim is at stake.
- The next honest proposer sees ≥ ¾c ⪰ C with wildcard credit (§70) and samples P by ts(s)+2Δ, so
  it extends C. a's same-slot confirmation stays safe.
- `headExtends` concerns later slots only.

**Stock comparison.** In stock Goldilocks's warm window the walk domain is the viable tree, with no
status or payload readiness. A lock line is in the domain once its beacon is viable, so the clause
is trivial there. The gap is ePBS-specific: `freshFullReady` and `ReadyPayload` are in dq but not in
`live`'s `AC.domain`.

**Fix options for D4 and A.**
- (i) Restrict the clause's "∀ x ⪯ L.target, dq x" to x ⪯ the deepest node of L's line that is ready
  at a, i.e. the node tryHead retreats to. Then prove walkHeadViable for the retreated presented
  head separately: P is a viable head, by the §52 heights.
- (ii) Add a third disjunct: L.target ⪰ ⟨P,FULL⟩ with P.slot+1 = s and ¬`freshFullReady` at a, and
  dq holds below ⟨P,PENDING⟩.
- In both, the early-b route (`voter_domain_below_current_head`) needs, on *a's* state, that the
  current block is the unique proposal and that the FULL line is ready. Neither follows from b.

**§72b (D4's correction, base c8d20b1105).**

*The unsampled-P step of §72 is invalid.*
- `walkHeadReceipts` (Compat/WalkHeadReceipts.lean:257) gives ReadyPayload B on the emitting state
  for every FULL-binding edge B → C of the cast frame. Underneath, a block binding its parent FULL is
  admitted only once the node is ready for the parent's payload (`run_fullParentsReady`).
- C ∈ a's frame, and C FULL-binds P, so a has sampled P before admitting C. a's HEAD does **not**
  retreat to ⟨P,EMPTY⟩. Steps 5–6 of §72 are withdrawn as stated.

*The variant is a valid run, and hLines still fails.*
- The run is the same, except: P's envelope reaches a by relay at τ ∈ (freeze(s), ts(s)+Δ). a
  samples P and only then admits C; G1 delivers C to a after that. Nothing forces the envelope
  before freeze(s), since the builder is faulty.
- At a's deadline cast:
  - The anchor is aq = ⟨C,PENDING⟩. This is lock L, and `live`'s plain `AC.domain` keeps it, since
    C ∈ viableTree.
  - dq aq holds: the node is PENDING, C is a current-slot block so C ∈ S, and `freshFullReady` only
    constrains FULL nodes.
  - dq ⟨P,FULL⟩ fails at the `freshFullReady` conjunct of `inDomain`. a is not `fullBound`, because
    it holds C′ and so `uniqueProposal` fails. Its envelope receipt is after the freeze.
  - So the first disjunct of the hLines clause (∀ x ⪯ L.target, dq x) is false. The second disjunct
    (an EMPTY target) does not apply. **hLines fails in a valid run.**
- The walk itself is fine.
  - headWalk starts at the anchor beacon C. `chooseStatus` gives PENDING (slot ≤ C.slot), and C has
    no children, so H = ⟨C,PENDING⟩.
  - tryHead's `ready H` holds: P was sampled with observation u < deadline.
  - a presents ⟨C,PENDING⟩ (keepPending, since the beacon slot is s). That node is viable and in dq.
  - So `walkHeadViable`'s conclusion holds. D4 is right that raw H = C is viable and presented, and
    the only problem is that hLines asks for more than the walk uses: it requires dq at strict
    ancestors of the anchor, which neither the walk nor its head need.

*D4's narrower statement.* Anchor membership only, i.e. dq aq, plus whatever walkHeadViable consumes.
That is consistent with both §72 runs: dq aq holds in the valid variant, and the withdrawn version
is not a run. I will check D4's exact statement when it arrives.

**§72c: D4's `walkHeadAnchor` (c8d20b1105 quantifiers; suffix
`aq ≠ ⟨F,PENDING⟩ → dq ⟨aq.root,PENDING⟩ ∧ (aq.status = .pending ∨ dq aq)`) — FALSE. Both conjuncts
fail in valid same-instant runs; `walk_beacon_viable_or_gate`'s conclusion still holds in both.**

*Mechanism: selection and cast in one call.*
- `onMessage := tryHead (optimistic (receive …))` (Spec/AC.lean, `epbsAC`). Suppose y receives
  same-slot ballots emitted at earlier events of time ts(s)+Δ, delivered with zero delay. At
  t = ts(s)+Δ, `optimistic` writes a slot-s fast lock, and `tryHead` then casts in the same call,
  because `t < deadline` is false.
- The lock satisfies CastLockOrigins' same-slot disjunct (b at k < j, the same instant).
- `unlock` leaves it (slot s ≥ batch s−1). `live` checks only plain `AC.domain` over Φ.tree, so the
  anchor aq is the selected node.

*Run A — a fresh FULL anchor fails `dq aq`.*
1. The slot-(s−1) block P reaches every node before freeze(s) = ts(s)−Δ. P's envelope reaches the
   honest voters G before freeze(s), but reaches y only by relay in (freeze(s), ts(s)+Δ). y samples
   P before ts(s)+Δ.
2. The slot-s proposer is silent, so there is no unique proposal and no current-slot block.
3. Honest voters cast ⟨P,FULL⟩ at their deadline ticks.
   - P is a fresh split, and slot-(s−1) ballots are PENDING-on-P, so e = f = 0; FULL wins on a
     direct PTC majority.
   - Their `freshFullReady` holds by pre-freeze receipts.
   - The faulty seats add to this, giving ≥ ¾c.
4. y's `onMessage` at ts(s)+Δ selects ⟨P,FULL⟩.
   - It is a Candidate, since P.slot < s.
   - `live` keeps it: P ∈ viableHeads and ReadyPayload P.
   - So aq = ⟨P,FULL⟩.
5. `dq aq` fails twice:
   - `freshFullReady`: not `fullBound` (no proposal), and the envelope receipt is after the freeze.
   - The FULL-stamp conjunct: targetStamp ⟨P,FULL⟩ > freeze, there is no current-slot descendant,
     and the walk is restricted, because P ∈ S makes viableTree S ≠ ∅.
   - `dq ⟨P,PENDING⟩` holds.
6. The walk from P with status FULL has no children, so H = ⟨P,FULL⟩, and ready holds. y presents
   ⟨P,FULL⟩, and P is a viable head, so the gate's conclusion holds.

*Run B — an older anchor beacon outside S fails `dq ⟨aq.root,PENDING⟩`.*
1. Same as A, except the slot-(s−1) proposer of P is faulty and P itself reaches y only by relay
   after freeze(s). The voters had P before the freeze.
2. The voters cast ⟨P,EMPTY⟩: no FullHeld, or no PTC majority.
3. y selects ⟨P,EMPTY⟩ in the same-instant call, so aq = ⟨P,EMPTY⟩.
4. targetStamp ⟨P,PENDING⟩ ≥ freeze and there is no slot-s block, so P ∉ S. viableTree S ≠ ∅,
   because P's parent, received earlier, is a viable head. So `dq ⟨P,PENDING⟩` is false.
5. H = ⟨P,EMPTY⟩, and P is a viable head, so the gate's conclusion holds.

*Run C — a non-viable anchor beacon with a selected child.*
- Ballots split between ⟨P,FULL⟩ and ⟨C,PENDING⟩. C has slot s and binds P FULL; y also sees C′.
  Together these reach ¾c, but C alone does not, so y selects ⟨P,FULL⟩.
- P's envelope reaches y after the freeze. y samples P before admitting C (`run_fullParentsReady`).
- Take P ∉ viableHeads with C ∈ viableTree (§50-type heights). Then `dq aq` fails at
  `freshFullReady`, and the viable-head escape below is also unavailable.
- But C ∈ viableTree S binds FULL, and the walk descends to C, so the gate's conclusion holds.

*Repair suggestion for `hstart` (gate consumer, WalkHeadViable.lean:172).* Replace `dq` at the
anchor by what the walk-local proof actually uses:
- "beacon aq ∈ viableHeads", or
- "∃ C ∈ viableTree S binding aq.status", or
- the current form.

This is AC.domain's status disjunction relative to S, without the FULL-readiness conjuncts. Runs A
and B satisfy the first; run C satisfies the second.

Residual to check: beacon aq ∉ viableHeads, and its binding child is viable in Φ.tree but outside S.
That needs an older child received after the freeze with no current-slot descendant. I have not
built it.

The extra case needs care in the gate proof. When the start is a viable beacon outside dq, the walk
can still descend only to eligible children, and those are in dq. I have not checked the proof
handles that.

**§72d: D4's second shape.** The suffix:

    ∃ B ∈ tree, B.root = aq.root ∧ (B ∈ viableHeads
      ∨ ∃ C ∈ viableHeads, C.parent = B ∧ C.slot = s
      ∨ (aq pending ∧ dq ⟨B,P⟩)
      ∨ ∃ C ∈ tree, ChildBinds B C aq.status ∧ dq ⟨C,P⟩)

dq ⟨C,PENDING⟩ is exactly C ∈ viableTree S: the stamp and `freshFullReady` conjuncts are vacuous for
PENDING.

*A/B/C.* All three satisfy the new shape.
- Run A: P is the newest block, received before the freeze, so it is a viable head. Disjunct 1.
- Run B: P is a viable head. Disjunct 1.
- Run C: C is current-slot and in viableTree, so it is a viable head (no descendants), with
  C.parent = P. Disjunct 2. Disjunct 4 also holds, since C ∈ S.

*Exact timings for A/B; nothing assumes "held implies pre-freeze".*
- A voter receives the object (P's envelope in A, block P in B) at τ ∈ (freeze(s)−Δ, freeze(s)). It
  is a faulty builder or proposer, delivering directly to the voters only.
- The voter's relay reaches y at τ+δ with δ ≤ Δ (NetService/ACServiceBefore only bound the delay
  from above). So y's receipt is in (freeze(s), ts(s)) when δ > freeze(s) − τ.
- Run A: y samples within Δ of max(avail, receipt) < ts(s)+Δ, so ReadyPayload holds at the cast.
- Run B: P ∈ S at the voters, because their receipt is before the freeze, so their ⟨P,EMPTY⟩ is in
  their own dq.
- The same-instant ballots reach y with zero delay, ordered before y's cast in the same onMessage
  call.

*The residual (not built; what it needs).*
- **Non-pending aq = ⟨B,st⟩.** It needs all of:
  1. B ∉ viableHeads at y.
  2. No viable current-slot child of B.
  3. Every st-child C of B with C ∈ viableTree Φ.tree satisfies C ∉ viableTree S. That means C was
     received at y after freeze(s), or all of C's viable heads were; and C has no current-slot
     descendant.
  4. viableTree S ≠ ∅, so the walk is restricted. If it is empty, S = tree and disjunct 4 holds.
  5. The anchor ⟨B,st⟩ itself is kept by live, i.e. it is in AC.domain over Φ.tree. Since (1) puts
     B outside viableHeads, this already forces the child in (3) to exist.
- **Pending aq.** It needs B ∉ viableHeads, B ∉ viableTree S, and no viable current child. A pending
  anchor at an older B arises only as live's clip of a same-slot status selection ⟨B,st⟩ ∉ AC.domain.
  Older-slot locks were selected before ts(s−1)+2Δ < freeze(s), so their beacons are in S.
- **Obstruction (argued, healthy post-GST, faulty < q).** B ∉ viableHeads needs hmax ≥ h(B)+2, or
  hmax = h(B)+1 with J ⋠ B.
  - The second form needs a justified entry at h(B) off B's line, which is excluded by FG safety
    when faulty < q.
  - The first form needs justification rows on a line above B, through C. Those include honest rows
    whose targets are ⪰ C (row provenance), so honest signers accepted C, and the block relay
    delivers C to y within Δ of the first honest acceptance.
  - For C ∉ S at y, that first acceptance must be after freeze(s)−Δ = ts(s−1)+2Δ. Yet the rows
    raising heights above B must be signed and included in held blocks on C's line before y's cast
    at ts(s)+Δ. Those blocks are of slot ≤ s−1, by "no current-slot descendant".
  - I could not fit honest attestations on C's line plus their inclusion in a slot-(≤ s−1) block
    into (ts(s−1)+2Δ, ts(s)+Δ) with the FG attestation schedule. I have not checked that schedule
    exactly, so this is a gap, not a proof.
- **Verdict.** The new shape holds on A, B, and C, and I found no residual run. The residual is
  excluded *if* FG rows that raise heights on C's line force C's acceptance at y before freeze(s).
  That is a timing fact about the FG attestation schedule, still to be confirmed.

**§72e: the restored field `walkHeadViable` (b), the residual.** On the WalkInput that emits the
HEAD, the raw walk head H must have a viable beacon or a viable current-slot child.

*If the residual is realizable, it refutes the field itself, not only a start condition.*
- Residual: the anchor is aq = ⟨B,st⟩ with st ≠ PENDING (a PENDING aq is similar). B ∉ viableHeads.
  Every viable st-child C of B lies outside viableTree S (= voterDomainSet), and B has no viable
  current-slot child.
- headWalk starts at B with the initial status st, so there is no chooseStatus at B. It takes a
  child only if the child is eligible, and eligibility requires dq ⟨C,PENDING⟩, i.e.
  C ∈ viableTree S. Since all binding st-children fail that, `here` = ⟨B,st⟩ = H.
- H's beacon B is not viable, and no viable current-slot child exists. So the field fails.
- Presentation does not rescue it. `tryHead` presents `present x`, where x = H if `ready H` and
  otherwise the deepest ready node ⪯ H. The field reads the raw H (`AC.walk … .2.1`), whose beacon
  is B either way.
- `live` keeps aq through plain AC.domain over Φ.tree, which requires a viable st-child in
  viableTree Φ.tree. So the residual is exactly: such a C exists in viableTree Φ.tree but not in
  viableTree S, and viableTree S ≠ ∅.

*Realizability: still open.* It needs, at the honest caster y at ts(s)+Δ in the healthy window:
1. hmax ≥ h(B)+2. (The alternative, a justified entry at h(B) off B's line, is excluded by FG safety
   when faulty < q.)
2. The height above B is reached only through st-children of B.
   - Heights rise only on lines comparable with honest confirmations (§52/§66), and y's own lock
     ⟨B,st⟩ has ¾c support including honest seats.
   - So the high line runs through some st-child C.
3. Every viable head W ⪰ C was received by y after freeze(s) and has no current-slot descendant, or
   C itself is late with the same property.
4. viableTree S ≠ ∅.

The obstruction I expect, but have not proved:
- The justified entry J on C's line is a viable head (J ⪯ J). It is the target of honest rows, so
  honest signers held J when they signed.
- If those rows were signed at an FG round ≤ ts(s−1)+2Δ, the relay delivers J to y before
  freeze(s), so J ∈ S and C ∈ viableTree S. That contradicts (3).
- This needs the FG attestation schedule and inclusion times, which I have not pinned down.
- So the field is **unrefuted but not yet proved** in this residual. The lemma needed is: "at a
  window deadline cast, some viable head above every justified entry on an honest line is in S".

### §73: Sleepy R6 (older split ⇒ ReadyPayload at the proposer) needs no floor and no label split — TRUE by N1 for every label (argued); Joint's run does not break it

The conjunct: for C on the cast frame with ChildBinds C D EMPTY, ap ⪯ ⟨C,EMPTY⟩, D ⪯ ⟨Q,PENDING⟩,
dq ⟨C,FULL⟩, C.slot < k and `OlderFullWins q.frame q.heads C`, it requires
`ReadyPayload C P.holds P.sampled`.

*Route (the §69 R6 route; it uses nothing about ap or its lock's label).*
1. In the caster's slot-k view (cut freeze(k+1) = ts(k)+3Δ), every committee member ready at the
   duty ts(k)+Δ casts there (`ready_seat_casts`).
   - The caster has joined, with restart ≤ ts(k). Its singleton ballot is admitted by y before
     ts(k)+2Δ < freeze(k+1): Pool.receive's window holds, honest seats send no second ballot, and
     `verifiedAssigned = True`.
   - So every such ballot is **held**, i.e. a participant. Holding does not need resolution.
2. Let Hs be the honest participants and O the rest. `committee_bound_capped`
   (θ = ½, committeeAhead = 5) gives |O| ≤ #compromised < #ready-honest ≤ |Hs|.
3. OlderFullWins gives 2f > |P| = |Hs| + |O|, so f > |O|.
   - f counts O's seats (wildcard or support) plus the Hs seats whose single *supported* ballot
     extends ⟨C,FULL⟩.
   - So some honest seat cast a slot-k ballot ⪰ ⟨C,FULL⟩, resolved in the cast frame.
4. That honest cast checked FULL-line readiness, so C was sampled before ts(k)+Δ (`tryHead`'s
   `ready`).
   - Its envelope admit is relayed to the proposer by ts(k)+2Δ (ACServiceBefore). The proposer is
     ready at ts(k+1) with catchUp 19, so it is awake with no restart.
   - ServiceR then samples C by ts(k)+3Δ < ts(k+1).
   - This is `earlier_full_ready_for_cast`'s argument at the proposal read.

*Label-k case.* Nothing changes: the count is in the caster's view, independent of ap. An N3 cover
(supporters ⪰ x ⪰ ap) does not supply a FULL ballot at C, so it is the wrong tool for R6. Use N1.

*Joint's run.* It cannot violate R6. Steps 1–4 hold in any Sleepy run, whatever F is.
- Joint's honest conflicting slot-k HEAD c is *held* in the cast view if c's voter was ready (step 1).
  It only adds to Hs.
- No conclusion of R6 depends on F.

*F2's weak floor ("F ⪯ the targets of the honest HEADs the cast view holds").* Do not adopt it.
- Ready honest slot-k ballots are always held (step 1).
- So in Joint's run, if valid, c is held and conflicts with F = B₁. The weak floor fails exactly
  where the strong one does.
- Since R2–R4 (F2) and R6 (above) need no floor, the floor can be dropped.

*Joint's run itself (not settled; dropped as non-blocking).* Still unchecked:
- zero-delay same-instant delivery;
- the veto/domain/viable-tree conditions on the honest attesters' toFG outputs;
- the FG attestation schedule that lets D (slot k, late) carry slot-(k+1) optimistic-holder rows
  before the caster's cast.

If it is valid, it refutes only the floor lemma (`DeadlineFloorBelowHeads`, Lemmas-level). It does
not refute `SleepyReadInputs.deadlineCast`, whose conjuncts R2–R4 and R6 hold without the floor, and
nothing frozen is affected.

**§73b (Joint's certificate, DeadlineOlderReadySleepy.lean:228–247).** R6 holds in both open cases.
The certificate's `hstamps` premise (every honest slot-k target is in the cast frame) is unnecessary.
The count needs honest ballots to be *held*, not *supported*.
- `Pool.read` builds `held` from the pool by slot and stamp < cut, with no frame or resolution
  condition. `participants = held.image signer`, and the merge only adds to it.
- So every ready honest committee member is in participants: it casts at ts(k)+Δ, and its ballot is
  received before freeze(k+1).
- Let Hs be the participants honest through d, and O the rest. Then |O| ≤ #compromised by d
  < #ready-honest ≤ |Hs| (`committee_bound_capped`), with no frame premise.
- f counts O's seats (wildcard, or supported singleton) plus Hs seats with a *supported* singleton
  ballot ⪰ ⟨C,FULL⟩. Honest ballots outside the frame are held but unsupported: they enlarge |P|
  and add 0 to f.
- OlderFullWins gives 2f > |Hs| + |O|, so f > |O|. Hence some honest-through-d seat has a supported
  ballot ⪰ ⟨C,FULL⟩, and it is its emission (`pool_ballot_emitted`).
- Readiness then follows as in §73.
- Case (1), ap ≺ F_q, and case (2), a label-k anchor with honest votes outside the frame, do not
  enter the argument.
- Joint's 3/8 bound comes from counting only supported honest ballots against |P|. Counting held
  ones removes it: f < c/2 suffices.
- No run exists with OlderFullWins passing and the payload not ready. DeadlineReplayCompare's R6 is
  not threatened, and nothing frozen is.
- Fix: the certificate should be (held honest set H ⊆ participants with |participants \ H| < |H|)
  plus "supported ⇒ emitted". Drop hstamps and DeadlineFloorBelowHeads from R6.

**§72f: D4's route through FrameWindow's fixed hmax closes the §72e residual for casts of slot
s ≥ s₀+1. The boundary s = s₀ is not covered.** FrameWindow (Milestones/Statements/Healing.lean)
gives, at every honest call in [lo, hi]: `fgBeforeCall.hmax = M`; `hmax = hj+1 ↔ top`; and if top,
`J = J*`.

*Route (y the caster, cast at ts(s)+Δ, residual anchor ⟨B,st⟩ with B ∉ viableHeads).*
1. **Viability rule at hmax = M.**
   - Nontight: hj+1 < M, so every X with h(X) ≥ M−1 is viable, and B ∉ viableHeads forces
     h(B) ≤ M−2.
   - Tight: X with h(X) = M−1 is viable iff J* ⪯ X. So B ∉ viableHeads forces h(B) ≤ M−2, or
     h(B) = M−1 with J* ⋠ B.
2. **The witness is past the binding child.** Take the viable head W above B's st-child C (it exists,
   because `live` kept aq via AC.domain over Φ.tree).
   - *Nontight:* h(W) ≥ M−1 > h(B). `entry_at_height` (ProtocolBlocks/Lemmas/FGStore/Invariant.lean:471)
     gives a self-entry E ⪯ W of height M−1. Heights rise by one per entry along the chain, so E is
     strictly above B on W's chain, hence E ⪰ C.
   - *Tight:* W viable means J* ⪯ W with h(J*) = M−1. If J* ⪯ B, then B would be viable (both
     sub-cases), so J* ⋠ B. J* lies on W's chain at height ≥ h(B), so J* ⪰ C. Take E := J*.
3. **The early witness.** y's first honest window call c₀ (evtTime ≥ lo = ts(s₀)) has hmax = M, so y
   holds some W₀ of height M. Hence it holds W₀'s self-entry E₀ of height M−1 (tight: J* itself).
   - FG safety identifies E with E₀: equal self-entry heights give equal Th.
     `J_eq_of_hj_eq_of_safe` / `J_eq_of_cache_hj_eq_of_safe`
     (ProtocolBlocks/Lemmas/Healing/FG/StoreCache.lean:20) apply with faulty < q in the healthy run.
     Then `Coherent` gives E = E₀.
   - So y held E, and hence C ⪯ E, by the time of c₀.
4. **Margin.** If evtTime(c₀) < freeze(s) = ts(s−1)+3Δ, then:
   - E ∈ S, because blocks are stamped at acceptance and there are no restarts after GST, so stamps
     persist;
   - E ∈ viableHeads, by (1) at the cast, with F ⪯ B ≺ C ⪯ E;
   - so C ∈ viableTree S, i.e. dq ⟨C,PENDING⟩, and C is eligible.
   - The walk descends past B, contradicting the residual.
   - For s ≥ s₀+1, y has an honest AC call at its slot-s₀ tick ts(s₀) ∈ [lo, ts(s₀)+3Δ). It is awake
     after GST: hg gives max g 0 + 4Δ ≤ ts(s₀).
   - **Sufficient margin:** the cast slot s ≥ s₀+1, or more generally an honest y-call in
     [ts(s₀), ts(s−1)+3Δ).
5. **Boundary s = s₀.** freeze(s₀) = ts(s₀)−Δ < lo, so FrameWindow says nothing about y's store
   before the freeze. The heights above B through C could have arrived at y in (ts(s₀)−Δ, ts(s₀)+Δ).
   - I have not built a full run there, but nothing in the window excludes it.
   - Either restrict the field to casts with evtTime ≥ slotStart(s₀+1), or require
     FrameWindow from ts(s₀−1)+3Δ.
   - Warm consumers use casts of slot ≥ s₀+2k−1, so the restriction should cost nothing. Please
     confirm.

The identification in (3) needs E and E₀ to both be *self*-entries (Th = root) at height M−1. That
is the `entry_at_height` output. FG safety needs the honest-signer set to satisfy
`Vᶜ.ncard < 2q − n`, which the healthy run gives.

**§73 resolution.**
- Joint confirmed the held-count reading against Ballots.lean and proved R6 with no floor at
  work/epbs-m4-floor-heads 1bf2f13b20. The certificate counts held honest ballots, and `hstamps` is
  removed.
- `DeadlineFloorBelowHeads` is deleted, so whether Joint's floor run is valid no longer matters for
  the proof.

**§72g: D4's objections to §72f are correct. Revised status: closed for older anchors with an
honest extending ballot; open for two sub-cases.**

*Corrections.*
- IsViable (Goldilocks/Spec/FG/Store/View.lean:19) is
  `hmax ≤ h(B) ∨ (h(B)+1 = hmax ∧ (hj+1 < hmax ∨ J ⪯ B))`.
- In the tight case, W at height M is viable without J ⪯ W, so §72f step 2 misses it.
- `entry_at_height` gives σ.h / Th self-entries, not hj / J. Heights also advance on timeout
  quorums, so two lines can both reach M−1 through distinct entries without any FG-safety violation.
  §72f step 3 (E = E₀) is **withdrawn**.

*What survives: viability is uniform across honest window calls.*
- FrameWindow fixes hmax = M and top at every honest window call, and J = J* when top. IsViable X
  then depends only on h(X), which is a property of X's chain, and on J* ⪯ X.
- So a block X held at two honest window calls is viable at one iff it is viable at the other.

*Revised route (residual: anchor ⟨B,st⟩, B ∉ viableHeads).* Split by the anchor's lock.
- **(i) Older lock, slot < s−1 batch.** `unlock` moves the target to the deepest x with fewer than c/2
  conflicting participants in the slot-(s−1) view. A healthy committee has more than c/2 honest
  participants, all resolved. So if ⟨B,st⟩ survives, some honest slot-(s−1) ballot b is comparable
  with ⟨B,st⟩.
  - (i-a) If b ⪰ ⟨B,st⟩: the field at slot s−1 (induction over casts) gives b's beacon, or a
    current-slot child of it, viable at b's frame. That block is ⪰ an st-child C″ of B. It was held
    by b's voter before ts(s−1)+Δ, relayed to y by ts(s−1)+2Δ < freeze(s), so it is in S. It is
    viable at y by the uniformity above. So C″ ∈ viableTree S, C″ is eligible, and **the residual is
    impossible**.
  - (i-b) If every honest comparable ballot is a strict ancestor of ⟨B,st⟩: **open.**
- **(ii) Same-slot lock** (an optimistic slot-s selection, kept by `unlock`): **open.**
  - The honest supporters' witnesses above C reach y by ts(s)+2Δ, which may be after freeze(s).
  - Their own eligibility only says the witness was in *their* S before freeze(s). Relay to y can
    then land after y's freeze.

*What a counterexample to (i-b) or (ii) needs.* An "un-crossed" line through C: blocks of height
≥ M−1 (or M when tight) above C, all reaching y after freeze(s), with no current-slot descendant.
Heights there would come from timeout quorums or crossings that the honest window calls never saw
on that line.
- For (i-b), the honest slot-(s−1) voters must also stop at ancestors of B, while a pre-window lock
  ⟨B,st⟩ survives.
- I have not checked whether honest timeout attestations can be included on an arbitrary faulty line
  to pump its height. If they can, this line is constructible.
- A run-level lemma that would close both cases: "every block of height ≥ M−1 held at an honest
  window call has an honestly-attested crossing seen by an honest node before
  ts(its slot+1)+2Δ".
- **Verdict:** the field is not refuted, and not proved for (i-b) and (ii).

**§72h: a source-independent pre-freeze witness for every lock y held at its slot-(s−1) casting call.
This closes D4's gaps (same-root FULL, unlock-demoted EMPTY, lock sources before the window) for
s ≥ s₀+1.**

*Stored targets only decrease.*
- Every lock-rewriting call clips: `live` keeps the deepest AC.domain node ⪯ the target, and
  `unlock` keeps dest ⪯ the target. Both `walk` (via tryHead's stored U) and `optimistic`/`regular`
  (`… ++ live`) write the clipped list back.
- So if the cast's anchor aq = ⟨B,st⟩ comes from a lock L present at an earlier lock-rewriting call
  c₁ of y, then the clip k₁ that `live` produced for L at c₁ satisfies k₁ ⪰ (stored target at the
  cast) ⪰ aq.

*The call c₁.* It is y's slot-(s−1) casting call: the `tryHead` that runs `walk`, early or at
ts(s−1)+Δ.
- y is honest, awake and joined after GST, so this call exists. Its walk result U is stored, even
  when `mayHead` is false.
- evtTime(c₁) ≤ ts(s−1)+Δ < freeze(s) = ts(s−1)+3Δ.
- c₁ is a window call when s−1 ≥ s₀.

*The witness.* k₁ ∈ AC.domain at c₁ and k₁ ⪰ ⟨B,st⟩.
- If k₁ = ⟨B,st⟩: AC.domain gives B ∈ viableHeads at c₁, or a viable st-child.
  - The first is impossible. By FrameWindow uniformity (§72g), B would also be viable at the cast.
  - So there is a viable head W′ ⪰ C′ for an st-child C′ of B.
- If k₁ ≻ ⟨B,st⟩: k₁'s beacon X ⪰ C′ for the st-child C′ on k₁'s line, and X ∈ viableTree. That
  gives a viable head W′ ⪰ X.
- In both cases y held W′ and C′ at c₁, so both are stamped before freeze(s) and both are in S.
  W′ is viable at the cast by uniformity, and F ⪯ aq ≺ C′ ⪯ W′.
- So C′ ∈ viableTree S, i.e. dq ⟨C′,PENDING⟩. ChildBinds B C′ st holds and B ∉ viableHeads, so C′
  is eligible.
- The walk descends past B. **The residual is impossible.**

*What is not covered.* Locks first written after c₁ and before the cast:
- `regular` at ts(s−1)+2Δ. Its targets f and z are written unclipped, and their slot is s−2.
- Same-slot `optimistic` at slot s.

For both, use D4's strict-supporter route (`cast_binding_witness_of_strict_support`). An f lock has
c ≤ 2·score of slot-(s−2) support, so it has an honest strict supporter in a healthy committee. A z
lock is ⪯ saved regular confirmations. Same-slot locks are case (ii).

*Maturity.* s ≥ s₀+1 makes c₁ a window call. Main's warm consumer uses a.slot ≥ s₀+3, so this is
satisfied.

### §74: terminal FULL seed (A, df2e42686b) — the frozen `HealthyReadPoint.healed` is not threatened (argued); restatement (i) works, (ii) is false in the run

The run: x = q = ⟨X,FULL⟩ with X.slot = m−1. y's envelope arrives at ≈ ts(m)+1.5Δ and its sample at
≈ ts(m)+2.5Δ. At `regular` (ts(m)+2Δ), `live` clips the slot-m lock to ⟨X,PENDING⟩, and that clip
is stored (`regular` writes `… ++ live`).

**(ii) fails.** Optimistic selection only runs at t < ts(m)+2Δ (Spec/AC.lean:236). So after the
ts(m)+2Δ clip, no slot-m lock with target ⪰ x is ever rewritten. Following "slot-m fast locks
⪰ x" loses x at the regular tick. Slot-(m+1) optimistic locks ⪰ x may appear later, but they are
not slot-m locks.

**(i) works, with one extra read-time step.**
- *Carry.* ⟨X,PENDING⟩ ⪯ the stored target at every call. Its domain needs only X ∈ viableTree,
  which §66's row provenance gives (the PENDING case of fix (b)).
- *At the read k* (batch ≤ m+1, after ts(m)+6Δ): the walk's anchor is ⪰ ⟨X,PENDING⟩, and
  `chooseStatus` at X (an older split, since the read slot ≥ m+1 > X.slot+1) must return FULL.
  - Votes = the read's latest view: slot-m ballots, or slot-(m+1) ballots once t ≥ ts(m+1)+2Δ.
  - *Slot-m view.* y's optimistic set A has ¾c singleton or equivocating seats ⪰ x. Wildcard credit
    and P ≤ c give f ≥ |A| > P/2, and e ≤ P − |A| + E_A < |A| ≤ f, since faulty < c/2. This is
    the §70 count, here in y's own view, so no relay is needed.
  - *Slot-(m+1) view.* Each honest slot-(m+1) voter chooses FULL at X by the same count in its
    slot-m view, which it holds by relay. Its ⟨X,FULL⟩ is in its domain: it sampled X, because the
    honest voters had the envelope before ts(m)+Δ. So honest slot-(m+1) ballots are ⪰ ⟨X,FULL⟩,
    and they are a majority of participants in a healthy committee.
  - Domain ⟨X,FULL⟩ at the read: ReadyPayload X holds (sampled by ts(m)+2.5Δ, no restart after GST),
    and X is viable (§66).
  - So the read's outputHead is ⪰ ⟨X,FULL⟩. latestConfirmed is still x, because `record` only
    deepens, so refinedTip ⪰ x and the read covers x.
- *Missing piece.* The stored-lock route (`headReadAtCut_extends_of_stored_lock`) needs a stored
  target ⪰ x, which no longer exists. The read-time coverage instead needs a lemma: "anchor ⪰
  ⟨X,PENDING⟩ plus a FULL majority in the read's latest view gives outputHead ⪰ ⟨X,FULL⟩". It is a
  chooseStatus/olderStatus step, with the same counting as R6/§70.

**(1) Frozen statement.** HealthyReadPoint.healed is not threatened in this run: the read covers x
through its own status choice at X. The flaw is only in the carry decomposition.

**§72i: D4's refinements, checked (argued). Case (ii) closes, and §72c runs A–C are invalid.**

*(1) Same-slot locks.* `deadline_cast_is_tick` and `deadline_head_tick_entry` put the deadline cast
at the first entry of y's tick, with the pool taken before the event. At equal clock the tick phase
precedes deliveries.
- So no same-instant ballot is in y's deadline pool. Every honest supporter of a same-slot lock y
  holds at its cast was cast strictly before ts(s)+Δ, i.e. *early*.
- **Consequence:** §72c runs A, B and C, which needed selection and cast in one same-instant
  `onMessage` call, are not runs of the model. That only removes evidence against the abandoned
  `walkHeadAnchor`; it does not change §72c's withdrawn status.
- `early_cast_target_slot` gives each early honest supporter the target ⟨B′,PENDING⟩, where B′ is
  the current-slot block. A healthy committee has faulty < ¾c, so the ¾ set contains an honest seat.
  So the lock target is ⪯ ⟨B′,PENDING⟩.
- By induction on events, the supporter's raw H has beacon B′ viable at its frame (B′ is current
  slot, so it has no current-slot child). FrameWindow uniformity transfers viability to y.
- y holds B′, because the selection needs it as a Candidate. B′ ∈ S because it is current slot,
  regardless of its stamp. So for aq = ⟨B,st⟩ with B nonviable, the st-child C on B′'s line has C ⪯ B′
  and C ∈ S (an ancestor of a current-slot block), and C ∈ viableTree S. So C is eligible.
- This holds for an early receiving cast too. **Case (ii) is closed**, given that the lock origin is
  taken from the actual pool and lock provenance, as D4 says.

*(2) §72h by roots.*
- For st ≠ PENDING, k₁ ⪰ ⟨B,st⟩ with the same root forces k₁ = ⟨B,st⟩, so §72h's two cases are by
  beacon root and stand.
- For a PENDING anchor ⟨B,PENDING⟩: the c₁ witness gives a viable head W′ above some σ′-child C′ of
  B, held before the freeze. At the cast, `chooseStatus` at B selects a status in dq, if one exists,
  and then has an eligible child.
- The stall (PENDING at nonviable B) needs both ⟨B,FULL⟩ ∉ dq and ⟨B,EMPTY⟩ ∉ dq. Take σ′ = FULL.
  - If B.slot = s−1, then C′ has slot s, so it is a viable current-slot child. The field's second
    disjunct holds.
  - If B.slot ≤ s−2, `freshFullReady` is vacuous. ReadyPayload B holds (C′ was admitted, by
    `walkHeadReceipts`). targetStamp ⟨B,FULL⟩ < freeze(s), because C′'s admission at or before c₁
    needed B's envelope. So dq ⟨B,FULL⟩ holds and the walk descends.
  - σ′ = EMPTY: dq ⟨B,EMPTY⟩ follows from C′ ∈ viableTree S.
- The store-writing call: the casting `tryHead`, early or deadline, stores the walk's U. Non-casting
  early calls return A and are skipped. A deadline call after an early vote is skipped, so take c₁
  to be the early cast. WMoved carries provenance across events.

*Status.* walkHeadViable (b) holds in the residual for casts of slot ≥ s₀+1 (argued):
- older locks (§72h, with the root split above);
- locks written by `regular` at ts(s−1)+2Δ (D4's strict-supporter route);
- same-slot locks ((1) above).

**§72j: D4's simplification of §72i(1), agreed.**
- `emitted_target_viable_descendant` (FollowSource.lean) gives a viable W ⪰ the emitted target.
- `early_cast_target_slot` puts that target at the current-slot block B′, and `slotStart_le_of_held`
  bounds W.slot by the same slot. So W = B′, with no induction needed.
- Accessibility at y follows from `actual`. It counts a ballot only if
  `∃ B ∈ Φ.tree, B.root = v.target.root`, so a counted honest supporter's B′ was in y's frame at
  selection and stays in y's store. F at the cast ⪯ aq ⪯ ⟨B′,PENDING⟩, so B′ is in the cast frame.
- Viability transfers by uniformity, since both calls are window calls.
- Still to establish: the logged pool timing, i.e. that the counted honest source was emitted
  strictly before ts(s)+Δ. This comes from the tick phase order (§72i).

### §74b: A's PTC run before ts(s)+2Δ — **no frozen statement is falsified** (argued). §74's
read-time claim needs a precondition, and the Byzantine PTC split is irrelevant.

Setting: x = ⟨X,FULL⟩, the slot-s optimistic selection at e (s = X.slot+1). y's reads are at ready
cuts in (e, ts(s)+2Δ). There `latest` is the slot-X.slot view, so f = e at X.

*There are two cases at such a read. Neither needs y's PTC count.*
- **y holds ReadyPayload X.**
  - Then ⟨X,FULL⟩ ∈ AC.domain: X is viable (§66).
  - The slot-s lock is still stored with target ⪰ x. Before ts(s)+2Δ, every `optimistic` call
    rewrites `new :: live`, and the clip of the old copy keeps ⟨X,FULL⟩ when it is in the domain. No
    `unlock` moves it, because its slot is s ≥ batch.
  - So the anchor is ⪰ ⟨X,FULL⟩ and headWalk starts *at* status FULL. No chooseStatus runs at X, and
    outputHead ⪰ x. So refinedTip = x, since latestConfirmed = x.
- **y lacks ReadyPayload X.**
  - Then ⟨X,FULL⟩ ∉ dq, so `viable F` is false and chooseStatus gives EMPTY or PENDING *whatever the
    PTC says*. The read is ⟨X,PENDING⟩ ⪯ x.
- So the PTC split changes nothing. A's run, as a counterexample, needs y to read EMPTY while
  ReadyPayload holds, and the live lock excludes exactly that.

*The three frozen clauses* (Healing.lean:103, `HealthyReadPoint.healed`). Coverage is by refined
node (`RunExtends`, `CompatibleNodes`), not by beacon.
1. *Same-reader monotonicity, j ≤ k.* A read equal to x needs ReadyPayload X at j: either the anchor
   ⪰ ⟨X,FULL⟩ is in AC.domain, or FULL was chosen in dq. ReadyPayload persists, since there are no
   restarts after GST. So at every later k, the first case applies, or after ts(s)+2Δ the slot-s view
   gives f > e (A's own count). So reads of y go ⟨X,PENDING⟩ … ⟨X,PENDING⟩, x, … ⪰ x, with **no
   regression**.
   - The PTC can flip YES→NO late: `ptcSeat` voter branch, where `liveNo ∨ pair` ignores the stamp.
     That would matter only for a FULL chosen *by PTC* at j, i.e. a ready y whose anchor is below X.
     The live lock excludes that before ts(s)+2Δ.
2. *Cross-reader compatibility.* ⟨X,PENDING⟩ is comparable with everything comparable with x.
3. *Proposal clause.* For an honest B with ts(B.slot)+6Δ < the read, B.slot ≤ s−2 < X.slot, so
   ⟨B,PENDING⟩ ⪯ ⟨X,PENDING⟩ whenever X ⪰ B.

*Effect on §74 and D3's carry.*
- "The read covers x" is false for reads before y's ReadyPayload X. A's run is right that the read
  is then ⟨X,PENDING⟩.
- But D3's x is an *earlier read value*, `confirmedReadAtCut r y j`, and a read equal to a FULL
  node implies ReadyPayload at j.
- So the correct read-time lemma takes "ReadyPayload X at the read" as a premise. It gives coverage:
  - by the live slot-s lock before ts(s)+2Δ;
  - by the slot-s view count after ts(s)+2Δ.
- After ts(s)+2Δ the lock may have been clipped at the regular tick, if y was unready then. A's
  count gives f > e from slot-s ballots without PTC input.
- No proof-level restriction to reads ≥ ts(X.slot+1)+2Δ is needed, and no protocol fix.

*Stock comparison.* Stock Goldilocks has no status split and no PTC. The read walk passes X by beacon
scores, and coverage of a beacon record needs only viability, so the case does not arise there.

**§74c: Joint's clip challenge. The clip happens, but every clipping call before the cutoff also
re-adds a fresh unclipped lock ⪰ x. §74b stands (argued).**

*Which calls write y's locks between e and ts(s)+2Δ.*
- `onMessage` and `onBlock` are `tryHead (optimistic …)` (Spec/AC.lean, epbsAC). `optimistic` runs
  first and, while joined with t < ts(s)+2Δ, rewrites `locks := ⟨sel, s, true, fastExpiry⟩ :: live`
  whenever it selects.
- `tryHead` after the deadline returns A unchanged. `toFG` returns A unchanged.
- The ts(s)+Δ tick precedes e. The next tick is `regular` at ts(s)+2Δ, the cutoff.
- So every lock-writing call in (e, ts(s)+2Δ) is an `optimistic` call. It clips the old copies through
  `live`, as Joint says, but it also writes the fresh selection.

*The re-selection is still ⪰ x.*
- y's ⊤ view only grows, so x keeps ≥ ¾c actual signers.
- x is not vetoed: the anchor is ⪯ ⟨X,PENDING⟩ ⪯ x, or ⪰ x.
- No incomparable node can also have ¾c. The two actual sets would meet in ≥ c/2 > faulty signers,
  so some honest signer would support both, which is impossible with one ballot.
- `deepest` therefore returns a node ⪰ x, and the stored list holds a fresh lock with target ⪰ x
  after every such call, and at e itself.

*Answers.*
1. The sequence "write at e, unready call clips, ready read before the cutoff with no lock ⪰ x" is
   **not valid**. The read uses the stored state of the last call, which carries a fresh target ⪰ x.
   If y is ready, `live` keeps it in AC.domain, so the anchor is ⪰ x and no chooseStatus runs at X.
   The PTC is never consulted.
   - At and after the cutoff (the regular call at ts(s)+2Δ, which clips without re-adding),
     `latest` = the slot-s ⊤ view. A's count f > e gives FULL without PTC input.
2. An earlier read equal to x needed ReadyPayload X (the anchor ⪰ ⟨X,FULL⟩ in AC.domain, or FULL in
   dq). That persists (no restarts after GST), and it is exactly the premise used at the later read.
   Late PTC flips (`liveNo ∨ pair`) are possible, but no read after it consults the PTC at X.
3. **Monotonicity is not threatened.** Before the cutoff a ready y reads ⪰ x; after it, the slot-s
   count gives FULL. y cannot read x and later read the EMPTY side.

### §75: OutageReaderCover (base c8d20b1105, Proofs/Correct/OutageReadPoint.lean:50) — the delivery band does not exist; turnout is the real gap (open)

*Gate geometry.* The restored slot s has b₁ ≤ ts(s)+Δ. The gate is regular(s) at ts(s)+6Δ, with
early support cut ts(s)+2Δ (Spec/AC.lean `regular`: stamps < ts(s)+2Δ).

*(ii) Delivery fits the early cut for every quantified gate.*
- A holder's slot-s ballot is cast at τ ≤ ts(s)+Δ: `restored_gate_holder_cast`. For a deadline
  cast, τ = ts(s)+Δ ≥ b₁.
- PostStopService serves it at y with `ServedBy` deadline d = max(max(τ,b₁), lastRestart_y) + Δ, and
  the processing event is strictly before d.
- y is ready at t with look-back c = max(cDur, η−1) ≥ (12k+6)Δ, and the gate is y's latest gate, so
  t < ts(s+1)+6Δ. Hence lastRestart_y ≤ t − c < ts(s).
- So d ≤ ts(s)+2Δ: the ballot is held with stamp < ts(s)+2Δ and is in the early support.
- The target block is resolved the same way: PostStopService `relay`, with deadline
  max(ts(s), b₁) + Δ ≤ ts(s)+2Δ.
- Early holder casts (τ < b₁) are served by b₁+Δ ≤ ts(s)+2Δ, which also fits.
- **So no transitional band arises from service deadlines.** If B's band is something else, B should
  state the exact failing inequality.

*The real gap is turnout, not delivery.*
- `cover`'s regular disjunct needs P < 2·score(⪰ a) in the gate's view (participants from the ⊤ view).
- The holders' supported ballots ⪰ a count |H|.
- Participants also include:
  - faulty seats F;
  - honest *non-retained* casters Z: joined (restart ≤ ts(s−1)) but not ready over the η look-back,
    e.g. nodes that woke during the outage.
- The η-committee clause bounds only *charged* (compromised) members against retained-ready ones.
  It says nothing about |Z| (E's correction to §68c).
- Z's slot-s ballots need not extend a. Their slot-(s−1) views (cut freeze(s) = ts(s)−Δ, possibly
  before b₁+Δ) are adversarial under OutageNet, and their anchors can be old.
- So |Z| + |F| ≥ |H| makes `cover` fail at this gate: no majority ⪰ a, and possibly no confirmation.
- **This decomposition can fail unless a lemma bounds Z** (Z's ballots extend a, or holders > P/2).
  I have not built the full run. It needs a concrete OutagePolicy with many wakers during
  [b₀, b₁], which the regime explicitly allows ("validators may fall asleep during the outage").

*Is frozen OutageReadPoint threatened?* Not established.
- Since c ≥ (12k+6)Δ exceeds the outage budget, a ready y at t ≥ b₁+9Δ has been awake since before
  b₀. Its pre-stop record is then ⪰ a (`outage_prefix_vote_line` / pre-stop prefix), and `record`
  only deepens, so latestConfirmed ⪰ a survives without the gate.
- The read also needs outputHead ⪰ a (the `head` clause). That holds through y's live fast locks
  ⪰ a while they are unexpired.
- After they expire, it needs the walk's majority for a in the read's view. That is the same Z
  turnout question in a later slot.
- So: the frozen statement holds iff turnout holds at the read slot. The gate's `cover` is
  avoidable, by carrying the pre-stop record instead.

*(i) E's `RunExtends (confirmedRead x T) b.target`* for an actual restored ballot b whose signer is
retained-ready at the writer's deadline d.
- Retention at d with look-back c ≥ (12k+6)Δ covers b's cast time, so the signer was ready and
  honest at its cast, i.e. a holder.
- So (i) is exactly E's HolderLine at the cast. It holds given E's Persists induction, which I
  argued in §68 but have not checked.
- Non-retained signers (Z) are the open part, as above.

*What to establish next.*
- From E: the exact committee/intersection lemma. Does it bound the non-retained honest participants
  of a restored slot, or only the charged ones?
- If only the charged ones: switch the reader route from the gate's `cover` to the pre-stop record
  carry, and prove the head clause by live-lock anchoring, with expiry ≥ the outage length + 9Δ.
  If expiry falls short, it is a candidate frozen issue for fradamt, pending a concrete run.

**§75b: the expiry comparison, and B's input.**

*Expiry versus budget + 9Δ, from the Spec.*
- `fastExpiry s = min (s + k) (…)`, so a slot-s fast lock is live while slot(t) ≤ s + k. That is at
  most 4kΔ past ts(s), and its end is ts(s+k+1) at most.
- OutageTimes gives b₁ ≤ b₀ + (4k−5)Δ, so the earliest protected read t = b₁ + 9Δ ≤ b₀ + (4k+4)Δ.
- A fast lock written in the last pre-stop slot s_b (ts(s_b) ≤ b₀) is live through slot s_b + k,
  which ends at ts(s_b + k + 1) ≤ b₀ + (4k+4)Δ.
- In the worst case the read slot is past s_b + k. **So expiry is shorter: pre-stop fast locks may
  be dead at the first protected read.**

*No run follows. The first restored gate falls before b₁ + 9Δ.*
- The first restored slot s has ts(s)+Δ ≥ b₁ > ts(s)−3Δ, so its gate ts(s)+6Δ < b₁ + 9Δ. This is
  why recovery = 9.
- At that gate, post-stop delivery fits the early cut (§75).
- B points to `outage_declaration_signers`: actual held participants lie in H ∪ B, where
  B = selected ∩ ((awake in [d−η, d] \ ready) ∪ faulty at d). It also points to
  `outage_vote_signer_counts`: |B| < |H|. So the non-retained casters Z ⊆ B are bounded, which
  **withdraws my §75 turnout concern**.
- With HolderLine (H's ballots ⪰ a) and H's actual turnout, the regular result is ⪰ a, so the
  record is ⪰ a.
- The head at t needs no lock. The read's latest-view participants are ⊆ H ∪ B with |B| < |H| and
  H ⪰ a (HolderLine in later restored slots), so each step toward a has a majority and a strict
  lead. The lead holds because a sibling gets at most |B| plus wildcard B seats.
- **Frozen OutageReadPoint is not threatened by lock expiry** (argued, conditional on HolderLine and
  H turnout).

*B's hreg for historical writers (gates inside the outage, the joint-miss window).* hreg as "the
regular result extends a" is **false in general**.
- The confirmation threshold is relative to the writer's own participants (`getConfirmation`:
  P < 2·score).
- Under OutageNet, a writer w can see only some B voters, whose ballots go against a, and no H
  ballots. It then confirms x′ ⋡ a.
- Example: B's joint-miss timing (k=3, ts(s)=20, b₀=21, b₁=26), with w seeing 2 B ballots against a
  and 0 H ballots. The ballot-level construction is easy; I have not written out the full run.
- What saves the downstream: for holders, the veto. A live pre-stop fast lock ⪰ a vetoes x′, so
  `record` is unchanged (`R := if veto … then U`). Fast locks also cannot form against a, since
  |B| < c/2.
- So restate hreg either as "result ⪰ a, or the result is vetoed by a live lock comparable with a",
  or restrict it to restored gates.

**§75c: does OutageReaderCover need hreg at the historical outage-interior writers? No: the reader
can avoid it (argued).**
- The five clauses (cover, anchor, later, finalized, head) concern y at its *latest restored* gate
  j and the cuts after it. An outage-interior result x′ of y reaches them only through y's stored
  locks (`anchor`) and through `latestConfirmed`.
- **Locks.** `regular` writes f and z only along a non-vetoed path (`path y := … ∧ ¬veto y`).
  - f needs committeeSize ≤ 2·score. Supporters of a node ⋡ a are not in H (HolderLine), so they
    lie in B, and |B| < |H| gives |B| < c/2. So no fast lock ⋡ a forms.
  - z must lie below every saved confirmation of the last k slots. The outage budget (4k−5)Δ is
    under k slots, so that window includes a pre-stop saved w_pre, which is comparable with a by
    the pre-stop prefix. z ⪯ w_pre then makes z comparable with a: either both are below w_pre, or
    z ⪯ w_pre ⪯ a.
  - Clips and demotions only shorten targets.
  - So every stored lock is comparable with a, and `anchor` follows without hreg.
- **Record.** An unvetoed x′ ⋡ a can become latestConfirmed. The restored gate's result ⪰ a (the
  `cover` clause, supplied at the restored gate by H ∪ B with |B| < |H| plus HolderLine) then
  replaces it: `record` sets latestConfirmed unless the new result is ⪯ the old one.
  - For a holder y, x′ is vetoed anyway, since its live pre-stop fast lock ⪰ a puts the anchor
    ⪰ a, and x′ is incomparable with that.
- **`later`.** It concerns confirmations after the restored gate, which are restored too.
- **Verdict.**
  - hreg is false at such writers (§75b).
  - The reader needs only the restored-gate cover and lock comparability, as above.
  - B can drop hreg for historical writers, or restate it as "result ⪰ a or vetoed".

**§75d (E's confirmation).** At the genuine restored first regular gate z = ts(s)+6Δ:
- pool-backed honest non-retained signers land in the charged set (`outage_declaration_signers`);
- `restored_gate_holder_participants` gives H ⊆ participants, under its logged consumption
  hypotheses.

So |participants \ H| ≤ |B| < |H|, and every strict supporter majority meets H. This is the §75b/c
restored-gate step.

E's scope limit: it does not generalise to arbitrary assigned seats, or to retention at another
endpoint. That matches §75c: the reader needs only the restored gate.

**§75e: the slow-lock window always contains a pre-stop-served slot.** This confirms §75c's z step.

- `regular` for slot σ (called at ts(σ+1)+2Δ) writes z only if `saved j = some w ⪰ y` for every j
  with σ−k < j < σ. The first such j is σ−k+1.
- An outage-interior writer has ts(σ)+Δ < b₁, i.e. it is not restored. With b₁ ≤ b₀ + (4k−5)Δ:
  - ts(σ) < b₀ + (4k−6)Δ;
  - ts(σ−k+1) = ts(σ) − (4k−4)Δ < b₀ − 2Δ;
  - so slot σ−k+1's early support cut ts(σ−k+1)+2Δ is **strictly before b₀**.
- So every holder's slot-(σ−k+1) cast at ts(σ−k+1)+Δ is served under ACServiceBefore before that
  cut, provided the writer has joined (restart ≤ ts(σ−k)).
- Lower end: the writer is outage-interior, so ts(σ)+2Δ > b₀, and T + lag ≤ b₀ with lag = 4k+6.
  Hence ts(σ−k+1) > b₀ − (4k−2)Δ ≥ T + 8Δ, at least two slots after T, so the pre-stop prefix line
  applies.
- `saved (σ−k+1)` is therefore comparable with a, which gives z ⪯ saved ⇒ z comparable with a, as in
  §75c.
- The margin is 2Δ, and it comes from the budget being 4k−5 rather than 4k. Nothing replaces the
  pre-stop row, because one is always there.

**§74d (C-inv's correction of §74c). The wording in §74c was wrong; its conclusion stands.**

1. **C-inv is right about the deadline call.** `tryHead` (Spec/AC.lean:283) returns A unchanged only
   if `¬joined ∨ voted = s ∨ deadline < t`.
   - At t = deadline = ts(s)+Δ, a joined node that has not voted runs `walk`. The walk applies
     `unlock` to the `live` locks, and the resulting U (with `voted := s`) is stored, even when
     `¬mayHead s` and nothing is emitted.
   - So "tryHead after the deadline returns A unchanged" holds only for t > deadline. The deadline
     tick itself rewrites locks.
2. **The run cannot place that rewrite after e.** x = q = ⟨X,FULL⟩ is a terminal FULL selection with
   ≥ ¾c actual signers.
   - Faulty seats are fewer than ¾c, since the drained/healthy committee has an honest majority, so
     some honest ballots ⪰ ⟨X,FULL⟩ are counted.
   - Honest early casts target the current-slot block, PENDING (`early_cast_target_slot`). An
     honest ballot ⪰ ⟨X,FULL⟩ that is not ⪰ a slot-m block is therefore a deadline cast, emitted at
     ts(m)+Δ.
   - At equal clock y's tick precedes deliveries (`deadline_cast_is_tick`, §72i). So y's own
     deadline tryHead runs before it can hold those ballots, i.e. before e.
   - After e, the only lock-writing calls before ts(m)+2Δ are `optimistic` ones (tryHead with
     t > deadline is a no-op). Each of them re-adds the fresh selection ⪰ x.
   - If y voted early, its deadline call is a no-op anyway.
   - **So there is no valid run in which a ready pre-cutoff read sees no stored lock ⪰ x.**
3. **HealthyReadPoint.healed is not threatened.** §74b/§74c stand. If the honest support could
   include an early cast, x would be below a current-slot ⟨B,PENDING⟩, and the selection would be
   that deeper node. That is §71/§74's strict case, which A closed via `precall_full_ready`.

**§74e (D3's refinement of §74d, agreed).** An honest early writer's ballot is ⟨C,PENDING⟩, where
C is current-slot and FULL-binds above x. It need not equal x, so §74d's "the honest support
consists of deadline casts" is too strong. The clean split runs on the ballots *counted* in x's
`actual` set. Counting requires the target root to be in y's frame.
- **Some counted honest ballot is early.** Then C ∈ y's frame and C binds X FULL. By
  `run_fullParentsReady` / `armed_call_ready_below`, y has ReadyPayload X from C's admission on. So
  ⟨X,FULL⟩ ∈ AC.domain, and no `live` clip drops x at later calls.
- **All counted honest ballots are deadline casts.** Then e comes after y's deadline tick (tick
  before deliveries at equal clock). Every later lock write before ts(m)+2Δ is `optimistic`
  (`DeadlineGuard` makes the tryHead clip unreachable), and each re-adds x.

Either way a ready pre-cutoff read sees a stored lock ⪰ x. §74b–d's conclusion stands:
HealthyReadPoint.healed is not threatened.

### §75f: is the reader η-ready at the window end? **No** (the premise is false). The anchor does not need it, and frozen OutageReadPoint is not threatened (argued)

*A correction to §75b.*
- `ReadyRead ep r y t` is `Ready (cDur) y t` with cDur = 19Δ (Laws.lean `catchUp := 19`). Ready
  means honest at t and awake on [max 0 (t − cDur − 1), t] (Spec/Problem/Basic.lean `Ready`).
- The η look-back c = max(cDur, η−1) = (12k+6)Δ is used only for holder retention
  (`(retain d).readyAt c d`).
- So §75b/§75c's sentence "a ready reader at t ≥ b₁+9Δ has been awake since before b₀" is
  **wrong**. It holds only if 19Δ ≥ t − b₀, which fails once the budget 4k−5 > 10, i.e. k ≥ 4.
- §75b's conclusion did not rest on it: there the record and head are re-established at the first
  restored gate.

*Run: the premise fails.*
- y is honest, falls asleep during the outage, and restarts at ρ = b₀ + Δ. Take k ≥ 4 and
  b₁ = b₀ + (4k−5)Δ.
- At t = max(b₁ + 9Δ, ρ + 20Δ), y is a ReadyRead reader: honest, and awake on [t − 20Δ, t].
- Its latest restored gate z ≤ t has z − c < b₀ < ρ, so y is not awake on [z − c, z]. **y is not
  η-ready at z.** Nothing in OutageReaderCover's hypotheses excludes this y.

*What the anchor can use instead.* All of these follow from ReadyRead at t.
1. **Joined and awake at the gate.** The latest restored gate z = ts(s)+6Δ ≤ t < ts(s+1)+6Δ, and
   ReadyRead gives lastRestart_y ≤ t − 20Δ < ts(s) − 10Δ. So y has joined slot s, its
   restart ≤ ts(s−1), and it is awake on [ts(s) − 10Δ, t].
2. **Gate turnout.** PostStopService delivers the holders' slot-s casts by
   max(τ, b₁, lastRestart_y) + Δ ≤ ts(s)+2Δ. B's `outage_declaration_signers` and
   `outage_vote_signer_counts` apply to y as the gate's writer: participants ⊆ H ∪ B, |B| < |H|.
   With HolderLine, y's regular result is ⪰ a. This is the `cover` clause. It needs only y joined
   and awake, not y ∈ H.
3. **Lock comparability.** §75c/§75e do not use y's holder status:
   - a fast lock against a needs ≥ c/2 supporters outside H, i.e. in B, and |B| < c/2;
   - a slow lock z is written only if every saved slot in (σ−k, σ) is filled. If y was awake and
     joined at the first window slot, that saved value is pre-stop-served and comparable with a. If
     y was asleep, the saved value is none, and z is not written.
   - Stale pre-sleep locks have expired, or they are comparable with a by the pre-stop prefix.
   - So every stored lock is comparable with a, which gives the `anchor` clause.
4. **Head at t.** The read's latest-view participants are ⊆ H ∪ B with H ⪰ a, so the walk has a
   majority toward a. That is the `head` clause.

*Verdict.*
- Replace the named premise "y η-ready at z" with "ReadyRead y t, the latest restored gate
  z ≤ t < z + 4Δ, and y joined at z". (1) derives the last two from ReadyRead.
- Frozen OutageReadPoint is not threatened, conditional on HolderLine and B's turnout lemmas.

**§75g: C-inv's OutageFirstRestoredCast counterexample (d3701b1d3d) checked. It is valid for k ≥ 3,
and only the decomposition is affected.**

*The run* (k=3, Δ=2, ts s = 8s, η=86, c=85, T=32, b₀=68, b₁=82, j₁=10; y asleep until R=72).
- y is joined at slot 10: R = 72 ≤ ts 9.
- Nothing is owed to y before its cast at 82:
  - pre-stop deadlines toward y are ≥ R+Δ = 74 > b₀;
  - post-stop deadlines are ≥ b₁+Δ = 84 > 82.
- So y's walk starts from genesis, and it votes ⟨y,10,genesis⟩ ⋡ a.
- The premise "ready at d" with d = R+η = 158 holds, but it says nothing about [b₀, R].

*Why k ≥ 3.* The construction needs, at the same time:
- R > b₀ − Δ, to miss pre-stop service;
- R ≤ ts(j₁−1), to be joined;
- b₁ > ts(j₁), so nothing is post-stop-owed before the cast at ts(j₁)+Δ.

With b₁ ≤ b₀ + (4k−5)Δ < R + (4k−4)Δ ≤ ts(j₁) + (4k−8)Δ, this needs 4k − 8 > 0, i.e. k ≥ 3.
For k=2 this construction is impossible. I have not checked whether k=2 is true.

*Frozen.* Not affected.
- At the restored gate z = ts(10)+6Δ = 92, y is awake in [z−η, z] but not ready over c, so y ∈ B
  (charged). The gate's |B| < |H| count and cover are unchanged.
- This matches E's caveat that the bound does not transfer to retention at a different endpoint,
  and §75f.

*Fix* (the manager's or E's call). Either:
- tie the caster's readiness to the *writer's gate* d = z, as `outage_declaration_signers` does; or
- require the caster to be awake from outageWinStart or the arming gate; or
- count such joiners as non-supporters, i.e. in B.

**§75g resolution.**
- The manager chose fix (a): an explicit premise `max 0 (d−η) ≤ outageWinStart` on
  OutageFirstRestoredCast. It subsumes pinning d to the writer gate z, via `outage_window_start_le`.
- B audits the anchor and late-head endpoints next; I check B's list when it arrives.

**§75h: (1) C-inv's k=2 run is valid against the original stub; fix (a) excludes it. (2) The late
HEAD carry is true when stated by cast slot, with no readiness endpoint (argued).**

*(1) The k=2 run* (Δ=2, ts s = 8s, j₁=10, b₁=77, b₀=71, joiner restart R=70).
- The joiner is joined (R ≤ ts 9 = 72).
- Pre-stop service owes it nothing: every deadline is max(τ, R)+Δ ≥ 72 > b₀.
- Post-stop service owes the honest slot-9 HEADs by max(74, 77, 70)+Δ = 79 > freeze(10) = 78.
- So its slot-9 view, cut at freeze(10), can hold a single faulty HEAD toward the faulty proposer's
  slot-10 block C′.
- *The unconfirmed point, settled.* The joiner's store holds genesis plus C′'s chain only. So J is
  genesis, which is ⪯ everything, and hmax ≤ h(C′). So C′ is viable by IsViable's first or second
  disjunct.
  - C′ is current-slot, so it is in S. Its ancestors are in S as ancestors of a current-slot block,
    so C′ ∈ viableTree S.
  - On the path, non-current children need a majority of a view with one participant, which the
    single faulty HEAD provides. C′ itself is current-slot, so it is eligible without a majority.
- So the target is C′ ⋡ a, and **the original stub is false for k ≥ 2**.
- Fix (a), awake since outageWinStart, excludes this joiner.

*(2) Late carry for OutageReaderHead, "honest HEADs cast after z_win extend a".* Index it by the cast
slot s, not by the reader time.
- **For s ≥ j₁+1, any joined honest caster works, with no readiness at an arbitrary d.**
  - Joined means R ≤ ts(s−1). ts(s−1) ≥ ts(j₁) ≥ b₁ − Δ, so b₁ ≤ ts(s−1)+Δ.
  - The honest slot-(s−1) HEADs (at ts(s−1)+Δ) are owed by max(ts(s−1)+Δ, b₁, R)+Δ ≤ ts(s−1)+2Δ,
    which is before freeze(s) = ts(s−1)+3Δ. Their blocks are relayed by the same bound.
  - So the caster's view contains every honest slot-(s−1) ballot.
  - Induction over slots: all honest slot-(s−1) participants are ⪰ a. H by HolderLine; joined
    non-holders by the induction hypothesis at s−1 ≥ j₁+1, or by fix (a) at j₁.
  - Faulty participants ⊆ B with |B| < |H|, so the honest seats (all ⪰ a) are a strict majority of
    participants. The walk's beacon and status choices then follow a, with wildcard credit as in
    §70.
  - Stale locks of a late joiner are comparable with a (§75c/e, which do not use holder status).
  - FULL readiness on a's line comes by relay from honest FULL voters.
- **For s = j₁, it needs fix (a)'s premise**, by part (1).
- **Endpoint premise:** "the cast slot s ≥ j₁+1, or s = j₁ with the caster awake since
  outageWinStart". Do not quantify over readiness at a later reader time t. That is the arbitrary-d
  defect again, since the caster's state at its own cast is what matters.
- **The long-run inductive step needs**, per slot s−1 ≥ j₁, the committee count |B_s−1| < |H_s−1|,
  where B and H are measured at that slot's own gate endpoint (`outage_vote_signer_counts`
  applies per gate), plus HolderLine for the H part.
  - After η, nobody is awake since outageWinStart, so H must be the per-gate retained set. Its
    ballots are ⪰ a by the same induction.

**§75i: OutageReaderHead's support majority near the cutoff — TRUE (argued). No counterexample.**

*Which view is scored.* `outputHead`'s `latest` is headView(s−1) ⊤ for t ∈ [ts(s), ts(s)+2Δ) and
headView(s) ⊤ for t ≥ ts(s)+2Δ, where s = slot(t). chooseStatus scores with `latest`.
- t ≥ b₁+9Δ gives ts(s) ≥ t − 4Δ ≥ b₁+5Δ. So both s and s−1 are post-stop slots
  (ts(s−1)+Δ ≥ b₁+2Δ).
- ReadyRead gives the reader's restart ≤ t − 20Δ, before every relevant cast.
- Honest slot-σ ballots are cast at or before ts(σ)+Δ: tryHead casts nothing after its deadline.
  PostStopService serves each one, and its block, strictly before ts(σ)+2Δ (`ServedBy`:
  evtTime < d).
- So at any read cut in either regime, every honest ballot of the scored slot is **held and
  resolved**:
  - σ = s−1 for t < ts(s)+2Δ;
  - σ = s for t ≥ ts(s)+2Δ, including t = ts(s)+2Δ exactly, because the cut contains the events
    strictly before it.

*The count, at endpoint d = t.*
- Every actual signer of the scored slot cast in [t − η, t] (ts(σ) ≥ t − 8Δ), so
  participants ⊆ H_t ∪ B_t, with B_t = selected ∩ ((awake in [t−η, t] \ readyAt c t) ∪ faulty t).
- The committee clause holds for committees selected at t − δ with δ ≤ η, so |B_t| < |H_t|
  (`outage_declaration_signers`, `outage_vote_signer_counts` at d = t).
- Holders' single ballots are emitted (they are awake at the cast), held, resolved and unique. All
  honest participants are ⪰ a, by HolderLine and the §75h slot induction.
- So the supporters ⪰ a outnumber P \ supporters ⊆ faulty ⊆ B_t. That gives a strict majority, and
  each sibling and status split gets at most |B_t| (wildcards included), which is < |H_t|.

*The switch.* Neither side of ts(s)+2Δ has a gap: the slot-(s−1) view is already complete, and the
slot-s view is complete at the switch instant. Near the cutoff the counts change scored slot but
not the conclusion.

### §76: genesis-rooted source reads a = ⟨genesis, st≠PENDING⟩ — candidate frozen issue when the origin is itself genesis-rooted (argued, no full run yet)

*Why genesis is special.*
- `regular`'s lock path excludes genesis-rooted nodes (`path y := … ∧ y.root ≠ sp.genesisRoot`), for
  both fast f and slow z.
- `optimistic` has no such exclusion, but it needs ¾c actual signers.
- Without an unexpired lock, nothing vetoes or anchors a node against an adversarial view during the
  outage.
- For a non-genesis a, holders hold a fast or slow lock at or above a from the pre-stop gates
  (E's bridge). For a genesis-rooted a they may hold none.

*Case split on the origin P* (a ⪯ P, P an honest pre-stop confirmation).
- **P non-genesis.** This is the case "record line and head line split right after genesis": x's
  latestConfirmed = C₁ ⪰ ⟨G,st⟩ is non-genesis. E's bridge at P gives HolderLine for P, so holders'
  ballots are ⪰ P ⪰ a. **Route (a) works**: index the holder/fast lines by P and get a by
  transitivity.
- **P genesis-rooted** (x's record is itself ⟨G,st⟩). This is reachable.
  - `getConfirmation`'s Candidate admits a genesis root with a non-PENDING status when
    genesis.slot = 0 < s.
  - It occurs if no non-genesis block on a's line gets a pre-stop majority, e.g. the pre-stop
    proposers are faulty or silent. OutagePolicy has no proposer requirement.
  - Then holders hold no lock ⪰ a: f and z exclude genesis, and ¾c optimistic support is not
    guaranteed, since the committee clause gives only > ½ retained.
  - **Status flip during the outage.** At every later slot genesis is an older split
    (`olderStatus`). Under OutageNet the adversary chooses the holders' views.
    - ⟨G,FULL⟩ → EMPTY: EMPTY is always in the domain when genesis is a viable head. With f = 0
      in the shown view, FULL is not eligible, so the holders vote ⟨G,EMPTY⟩ ⋡ a.
    - ⟨G,EMPTY⟩ → FULL: this needs a genesis envelope signed by the genesis bid's builder key 0,
      plus an available payload. That requires key 0 to be faulty, but it is not excluded.
  - After recovery the honest ballots carry the flipped status, so reads at t ≥ b₁+9Δ are
    ⋡ a = confirmedRead x T. **This would falsify frozen OutageReadPoint.**
- Still to verify before this goes to fradamt:
  - the exact genesis viability and present() behaviour (whether a stopped genesis presents
    EMPTY);
  - whether x's ready read at T can be ⟨G,FULL⟩, which needs a genesis envelope;
  - that the committee and θ conditions admit no ¾ optimistic genesis lock.

*Routes.*
- (a) is the cheapest when P is non-genesis.
- (b) "confirmedRead in the origin case is never genesis-rooted except PENDING" is **false**.
  Genesis-rooted non-PENDING records are admissible, as above.
- (c) A premise "a non-genesis or genesis-PENDING" cannot be supplied by the frozen consumer, which
  quantifies over every T. It would need a Spec change.
- Candidate protocol fixes, for fradamt:
  - drop `y.root ≠ genesisRoot` from `regular`'s lock path, so genesis status nodes can be locked; or
  - treat genesis as status-free, i.e. never present or confirm ⟨G,FULL⟩ or ⟨G,EMPTY⟩.

### §76b: concrete run refuting frozen `OutageReadPoint.protection` (hand run; no Lean witness yet)

*The three checks.*
1. **Genesis viability and present().** With genesis as the only block, genesis is a viable head
   (IsViable's first disjunct), so ⟨G,EMPTY⟩ ∈ domain.
   - At slot 1, chooseStatus at genesis is the fresh split. With no genesis envelope, F is not
     viable, so EMPTY wins.
   - At slot s ≥ 2 it is `olderStatus`. FULL needs ⟨G,FULL⟩ in dq: ReadyPayload genesis, an
     envelope signed by seat 0 (the genesis bid's builder `⟨0,_⟩`, Spec/AC.lean `genesisPayload`),
     and a strict majority f > P/2 with e ≤ f.
   - H is a non-PENDING node, so present() keeps it. headStamp resolves ⟨G,st⟩, because
     genesis.slot = 0 < v.slot.
2. **x's read can be ⟨G,EMPTY⟩ with no envelope.** The run below uses ⟨G,EMPTY⟩, so whether the
   read can be ⟨G,FULL⟩ is not needed.
3. **No ¾ optimistic genesis lock is forced.** Committee of 5 with 3 honest and 2 faulty; the faulty
   seats abstain pre-stop. Then actual(⟨G,EMPTY⟩) = 3 < ¾·5, so no optimistic lock forms.
   `regular`'s f and z exclude genesis roots (AC.lean:255), so the honest nodes hold **no lock**.

*The run.* k = 2, ΔAC = 2 (ts s = 8s); lag 28, budget 6, recovery 18. Five validators: seats 0
and 1 faulty, seats 2–4 honest, always awake and ready. Every slot's committee is all 5 seats. All
proposers are seats 0 or 1, and they never propose, so genesis stays the only block.
1. **Slots 1–5.** Honest HEADs at ts(s)+Δ are ⟨G,EMPTY⟩: fresh split at slot 1, older split with no
   envelope at slots ≥ 2. Delivery is synchronous.
   - The regular call at ts(2)+2Δ = 20 confirms ⟨G,EMPTY⟩ (P = 3, score = 3).
   - **T = 20.** x is honest, and its read is refinedTip = ⟨G,EMPTY⟩ =: a.
2. **t = 40.** Seat 0 signs a genesis envelope and sends it to every honest node. The genesis
   payload is available from 40 (Admissible avail). Honest nodes sample it by 42. From now on
   ⟨G,FULL⟩ is in the domain.
   - Pre-stop views still have e = 3 > f, so EMPTY persists through slot 6.
3. **b₀ = 51, b₁ = 53.** These satisfy T+28 ≤ b₀ and b₁ − b₀ = 2 ≤ 6.
   - The honest slot-6 HEADs, cast at 50, have pre-stop deadline 52 > b₀, so they are not owed.
     Their post-stop deadline is max(50,53)+2 = 55 > freeze(7) = 54. The adversary holds them back.
   - At 51, seats 0 and 1 send slot-6 HEADs ⟨G,FULL⟩ to all honest nodes.
4. **Slot 7 casts at 58.** Each honest slot-6 view (stamps < 54) holds its own ⟨G,EMPTY⟩ plus two
   ⟨G,FULL⟩, so P = 3, f = 2 > 1.5 and e = 1 ≤ f.
   - FULL is in dq: ReadyPayload holds, the FULL stamp of 40 is before the freeze, and freshFull is
     not applicable.
   - There are no locks, so the anchor is ⟨G,PENDING⟩ and olderStatus picks FULL. **Every honest
     node votes ⟨G,FULL⟩.**
5. **Post-stop.** All slot-7 ballots are ⟨G,FULL⟩, delivered by 60.
   - The regular call at ts(8)+2Δ = 68 confirms ⟨G,FULL⟩, and `record` sets latestConfirmed to it,
     since it is not ⪯ ⟨G,EMPTY⟩.
   - Later slots stay FULL.
6. **The read.** An honest y is ReadyRead at t = 71 ≥ b₁+18. Its read is ⟨G,FULL⟩, and
   RunExtends ⟨G,EMPTY⟩ ⟨G,FULL⟩ is false. **Protection fails.**

Premise check:
- Valid, no Excuse.
- OutageTimes holds (0 ≤ T, T+lag ≤ b₀ ≤ b₁ ≤ b₀+budget).
- OutageNet: delays are within bounds.
- EtaSleepyOn and the committee clauses hold: 3 retained honest > 2 charged in every committee and
  window.
- ACServiceBefore b₀ and PostStopService b₁ hold: every owed delivery meets its deadline.
- No proposer liveness is required.

The run needs a faulty seat 0, i.e. the key of genesis's bid builder.

*Smaller fix (Spec/AC.lean:255, in `regular`):*

    old: let path := fun y => Confirmation.Candidate Φ s y ∧ y.root ≠ sp.genesisRoot ∧
    new: let path := fun y => Confirmation.Candidate Φ s y ∧

With the fix, the pre-stop regular calls arm a fast lock on ⟨G,EMPTY⟩: c = 5 ≤ 2·3. The slot-5
lock (expiry ≥ 7) anchors the slot-7 walk at EMPTY, so no chooseStatus runs at genesis, and the
flip is blocked. The general argument is the same as for non-genesis a: lock expiry k slots
exceeds the budget.

I do not know why the conjunct exists. Proofs may rely on locks being non-genesis-rooted, e.g. E's
bridge or `nonGenesis` hypotheses, and the Astra read-back should check that. The alternative,
making genesis status-free, touches presentation and confirmation and is larger.

**§76c: R's extension of the §76b trace to OutageReaderHeadDomain(i). Valid, but it is the same root
cause, not a new issue.**

The conditions all hold:
- `optimistic` at t = 59 < ts(7)+2Δ = 60, and y has joined.
- The ⊤ view holds 3 honest and 1 faulty ⟨G,FULL⟩ slot-7 HEAD. They are resolved, since the FULL
  stamp includes the envelope at 40. Then 3·5 ≤ 4·4.
- Candidate: genesis.slot 0 < 7.
- No veto: with no lock, the anchor is ⟨G,PENDING⟩.
- `deepest` prefers the status node (rank + 1).
- The lock is ⟨⟨G,FULL⟩, 7, fast, fastExpiry = min(7+k, 7+c) = 9⟩ for k = 2, with no older fast
  lock.
- The `regular` call at 68 rewrites `f ++ z ++ live`. f and z exclude genesis, and the live clip
  keeps ⟨G,FULL⟩, because ReadyPayload holds and genesis is the only, viable, head.
- At t = 71, slot(71) = 8 ≤ 9, so the anchor is ⟨G,FULL⟩, which is incomparable with a = ⟨G,EMPTY⟩.

So clause (i) fails. The frozen statement already fails in this trace (§76b). With the AC.lean:255
fix, the slot-7 honest HEADs stay ⟨G,EMPTY⟩, anchored by the slot-5 fast lock, so the ¾ FULL support
and this lock never arise. One fix covers both.

**§76d: agreement with A3 on the fix and the timing.**

*Timing.* I agree with A3's repair. SyncUntil's delivery deadline is inclusive, so b₀ = 50 rather
than 51. The other honest slot-6 HEADs are delivered at 54, which is not < freeze(7) = 54, and this is
within PostStopService (< 55). The faulty FULL singles arrive at 51, so each view is 1 EMPTY + 2 FULL.
OutageTimes still holds: 20 + 28 ≤ 50, and 53 − 50 ≤ 6.

*Narrower fix.* `y ≠ ⟨sp.genesisRoot, .pending⟩` on the whole path closes both runs.
- §76b: the slot-5 regular (early support cut 44 ≤ b₀) gets f = ⟨G,EMPTY⟩, since 5 ≤ 2·3. Unlock at
  batch 6 keeps it: 2 conflicting, and 4 < 5. The slot-7 walk is anchored at EMPTY.
- R's optimistic extension: the honest slot-7 HEADs stay EMPTY, so there is no ¾ FULL support. Even
  so, `veto` excludes ⟨G,FULL⟩ against the live ⟨G,EMPTY⟩ anchor, since the two are incomparable.
- Batch/Beacon: `onChain_of_regular` assumes b.root ≠ genesis for b PENDING, which is the same as
  b ≠ ⟨G,PENDING⟩. `onChain_of_regular_above`'s `x.root ≠ genesisRoot` implies the new conjunct.
  Both remain valid lemmas.
- Batch/Locks.lean:497–506 inlines the old predicate and must be edited (A3).

*fastExpiry.* c = ep.fgSlots ≥ 2 (Spec/Family.lean:45, `clock`).
- With a live older fast lock of expiry (s−1)+k, fastExpiry(s) = min(s+k, (s−1)+k+c) = s+k, because
  c ≥ 1.
- Inductively from slot 1 (min(1+k, 1+c) = 1+k, since c ≥ k = 2): fastExpiry(5) = 7. The lock is
  live at the slot-7 cast (slot(58) = 7 ≤ 7).

### §77: OutageReaderStoredLocks (R, 0f1d163925): every stored lock at a later honest read cut is comparable with a — TRUE under three premises (argued)

*Two structural facts.*
- Comparability is preserved downward. `live` clips and `unlock` demotions move a target down its
  own line. If ℓ is comparable with a and ℓ′ ⪯ ℓ, then ℓ′ and a are both ⪯ ℓ, or both ⪯ a, so they
  are comparable.
- Every lock is written as a selection, or as an f/z node on a path that is ⪯ the writer's
  confirmation in that call. So it suffices that every lock-writing selection or path node is
  comparable with a.

*Case split, by when the lock is written.*
- **Before b₀, including before T, and including slow locks on a branch the outage later
  abandons.**
  - The lock is ⪯ some honest confirmation x′ ≤ b₀ (lock provenance), and a ⪯ c_x, x's
    confirmation.
  - Pre-stop synchrony gives EventSafety among honest confirmations before b₀ (the prefix kernel), so
    x′ and c_x are comparable.
  - Hence the lock and a are both ⪯ max(x′, c_x), and so comparable.
  - "Abandoned" changes nothing, since comparability does not need extension. Stale expired locks of
    sleepers are covered by the same argument, and they are dropped at the next joined casting call
    anyway.
- **During the outage.**
  - f needs c ≤ 2·score(y′). For y′ incomparable with a, every supporter is a non-holder, i.e. in
    B_d at the writer's gate d. B's classifier gives |B_d| < |H_d|, so |B_d| < c/2. So f against a is
    impossible.
  - The same holds for an optimistic selection: |B_d| < c/2 < ¾c.
  - z is ⪯ saved(σ−k+1), which is pre-stop-served (§75e), or z is not written at all.
- **After recovery**, including long-run slow writes.
  - By the §75h slot induction every honest participant is ⪰ a, so every honest confirmation is
    comparable with a.
  - z's saved window then consists of post-recovery records, which are comparable, or of pre-stop
    records.

*Minimal premises.*
1. **Non-genesis origin**, or the AC.lean:255 fix (§76). Without it the genesis status flip breaks
   the outage case.
2. **HolderLine at each writer gate's own endpoint d.**
   - The f and optimistic exclusions need "a supporter ⋡ a is not in H_d".
   - E's `OutageHolderLine` is stated for holders retained at the window end z. A node that is
     retained at an outage-interior gate d but not at z (it fell asleep in between) is in H_d but
     not covered.
   - So either state HolderLine for H_d, i.e. per gate, or run the classifier with endpoint z. With
     the second option the late-asleep node is charged in B_z, which still leaves |B| < |H| at that
     endpoint.
3. **Pre-stop EventSafety** among honest confirmations up to b₀. This is the prefix kernel, and it
   is already among R's inputs.

No counterexample under (1)–(3). The only gap I found is the endpoint mismatch in (2).

### §78: `restored_cast_walk_domain_ready`, first conjunct (E bb4ce9bd96, OutagePostWindow.lean ≈407) — A's withheld-line case is excluded by FG height accounting (argued)

*A's case.* u.target = ⟨Bu,PENDING⟩, with Bu.slot ≤ s−2. The withheld blocks W1 → W2 above Bu
reach only y, stamped after freeze(s+1). The case needs hmax > h(Bu)+1 in y's frame.

*Why the withheld line gains at most one height step.*
- An FG attestation names a height pair `(h, T)`, timeout or not (Goldilocks/Spec/FG/State.lean
  `Att`). A step h → h+1 on a chain counts rows naming that chain's height-h entry root (σ.Th).
- A quorum has q > faulty signers, so every step has an honest row naming that entry. Its honest
  signer held the entry when signing.
- Step h(Bu) → h(Bu)+1: the height-h(Bu) entry is ⪯ Bu and honest-held. Honest (timeout) rows naming
  it can be included in W1/W2, so this step is possible.
- Step h(Bu)+1 → h(Bu)+2 on the withheld line: the height-(h(Bu)+1) entry is W1 or W2. Only y holds
  them, and y is not a quorum, so no honest row names them in time. **Impossible.**
- So the withheld line gives hmax ≤ h(Bu)+1.

*Bu is viable.* With hmax ≤ h(Bu)+1 (heights elsewhere are discussed below), IsViable holds for Bu:
- either hmax ≤ h(Bu);
- or hmax = h(Bu)+1 with hj+1 < hmax;
- or hj = h(Bu). Then FG safety (faulty < q, unique justified entry per height) makes J the height-h(Bu)
  entry of Bu's line, so J ⪯ Bu.

*Bu is in S.* u is cast at ts(s)+Δ in a restored slot. Its target block is relayed to y (post-stop,
y joined) by ts(s)+2Δ < freeze(s+1). So Bu ∈ S, and ⟨Bu,PENDING⟩ ∈ dq. The same holds for every
z ⪯ P ⪯ u.target, because those blocks are ancestors stamped earlier.

*What remains: heights on side branches.* hmax could exceed h(Bu)+1 through a branch off below Bu
that carries honest rows. Excluding that needs row provenance: honest rows' sources and targets are
⪯ honest confirmations, which are comparable with u.target's line after recovery (the §66 argument,
plus Persists).

*Minimal premise, if that is not to be proved here.* A's first candidate: "a viable head in
voterDomainSet above P's block". The second candidate (no late block of slot ≤ s above P's block)
is neither sufficient, since it does not address side-branch heights, nor necessary.

### §79: `restored_cast_walk_domain_ready` (a), "the line below P is in dq" — not derivable from E's AC facts; true and sufficient with a in place of P (argued)

*(1) Not from exactly those facts.*
- Membership in dq needs viableTree S, and viability is FG-height based. E's facts are all AC-side:
  predecessor u, the path P → u.target, the frame and stamp of u's target, the envelope, a strict
  majority, and retention. None of them constrains heights.
- Counterexample shape, at the top of the line:
  - The slot-s proposer equivocates, B versus B′. Honest u gets only B′, so u.target = ⟨B′,PENDING⟩,
    and ⟨B,PENDING⟩ gets a ¾ optimistic selection (C-inv's split). Take P = u.target.
  - The holders of the B lock produce toFG rows naming B. If the FG round raises B's line by one
    height at y before v's cast, then IsViable(B′) can fail: h(B′)+1 = hmax, and hj, J are not ⪯ B′.
    Then ⟨B′,PENDING⟩ ∉ dq.
  - The failure is confined to the part of P's line above its fork with the higher line. I have not
    pinned the FG round timing that makes this concrete.

*(2) The weakest true form E can derive: replace P by a.*
- E has OutageLiveFastCompatible: live fast locks are comparable with a. With §68c (toFG reads only
  live fast locks), every honest FG row's source and target is comparable with a.
- By the §43/§66 height argument, heights rise only on lines comparable with a. So a's line is
  viable at every frame. Withheld lines gain at most one step (§78).
- a's blocks are honest-held well before any restored freeze, so they are in S.
- So "every z ⪯ a is in dq" is derivable. Status nodes on a's line are domain-ready by
  `precall_full_ready` and the envelope facts E has.

*(3) Carrying the cast with a instead of P.*
- The induction target is RunExtends a v.target. It needs only that the walk passes a.
- From the replay floor (⪯ a), each step toward a is eligible, because it is in dq by (2). The
  strict majority, all honest participants being ⪰ a by the §75h induction (charged B < H), gives
  the lead. So the walk reaches a, and anything after a extends a.
- The strict majority alone cannot replace (a): eligibility requires dq ⟨C,PENDING⟩ whatever the
  scores are.
- Recommendation: restate conjunct (a) as "every z ⪯ a is in dq" (or ⪯ max(floor, a)). Drop P from
  it. P stays only in the IH bookkeeping.

**§79b: correction. P is E's fixed pre-stop origin.**

1. In §79, "a" meant the confirmed read. My counterexample took P to be u's current target, which
   misread E's P.
2. **For the fixed origin P, "every z ⪯ P is in dq" is TRUE** (argued). The equivocation sketch does
   not reach it.
   - *Rows.* Before b₀, honest confirmations are pairwise comparable (prefix kernel), and row
     sources and targets are ⪯ honest confirmations. So pre-stop rows are comparable with P. In and
     after the window, E's live-fast line for P plus toFG provenance (§68c) make honest rows
     comparable with P.
   - *Heights.* Heights then rise only on lines comparable with P. Withheld lines gain at most one
     step (§78).
   - *Viable heads.* Every viable head above a node of P's line is either ⪰ P, or on P's line. An
     equivocating slot-s pair B/B′ sits above P, so whichever sibling is higher is a viable head
     ⪰ P, and P's line stays in viableTree.
   - *Stamps.* P's blocks were accepted by honest nodes before b₀. They reach y by
     max(τ, b₁, R)+Δ ≤ b₁+Δ < freeze(s+1) = ts(s)+3Δ, since s ≥ j₁ gives ts(s) ≥ b₁ − Δ. The higher
     line is current-slot, so it is in S, or §78 bounds it.
   - *FULL status nodes on P's line.* Their envelopes are pre-stop, relayed by the same bound, and
     `precall_full_ready` applies.
3. **Bridge.** Domain for P comes from §66-style row provenance, relative to P. No rebasing of the
   induction on a is needed. The cast then extends P by the strict majority (all honest ⪰ P by E's
   P-line), so the P-conclusion stepLate needs survives.

### §80: restricted-set line viability for A's `restored_cast_walk_domain` — case split; one residual needs an FG timing fact

Setup. X ⪯ P, with Bx its block. Every honest row in y's cast store is comparable with X (row
provenance for P, §79b). X's blocks are stamped at y before freeze(s+1). They are pre-stop, so they
reach y by b₁+Δ < ts(s)+3Δ, and every ancestor of X is stamped no later. viableTree S needs only
Bx ∈ S and some viable W ∈ S with Bx ⪯ W, not the whole intermediate line.

*Height facts.*
- (H1) A block off X's line, i.e. with fork Y ≺ Bx, has height ≤ h(Y)+1 ≤ h(Bx)+1. Its entries
  beyond the fork have no honest rows, since honest rows are comparable with X and cannot name side
  entries above Y (§52/§78).
- (H2) If hmax ≤ h(Bx)+1, Bx is viable.
  - Nontight: h(Bx) ≥ hmax−1.
  - Tight, hj = hmax−1: J is honestly named, so J is comparable with X. If J ⋠ Bx then J ≻ Bx at
    height h(Bx) = hmax−1, so h(Bx) = hmax−1 and J is on Bx's line above Bx. Then Bx is not viable,
    but J is a viable head ⪰ Bx. J ∈ S? See the residual.

*Case split at y's cast.*
- **U. No viable head is in voterSet.** Then voterDomainSet is the whole tree, and R's
  `outage_fg_viable_at_call` applies directly.
- **R1. Some viable head in S is ⪰ Bx**, or Bx itself is viable. Then Bx ∈ viableTree S. Take W′
  to be that head (Bx itself when (H2) applies nontight).
- **R2. Every viable head in S is off X's line.**
  - By (H1) each such head has height ≤ h(Bx)+1. Viability needs height ≥ hmax−1, so
    hmax ≤ h(Bx)+2.
  - If hmax ≤ h(Bx)+1, then (H2) puts us in R1, or in the tight J ≻ Bx sub-case.
  - **Residual:** hmax = h(Bx)+2 nontight, or the tight J ≻ Bx sub-case, where every viable head
    ⪰ Bx (the height-(h(Bx)+1) entry E1 on X's line, or J) was stamped at y after freeze, while a
    height-(h(Bx)+1) side head was stamped before it.
  - The step to h(Bx)+2 needs honest rows naming E1. Their signers held E1 when they signed. If
    those rows were signed by ts(s)+2Δ, relay puts E1 at y before freeze, E1 ∈ S is viable at
    height hmax−1, and we are in R1.
  - So the residual reduces to one FG timing fact: *every entry named by an honest row counted in
    y's cast frame was held by some honest node by ts(s)+2Δ*, or directly, was held by y before
    freeze(s+1). I have not checked the FG round schedule. If it does not hold, make it a premise.

*Answers to A.*
1. W′: Bx when it is viable; otherwise E_{hmax−1} on X's line (the self-entry at height hmax−1),
   or J in the tight case, or the in-S viable head ⪰ Bx. In case U, use the whole-tree lemma.
2. Bx ∈ S because all of X's blocks are pre-stop-stamped before freeze. Ancestors are stamped no
   later, which covers every z ⪯ X. W′ ∈ S is the residual timing fact.
3. Height bound: (H1). Off-line heights are ≤ fork height + 1, because honest rows are comparable
   with X (`outage_fg_viable_at_call`'s hypothesis). On X's line, an extra step needs honest rows
   naming the entry.

### §80b: the timing binder. The full stamp form is FALSE; the voterSet form (stamped before freeze, or below a current-slot block of y's frame) is TRUE (argued)

*Facts used.*
- `Store.attest` names `σ(Th(src))` (FG/Store/Duties.lean). An honest row therefore names the entry
  E = Th(src) ⪯ src, where src is the toFG source.
- toFG is the beacon of the deepest domain node ⪯ a live fast lock ℓ (§68c). So E ⪯ src ⪯ ℓ.
- Attest runs only at public times, and `IsPublic t := Δ ∣ t` (Params.lean:45). The duty order is
  tick, then propose and offer, then receive, release, attest.
- At equal clock, y's cast tick precedes all deliveries, and y's own attest comes after its tick.

*F2's sketch (full binder false).* Valid. An honest attester optimistically confirms the slot-(s+1)
proposal C through a zero-delay chain at ts(s+1): proposal, then early casts, then optimistic in the
receive phase. It attests at ts(s+1) in the same duty list. If C starts a new height then
E = Th(C) = C, and a faulty slot-(s+1) block carries the row to y before its cast. C is then stamped
at ≥ ts(s+1) > freeze. So "targetStamp < freeze" fails. But C is current-slot, so it is in voterSet
anyway.

*Narrower fact: every honest-named E in y's cast store has its line in voterSet.* By the lock ℓ ⪰ E
behind the row:
- ℓ has an honest supporter whose slot-σ HEAD is ⪰ ℓ ⪰ E. For f this follows from c ≤ 2·score
  and |B| < c/2; for optimistic, from ¾c > faulty. That supporter held E at its cast.
- **σ ≤ s.** The cast was at or before ts(s)+Δ (or earlier, pre-stop). The relay
  (ACServiceBefore, or PostStopService since s is restored) delivers E and its ancestors to y by
  ts(s)+2Δ < freeze(s+1). So the line is stamped before freeze.
- **σ = s+1** (an optimistic slot-(s+1) lock).
  - The row must be in y's store at y's cast tick ts(s+1)+Δ. Rows are signed only at public times,
    and a row signed at ts(s+1)+Δ arrives after the tick. So it was signed at ts(s+1), the
    optimistic selection happened by ts(s+1), and the supporters' early casts and acceptance of the
    current-slot target C ⪰ E happened at ts(s+1).
  - The relay of their acceptance reaches y strictly before ts(s+1)+Δ (`AcceptedBy`:
    evtTime < deadline). So y holds C at its cast, E ⪯ C, and E's line is below a current-slot block
    of y's frame, hence in voterSet.
- Rows signed before the window name entries held before b₀. Those are relayed by
  ACServiceBefore, or post-stop by b₁+Δ < freeze(s+1).

So the binder A needs should read "stamped before freeze **or below a current-slot block of the
cast frame**" (voterSet membership), not the stamp alone. That is also what `voterDomainSet`
actually uses.

**§76e: Main's new named input `nonGenesis` (base d04ecadd55, OutageReaderLaterCasts.lean:521) is
FALSE, and it stays false after the AC.lean:255 fix.**
- `OutageOriginNonGenesis r T b₀ a` says: a ≠ ⟨G,PENDING⟩ → every OriginBy P with σ-slot ≤ T and
  a ⪯ P has P.root ≠ genesis.
- In the §76b run (as corrected by A3), a = ⟨G,EMPTY⟩. The regular confirmation at 20, at slot ≤ T, is
  an honest SlottedConfirmation of ⟨G,EMPTY⟩. So P = ⟨G,EMPTY⟩ is an origin with genesis root, and
  the input fails.
- The input is a statement about confirmations, not locks, so the AC.lean:255 fix (lockable genesis
  status children) does not change it.
- The fix makes the frozen statement true (§76c/d). So with the fix, the genesis-rooted-origin case
  has to be *proved* (the protection then comes from the ⟨G,st⟩ fast lock), not excluded by this
  premise.
- Current state: the base still has the old AC.lean:255 line, and Main assumes a false input. That
  is consistent, since the input is a hypothesis, but it is not dischargeable.

**§80c: C-inv's early-cast case against §80b's σ = s+1 arm.**

1. **Valid against the binder as formalised.** §80b assumed the cast is at the deadline tick, so
   that every row counted was signed by ts(s+1) and C reaches y first.
   - y's early cast on Y needs Y current-slot, `ready H`, and a walk to Y. It happens before
     C's relay arrives.
   - x's row, signed at the public time ts(s+1), is carried by Y. So y's store holds a row naming
     E, with E stamped after freeze and no current-slot block of y's store above it.
   - Note: the row sits in Y's payload, but E is not on Y's chain. So it raises no height on any
     chain y holds, except via E's own block. The binder over "rows in the call store" is
     strictly stronger than what heights use.
2. **What the early cast actually needs. A different route, with no timing.**
   - tryHead's early branch casts only if H's beacon Y has slot s+1 and `ready H`. The walk reached
     Y only through eligible steps: each step requires dq ⟨C,PENDING⟩, so C ∈ viableTree S.
   - Y is current-slot, so Y ∈ S and its ancestors are in S. Y ∈ viableTree S, and having no
     descendants, Y is a viable head in S. Hence **every block ⪯ Y above F is in viableTree S**.
   - FULL edges on the path were checked by inDomain (`freshFullReady` and readiness) when the walk
     crossed them.
   - So P's line is in dq as soon as Y ⪰ P. That holds when the walk does not deviate from P's line.
     A deviation at a split below P would need P's child to be ineligible while a rival line reaches
     the viable current-slot Y. The strict majority (all honest ⪰ P) excludes a rival lead, and (H1)
     bounds rival heights.
   - I have not closed "Y ⪰ P" fully. It is the same majority/eligibility step as at the deadline,
     but with the walk's own eligibility in place of the timing binder.
3. **Recommendation: (a).** Restrict the named-line timing binder to deadline casts (§80b holds
   there). Treat early casts by the walk-head route above: a current-slot viable H gives its whole
   line in voterSet, and no timing is needed. Optionally, narrow the binder to rows counted toward
   heights, i.e. included on a chain through the named entry.

**§80d: the early-cast `timing` gap (F2, C-inv), checked against the FG transition. Supersedes
§80c (1)–(2).**

Setting: `frozen_viable_line` and `restored_cast_walk_domain_ready_of` at 25ea206f4f. The
voterSet at slot s+1 has freeze ts(s)+3Δ. The conclusion needed is: some viable W ⪰ Bx (P's
block) whose whole line is in `voterDomainSet`.

1. **The scenario as stated is invalid.** `stateTransition` asserts `validAtt` of every row
   against the parent's state σ(Z):
   - either a.h = σ(Z).h and a.T = σ(Z).Th, where Th is a block on Z's chain;
   - or an older vote with a pending finality pair and a.h < σ(Z).h.

   An honest row naming E has a.h = σ(E).h, because the voter's head chain contains its
   Th = E. With Z = parent(Y) = E's parent D:
   - the first form needs Th(D) = E, but E is not on D's chain;
   - the second needs σ(D).h > σ(E).h ≥ σ(D).h.

   So Y is refused. In general, the carrier Y of an honest row naming E either:
   - (i) has parent ⪰ E. Then Y's slot > s, so Y is the current slot s+1, since the cast is before
     ts(s+2). So E lies below a current-slot block, which is the right disjunct of `timing`; or
   - (ii) carries the row in older-vote form, with σ(parent Y).h ≥ σ(E).h + 1 = hmax.

   Honest rows naming E are signed after E's release. E is stamped by y after the freeze, so it
   reached no honest node before ts(s)+2Δ (post-restore relay within Δ). So such rows are slot-(s+1)
   votes, and Y is current-slot in case (ii) too.
2. **Residual case (ii): `timing` can fail as stated, but the conclusion survives.**
   - Y is current-slot, so Y and its whole line are in voterSet.
   - Heights are monotone along a chain, so σ(Y).h ≥ hmax and Y is viable.
   - **Y ⪰ Bx.** Let Z' = parent Y at height hmax. Its entry E_Z at hmax−1 is honestly named
     (`entry_att_of_lt`: a q-quorum > faulty), so E_Z is comparable with Bx (`hTargets`).
     - If Bx ⪯ E_Z, then Bx ⪯ Y.
     - If E_Z ≺ Bx, then h(Bx) ≥ hmax−1. Bx is not viable, so h(Bx) = hmax−1, hj = hmax−1 and J ⋠ Bx.
       J is honestly named (`J_entry_hj`), so Bx ≺ J. But Th(J) = J at hmax−1 forces
       h(parent J) = hmax−2 < h(Bx) with Bx ⪯ parent J, which contradicts monotonicity.

   So W := Y witnesses `frozen_viable_line`, and every z ⪯ P is in dq. Nothing here uses the cast
   time, so early and deadline casts are alike.
3. **Fix.** `restored_cast_walk_domain_ready_of` is not false. Its `timing` premise is stronger
   than the proof needs and cannot be discharged in case (ii). Replace `timing`'s conclusion by
   the disjunction "E's line is stamped before the freeze or below a current-slot block,
   **or** some current-slot block in the store is viable and ⪰ Bx". In `frozen_viable_line`, the
   new arm gives W directly. Discharge: case (i) gives the old right disjunct; case (ii) gives the
   new arm by the argument in point 2. No early/deadline split is needed. §80c's
   "walk-head route" is unnecessary and withdrawn.

**§80e: correction to §80d (2), the older-vote carrier (F2's objection; A's FULL-binding question).**

0. **F2 is right.** `Family.ingest` drops only *future*-slot items (`futureSlot`). FG rows carry
   no slot, and `stateTransition` checks only σ(parent).s < Y.slot. So a faulty proposer of an
   old slot s' ≤ s can build Y after ts(s+1). Y carries the honest row naming E as an older vote,
   and y receives it after the freeze but before its cast. Y is viable and ⪰ Bx, but it is
   neither current-slot nor stamped before the freeze. §80d's sentence "so Y is current-slot in
   case (ii) too" is withdrawn. Case (i) stands, as F2 checked.
1. **Facts that hold in every case** (no cast timing used):
   - (a) h(Bx) ≤ hmax−2. If h(Bx) = hmax−1 and Bx is not viable, then hj = hmax−1 and J ⋠ Bx. J is
     honestly named, so Bx ≺ J. But Th(J) = J puts J's parent at hmax−2 above Bx, which contradicts
     monotone heights.
   - (b) A block W at height hmax has an honestly named entry at hmax−1. That entry is comparable
     with Bx and, by (a), strictly above Bx, so W ⪰ Bx.
   - (c) For FULL P, that row is compatible with P (`rows`) and its target is strictly above Bx,
     so RunExtends P ⟨entry, PENDING⟩, and every W above the entry carries P's binding. This answers
     A's question (2): yes, whenever the witness lies above an honestly named entry above Bx. That
     covers every height-hmax witness, and every witness at hmax−1 whose hmax−2 entry is ⪰ Bx.
2. **The hmax entry is not a witness either.** Honest rows naming the hmax−1 entry E_X may all be
   signed at ts(s+1) (early casts) by voters that received E_X after ts(s)+2Δ. So E_X, the hmax
   block X (old slot, built late) and the carrier Y can all be stamped by y after the freeze and
   lie below no current-slot block.
3. **Candidate run against the domain conclusion itself.** It is a sketch, not yet checked against
   honest FG voting or the OutagePolicy counts.
   - T' is an entry at hmax−2, with Bx ≻ T' at the same height (by 1(a)).
   - Pre-freeze, y holds a faulty branch V off T'. V's child enters hmax−1 by justifying T' with the
     public honest rows (hmax−2, T'); this is valid because Th of the parent is T'.
   - On Bx's line, E_X (slot s' ≤ s−δt, withheld until after ts(s)+2Δ) is named by honest early
     casters at ts(s+1).
   - A late old-slot X carries q rows (hmax−1, E_X) and reaches hmax by **timeout**
     (E_X.slot + δt ≤ X.slot ≤ s). So hj stays ≤ hmax−2, and V is viable through hj+1 < hmax.
   - Justification would make J an entry at hmax−1, which by 1(b) is ⪰ Bx; that would end V's
     viability.

   Then voterSet holds the viable V, so voterDomainSet = voterSet. But no block ⪰ Bx in voterSet is
   viable: they are at height ≤ hmax−2 or late and old-slot. So Bx ∉ viableTree(voterSet), and
   "every z ⪯ P is in dq" fails. If y casts early in this run, its head is current-slot, so the
   walk found a current-slot viable W. That W must branch below Bx (a faulty slot-(s+1) child on
   V's side), or W ⪰ Bx and the arm holds.
4. **Status.**
   - The third arm, and any arm built from the carrier or the hmax entry, cannot be discharged in
     case (ii).
   - The conclusion of `restored_cast_walk_domain_ready_of` is then in doubt, through the timeout
     route of 3 (V viable via hj+1 < hmax with all hmax−1/hmax blocks above Bx late).
   - Two ways remain to rescue it:
     - (α) exclude the configuration in 3 using the cast's own facts: y's live lock / anchor ⪰ P
       (`fast`), the prior honest slot-s vote u with target ⪰ P held before the freeze, and the
       honest early casters' view at ts(s+1);
     - (β) weaken what the downstream asks of dq to "P's line is in dq **or** the walk's head is
       ⪰ P by the anchor/veto". The veto against a live lock ⪰ P already removes V's branch from
       the walk, even though dq lacks Bx.

   I recommend checking (β) first. The anchor argument does not depend on stamps.

**§80f: rescue (β) for E's stepLate. The interface is sufficient; its first arm is not available.**

1. **Lemma form (E agrees).** At y's casting call (WalkInput sp q false A, q.walkDomain = some (aq, dq)):
   `Extends q.frame P aq ∨ (∀ z, Extends q.frame z P → dq z)`, plus the existing deadline readiness of the
   FULL ancestors below P. The emitted target then extends P:
   - the first arm by `headWalk_extends` (the walk starts at the anchor beacon) and
     `tryHead_target_of_walk_le`, with no veto needed;
   - the second arm by strict cover.
2. **The first arm, anchor ⪰ P, does not follow from E's premises.**
   - `atCut`, `stored` and `fast` (OutageLiveFastCompatible) give *comparability* of existing locks
     with P. They say nothing about whether any lock exists.
   - The anchor is the deepest clipped live target after `unlock`, defaulting to ⟨F, PENDING⟩.
   - **Fresh joiner.** `restart` keeps the locks (AC.lean:410), but a sleeper's locks expire
     (expiry ≤ slot + k). Take y with restartTime ∈ (ts(s−1), ts(s)]. Then y is `joined` for slot s+1
     but not for slot s, so it ran no tryHead, optimistic or regular tick at slot s and has no live
     lock. Its anchor is F, and F may lie ⪯ T' in §80e's configuration.
   - **Awake y.** A live lock ⪰ P needs one of:
     - an f-lock, which needs an absolute majority (committeeSize ≤ 2·score, §41);
     - a z-lock, which needs a full saved window of k−1 slots;
     - an optimistic lock, which needs ¾ of the committee.

     None of these is guaranteed under sleepy participation.
3. **Combined with §80e (conditional on C-inv validating that run).** Take a fresh joiner y and a
   faulty slot-(s+1) proposer that shows y only a current-slot block V'' on V's side. V'' is viable
   via hj+1 < hmax.
   - The walk starts at F and reaches T'.
   - T' is at height hmax−2, so it is not a viable head. `headWalk` then makes every domain child
     eligible with no vote test.
   - Bx's child is not in dq, and V's child is. So the walk descends to V''. V'' is current-slot and
     ready, so y early-casts on it.
   - The target is incomparable with P, so **stepLate's conclusion fails**.

   It is then a statement-level failure of the restored carry for early casts, not a proof gap.
   Honest slot-s votes (all ⪰ P) do not help: below a non-viable beacon the walk ignores weights.
4. **Status.** (β) as an interface is right. Producing its first arm needs a lock-existence fact the
   present induction lacks, and §3 says that fact is false for fresh joiners. Everything now turns on
   whether the FG part of §80e is realisable: a timeout to hmax through late old-slot blocks while a
   pre-freeze rival V at hmax−1 stays viable. FG attestation times are multiples of Δ (§80b), so rows
   signed at ts(s+1) can reach y's early call.

**§80g: the (β) producer.** Claim: "at a restored late cast, the post-unlock anchor is ⪰ P, or every
z ⪯ P is in dq".
- This is exactly the negation of §80f §3. For a fresh joiner the anchor is F (no live locks), and
  in §80e's run dq misses Bx's line.
- In that run every honest row is comparable with P. dq misses Bx's line because of *stamps* (the
  restricted voterSet holds the pre-freeze viable V and no viable block ⪰ Bx), not because of a
  lock or row on the competing branch. So the suggested route "no lock ⪰ P ⇒ anchor ≤ P ⇒ rows
  comparable with P suffice" fails at its last step.
- The producer is true iff §80e's FG run is not realisable. No route avoids that question.
- If C-inv refutes §80e, the route is the second arm via `frozen_viable_line` with the timing binder
  as proved: deadline casts per §80b, and case (i) for early casts.

**§80h: the §75g-style escape for §80f's fresh joiner.**

Classifier (`outage_vote_signer_counts`, `outage_declaration_signers`) at endpoint z, for a slot-s'
vote with z−η ≤ ts(s'):
- R_z = readyAt c z, with Ready = honest and awake on [z−c−1, z], and c = max(cDur, η−1) = η−1
  (η = (12k+7)Δ ≥ cDur);
- B = (awake in [z−η, z] \ R_z) ∪ faulty.

1. **Is the joiner charged to B?** Only at some endpoints. Take the joiner y with restart
   ρ ∈ (ts(s'−2), ts(s'−1)] casting at slot s'.
   - y ∈ R_z iff z−η ≥ ρ, i.e. z ≥ ρ+η.
   - The lemma allows z up to ts(s')+η > ρ+η. So y is in B for z < ρ+η and **in H for
     z ∈ [ρ+η, ts(s')+η]**.
   - In general, R_z at a late z only says "awake since z−η", which can be as late as ts(s'). So a
     restriction to "retained at its gate" cannot be read off H. It must be indexed by the
     consumer's endpoint: carry RunExtends P v.target for casters in R_z of each consumer.
   - An R_z-caster at a late z is no better off than the joiner: it has been awake since
     ≤ ts(s'), with no lock guaranteed.
2. **Consumers.**
   - E's own `slowStep` (regular writer) uses endpoint d = ts(s'+1)+2Δ < ρ+η, so the joiner is in
     B there and is not needed.
   - I have not checked OH's head majority, B's gate cover or C-rows' Later. Each owner should state
     its endpoint z relative to the counted slot s'. Any consumer with z ≥ ts(s'−1)+η (roughly)
     needs the casts of signers who are awake only since about ts(s'), which is the joiner class.
3. **Does C-inv's run still matter with the restriction?** Yes, unless every caster in R_z holds a
   post-unlock live lock ⪰ P.
   - Even at an early endpoint, an R_z caster is awake for about η ≈ 3k+2 slots. It holds a slow
     z-lock ⪰ P only if its whole saved window (k−1 slots) lies after the restore and each regular
     tally confirmed.
   - For s' ∈ (j₁, j₁+k] the window reaches into the outage. There saved = none (or stale), so no
     z-lock. Pre-stop locks have expired, and f and optimistic locks need absolute thresholds.
     Such a retained caster can have anchor F, and §80e's run applies to it unchanged.
   - So the restriction defuses only the joiner variant. The §80e question survives for retained
     casters in the first k restored slots.

**§80i: C-inv refutes §80e(3), and I agree. §80e(3), §80f §3 and §80h (3) are withdrawn.**

The failing step is "honest early casters at ts(s+1) name E_X".
- E_X is stamped at y after the freeze, so no honest node held it before ts(s)+2Δ, by post-stop
  relay. Hence no honest slot-s target, lock or anchor is ⪰ E_X.
- Any honest node holding E_X's line by ts(s+1) holds V's justification of T', so J = T'. Its
  hmax' is hmax−1, since there is no X yet. So the P-line blocks at height hmax−2 that extend J are
  viable heads.
- At a viable beacon, `headWalk` enters only a current-slot child or a child with a majority of
  participants. The child toward E_X is old-slot (its slot ≤ E_X.slot ≤ s) and has faulty-only
  slot-s score, which loses to the honest participants (|B| < |H|).
- So no honest head, lock or toFG source is on E_X's line before ts(s+1)+Δ. Hence no honest row
  names E_X, X cannot time out (f < q), and Bx stays viable at y.

Rows signed at ts(s+1)+Δ do not reach a deadline call, because the tick comes first
(`deadline_cast_is_tick`).

**Consequence: the residual FG timing fact.** Any honestly named entry E ⪰ Bx at hmax−1 in y's
call store was either held by an honest node by ts(s)+2Δ or is current-slot. In the first case
relay puts E and its line in y's store before the freeze. In the second, E lies below a
current-slot block (itself). This is exactly the **original two-arm `timing`**, for early and
deadline casts alike. So:
- (β)'s producer holds through its second arm (`frozen_viable_line`);
- A's third arm and the §75g endpoint restriction are unnecessary;
- stepLate is not threatened.

**Still to mechanise.** C-inv's sketch must be generalised from the §80e shape to an arbitrary
old-slot E. Its premises are: the honest slot-s votes are all ⪰ P, and they are delivered to every
honest node before ts(s)+2Δ; and |B| < |H| among slot-s participants.

**§80j: C-inv's h(Bx) ≤ hmax−3 run. The §80i residual is withdrawn and the split is by h(Bx).**

1. **C-inv is right about the residual and the premise, but the conclusion survives.**
   - The run has h(Bx) = hmax−3 and a withheld line Bx ≺ T2 (hmax−2) ≺ E (hmax−1). Early casters
     hold E, so their hmax is hmax−1 and D_u is not viable. Their walk crosses the non-viable region
     with no vote test and casts on a current-slot C ⪰ E, naming E.
   - So the §80i residual ("an honestly named E ⪰ Bx at hmax−1 that is not current-slot was held
     honestly by ts(s)+2Δ") is false. Two-arm `timing`, quantified over every such E, is false too.
     §80i's "drop the third arm" is withdrawn.
   - In this very run, though, V is a child of parent(E) ⪰ T2 ⪰ Bx. So V ⪰ Bx, V is viable, and V is
     stamped before the freeze: V is itself a frozen viable line above Bx. Only the premise fails,
     not `frozen_viable_line`'s conclusion.
2. **C-inv's split is correct.**
   - **(H1):** if a viable W does not extend Bx, then h(Bx) = hmax−2.
     - W is viable, so h(W) ≥ hmax−1. The entry e at height h(W)−1 on W's chain is honestly named
       (`entry_att_of_lt`), so it is comparable with Bx. e ⪰ Bx would give W ⪰ Bx, so e ≺ Bx.
     - Hence h(Bx) ≥ h(e) ≥ hmax−2. Together with §80e 1(a), h(Bx) ≤ hmax−2, so h(Bx) = hmax−2.
   - **Early cast.** Its head H is current-slot and lies in viableTree(voterDomainSet). So some
     viable W ⪰ H is in the domain set, and W is current-slot. W's line is in voterSet; if voterSet
     has no viable block, the domain set is the whole tree, which contains it anyway.
     - If h(Bx) ≤ hmax−3, (H1) gives W ⪰ Bx, which is the third arm.
     - If h(Bx) = hmax−2, the two-arm argument of §80i is needed. I accept that it holds, with one
       loose end: the case J ⋠ T'. There J ⪰ Bx would be an honestly named entry at hmax−2. It must be
       shown either held early or ≤ the honest view's own J.
   - **Deadline cast.** F2's `restored_named_line_at_deadline_cast` (two arms) covers it.
3. **FULL P.**
   - **When h(Bx) ≤ hmax−3, the binding is automatic.** The third-arm witness W' ⪰ Bx has
     h(W') ≥ hmax−1 ≥ h(Bx)+2. So the entry e at height h(W')−1 on W''s chain is honestly named and
     has h(e) ≥ hmax−2 > h(Bx), hence e ≻ Bx strictly. `rows` gives RunExtends P ⟨e, PENDING⟩, and
     W' ⪰ e carries P's binding.
   - **When h(Bx) = hmax−2, the binding can fail.** Take W' at hmax−1 whose entry e is Th(Bx) ⪯ Bx.
     The block where W' entered hmax−1 need not be honestly named, so W' may sit on Bx's EMPTY side
     while P = ⟨Bx, FULL⟩. Then `domain` at P needs a FULL child of Bx in the viable tree, and W' does
     not supply one. In this regime the two-arm route applies instead: its witness E at hmax−1 is
     honestly named and strictly above Bx, and `rows` gives the binding as now.
4. **Recommended binder.** Index the arms by h(Bx):
   - h(Bx) = hmax−2: the original two arms;
   - h(Bx) ≤ hmax−3: "∃ current-slot viable C ⪰ Bx". Here RunExtends P ⟨C, PENDING⟩ for FULL P
     is a consequence, by point 3, not an extra premise.

   With that change `frozen_viable_line` needs nothing new. Deadline casts keep two arms throughout.

**§80k: C-inv's J line for the h(Bx) = hmax−2 regime.**

1. **Points 1–3 are confirmed.**
   - An entry at hmax−2 has its parent at hmax−3, so it cannot be strictly ⪰ Bx; it equals T'.
   - A justification at hmax−2 is honestly named (f < q), so it equals T'.
   - hj = hmax−2 gives J = T' ⪯ D_u. hj ≤ hmax−3 gives hj+1 < hmax_c. Either way D_u is viable.
   - Point 2 applies `outage_replayed_row_pending_compatible` at the caster's own honest cut, which is
     legitimate: the lemma is stated per honest cut, not only for y.
2. **Point 4 stays open, and rephrasing the arm does not close it.**
   - The rephrased arm, "∃ viable W ⪰ Bx stamped before the freeze or current-slot", is the right form:
     it is exactly what `frozen_viable_line` consumes. But it must still be produced.
   - **Branch R1 (E' held by ts(s)+2Δ).** E' is in y's store before the freeze and ⪰ Bx. It is
     viable in y's view only if hj_y+1 < hmax or J_y ⪯ E'.
     - If J_y is a different entry at hmax−1, then J_y is ⪰ Bx (it is honestly named, so it is
       comparable with Bx, and its height exceeds h(Bx)). J_y is viable, but its stamp at y is the
       same question again.
     - X ⪰ E' at height hmax is always viable, but it need not have been held early.
   - **Late branch.** The induction does not close by the walk argument. When the signer's
     hmax_c = hmax, which an earlier, early-held E'' at hmax−1 can supply, the P-line region at
     hmax−2 is not viable for that signer. At the fork between E'''s line and a late old-slot line L,
     both children carry only faulty or zero slot-s score. The tie is broken by root, so an honest
     signer can be steered onto L. So "earliest late-named entry" cannot be excluded by the walk alone.
   - In both branches, the candidate witnesses for y are an early-held E'' or E' at hmax−1, or a
     block at height hmax. What is missing is a viability or stamp fact about them. No contradiction
     is available.
3. **The FULL binding is fine whenever the witness is ⪰ an honestly named entry at hmax−1 that is
   ⪰ Bx.** h = hmax−1 > h(Bx), so the entry is strictly above Bx and `rows` gives the binding. That
   covers E', E'' and J_y.
4. **Remaining obligation**, regime h(Bx) = hmax−2, only when some block of height ≥ hmax exists
   before ts(s+1): exhibit a viable W ⪰ Bx in y's store whose line is pre-freeze or below a
   current-slot block. W ⪰ Bx plus an honestly named hmax−1 entry gives the binding by 3. I have
   neither a proof nor a counterexample.
   - Candidate route: y's own early-cast head W' (current-slot, viable). If W' ⪰ Bx, its binding
     needs the hmax−1 entry, and with y's hmax = hmax, W' at hmax has an honestly named hmax−1 entry
     ⪰ Bx, so it is fine.
   - Sub-case still to settle: W' at hmax−1 branching below Bx (by (H1)) while y's hmax = hmax.

**§80l: C-inv's closure of the §80k sub-case is confirmed, with four precisions.**

The sub-case is h(Bx) = hmax−2, y's hmax = hmax, and y's early head W viable at hmax−1 branching
below Bx.

1. **Step 1 holds.** A justified J_y at hmax−1 is honestly named, and its height exceeds h(Bx), so
   J_y ⪰ Bx. Then J_y ⋠ W. So hj_y+1 < hmax, and every block of y's store at hmax−1 is viable. An
   early hmax−1 entry ⪰ Bx, together with its line, is in S. That answers §80k's R1 objection.
2. **Step 2 holds.** The four precisions:
   - **(a) Boundary.** Define *early* as "held by an honest node strictly before ts(s)+2Δ". This
     is what relay needs for stamp < freeze. It is what the events supply: slot-s votes are cast at
     ≤ ts(s)+Δ, optimistic locks before ts(s)+2Δ, and a regular tick at ts(s)+2Δ sees only blocks
     received earlier, because the tick precedes deliveries at equal clock.
   - **(b) Event class.** It must include toFG sources and walk anchors. Anchors are clipped live
     lock targets, and `unlock` only moves them down, so they target earlier events. Rows name
     Th(src) with src ⪰ Z. So "the first late event" is well-founded.
   - **(c) Slot-s events cannot hold a late block at all**, since all of them happen before
     ts(s)+2Δ. Only slot-(s+1) events before y's cast matter, and they score slot-s ballots.
     - **Walks.** `Declaration.score` gives wildcard credit only to signers with more than one held
       ballot, that is to faulty signers. So score(C) ≤ |O ∩ participants|. Given premise (i),
       H ⊆ participants, the majority fails: 2·|O| < |O| + |H| ≤ |participants|.
     - **Optimistic locks.** These need ¾ of the committee and fail the same way.
     - **Regular slot-(s+1) locks.** These come at ts(s+2)+2Δ, after y's cast.
   - **(d) Path heights.** Take C to be the *lowest* late block on the path above Bx. A block
     strictly between Bx and C at hmax−1 would make its hmax−1 entry early, which the case
     excludes. So that block sits at hmax−2 with Th = T' and is viable for the node.
3. **Step 3 holds.** E (⪰ Bx, honestly named in y's store) is early, so it is in S and viable by
   step 1, or current-slot. The FULL binding holds because E is an honestly named hmax−1 entry
   strictly above Bx.

**Verdict.** The existential arm "∃ viable W ⪰ Bx in S" is provable in the h(Bx) = hmax−2 regime.
The full early-cast binder is the existential with witnesses:
- E or an early hmax−1 entry, when h(Bx) = hmax−2;
- y's current-slot head line, when h(Bx) ≤ hmax−3 (by (H1));
- and, for deadline casts, F2's two-arm lemma.

Premises to add: H's slot-s ballots are held, before the freeze cut, in every honest view at slot
s+1, and |O| < |H| at slot s.

**§80m: `named_entry_early_or_current` (C-inv 97d273858e) and the W′ split.**

1. **The manager's point (1) is right.** §80l step 3 was mis-stated: "E is early or current-slot"
   was derived only inside case 2 (no early hmax−1 entry ⪰ Bx).
   - In case 1 an early, honestly named Z ≠ E exists. Some casters then reach hmax_c = hmax through
     a late old-slot X″ ⪰ Z. For them the P-region at hmax−2 is not viable, and a root tie-break
     steers them onto the late E. E gets named, and even justified, while late.
   - So the lemma is false for the E that `viable_or_named_above` returns. The witness has to be
     chosen, not taken from that lemma.
2. **The split is sound and complete.** W′ is y's early head; it is current-slot, viable and in S.
   - **(A): W′ ⪰ Bx and (h(W′) ≥ hmax, or hj_y = hmax−1 with J_y ⪯ W′).** The witness is W′.
     - Its line is in S because W′ is current-slot.
     - The FULL binding comes from an honestly named entry strictly above Bx. That entry is W′'s
       own hmax−1 entry when h(W′) ≥ hmax, or J_y, which is justified, so honestly named, at
       hmax−1 > h(Bx).
   - **Completeness: if hj_y = hmax−1, then (A) holds.** W′ is viable, so h(W′) ≥ hmax or
     J_y ⪯ W′.
     - If h(W′) ≥ hmax, W′'s hmax−1 entry is honestly named and above h(Bx), so it is ⪰ Bx, and
       W′ ⪰ Bx.
     - If J_y ⪯ W′, then J_y ⪰ Bx for the same reason, and again W′ ⪰ Bx.
     - So outside (A), hj_y ≤ hmax−2, and every hmax−1 block of y's store is viable.
   - **(B): the core claim.** "∃ hmax−1 entry Z ⪰ Bx, named by an honest row signed before y's
     cast, with Z current-slot or early." Given Z, Z is in S, viable by the previous point, and
     ⪰ Bx, with P's binding from its honest row. The binding needs the *run-level* row
     comparability (the signer's toFG source), not `rows` over y's call store: Z need not be named
     inside y's store.
     - **Proof by §80l's first-late-event argument, now with no case split.** Suppose every such
       named Z is late.
       - At the first honest event that targets a block ⪰ a late block above Bx, hmax_c ≥ hmax
         would need a named hmax−1 entry ⪰ Bx. That entry is late, which needs an earlier late
         event; or current-slot, which is impossible below a block at height ≥ hmax.
       - So hmax_c ≤ hmax−1, the P-region is viable (J line), and the walk cannot enter the late
         block (O-only score, ¾ for optimistic).
       - But y's hmax = hmax gives an hmax−1 entry ⪰ Bx named by an honest row, whose source is
         ⪰ that entry, so it is a late event. Contradiction.
3. **Consequence for the build.**
   - Replace `named_entry_early_or_current` with the existential core claim.
   - Choose the witness by the split: W′ in (A), Z in (B).
   - In the regime h(Bx) ≤ hmax−3 nothing changes: W′ ⪰ Bx by (H1), and the binding comes from its
     h(W′)−1 entry, which lies strictly above Bx.

**§80n: slow-lock provenance in `restored_lock_provenance` (F2's plan).**

A slow lock z written at slot s's regular tally satisfies z ⪯ x (the slot-s result) and z ⪯ w_j for
every j ∈ (s−k, s) with saved j = some w_j. So it suffices that **one** of these k results w has an
honest supporter: a positive score from a ballot whose target is ⪰ w.

1. **Honest support of a regular result.**
   - `getConfirmation` takes |participants| < 2·score. The score has no wildcard. Participants are
     all held slot-j ballots at the tally; support is the early ballots (stamp < ts(j)+2Δ).
   - If H ⊆ participants and |B| < |H|, then score > (|H|+|B|)/2 > |B|. So some non-B positive
     exists, and it is an honest, resolved, early ballot with target ⪰ w.
   - H ⊆ participants holds when the honest slot-j ballots reach the tallier by ts(j)+2Δ:
     - **post-restore**, for j ≥ j₁: cast at ts(j)+Δ ≥ b₁, then post-stop service;
     - **pre-stop**, for ts(j)+2Δ ≤ b₀: ACServiceBefore.
2. **Counting.** A bad slot has ts(j) ∈ (b₀−2Δ, b₁−Δ), or [b₀−2Δ, b₁−Δ) if pre-stop needs strict
   delivery. The length is b₁−b₀+Δ ≤ (4k−4)Δ (budget b₁ ≤ b₀+(4k−5)Δ). So at most **k−1** slot
   starts are bad, while the window {s−k+1, …, s} has k slots. Hence at least one slot is pre-stop
   or ≥ j₁. The window is tight but correct.
3. **Trap: slot j₁−1 is not a good slot.** Its honest ballots are cast at ts(j₁−1)+Δ < b₁.
   Outage-time messages need not arrive by the early cut ts(j₁−1)+2Δ, or at all before the tally.
   - If none is held, participants can be faulty-only, and w_{j₁−1} has no honest supporter.
   - (If they arrive late, they are participants without early support, so w = none and there is no
     lock: harmless.)
   - So "pre-stop or ≥ j₁−1" is the wrong disjunction, unless the margin lemma proves delivery
     by ts(j₁−1)+2Δ, which the policy does not give.
   - It is also unnecessary: the count in 2 already works with "≥ j₁".
   - If F2's pre-stop notion is stricter (e.g. tally before b₀), the count must be redone; a stricter
     notion can push the number of bad slots to k.
4. **No stale saved rows.** saved j is written only at slot j's own tally (`Function.update`), and
   restart keeps it. A row from an outage tally is just a bad slot. The good slot's tally was run by
   the same y, which was awake since it ran it. So H ⊆ participants in y's view follows from service
   at y.
5. **Margin lemma, as needed:** for slot j with j ≥ j₁ or ts(j)+2Δ ≤ b₀, every honest tallier's
   regular result at slot j, if some, is ⪯ an honest early HEAD of slot j. It uses
   `outage_vote_signer_counts` at z = ts(j+1)+2Δ (u = ts(j)+Δ is inside the window) together with
   the delivery fact.

**§80o: D4's `deadline_walk_start_or_gate_of_later_regular` (eb4dfb310d), first recipient.**

Setting: a.slot = s+1, L.slot = s−1, and L is y's slow lock from the regular tally at ts(s)+2Δ.
The claim is: dq ⟨aq⟩, or the walk head H is viable, or H has a viable child of slot s+1.

0. **Two facts that shape the case.**
   - `FrameWindow` fixes hmax = M, the top flag, and (if top) J at every honest pre-call store in
     [ts(s), hi]. That includes y's cast store, so a late block never raises hmax.
   - If aq ∉ dq, no child of Baq is in dq, because the domain is closed downward. So H = Baq and
     the claim reduces to "Baq viable, or a viable slot-(s+1) child of Baq".
1. **(ii) holds at the deadline tick, but it is not the gap.** A tick precedes deliveries at equal
   clock, so A.sampled at the tick holds only observations stamped before the deadline. These are
   the same observations `ready` uses. Every FULL edge the walk crosses is therefore ready.
   - A retreat can come only from an unready FULL node at or below the voter's *own anchor*,
     including below F. For example, a voter awake only since ts(s) that missed an old payload's
     sample.
   - So the "deadline-instant sampling" mechanism does not exist. Retreats of the second kind are
     not excluded by HealthyRun, but they are not needed below.
2. **The gap: unlock is absolute.**
   - `unlock` moves a lock only when 2·|conflicting participants| ≥ committeeSize
     (`voter_anchor_lock` needs a set of at least half the *committee* supporting the line).
   - In a sleepy run with honest slot-s participation below committeeSize/2, all honest slot-s
     walks can go into Z without any retreat, and y's L stays at Baq. C-inv's (B) step "unlock
     moves L below the fork" fails here, independently of (i) and (ii).
3. **(i) is true but gives no timely witness.** Candidate run, with the FG history in (a) not yet
   built step by step:
   - (a) **Before the window.** Z ⋈ B-branch. Z holds height M−1 publicly. A faulty block Z′ on Z
     (old honest rows) reaches height M at ts(s)−Δ. That makes the window ¬top at hmax M; Z′
     reaches M by timeout, or J stays ≤ M−3. At slot s−1, hmax was M−1 and B1 (the honest
     slot-(s−1) proposal, = Baq) sat at M−2. B1 was viable then, honest slot-(s−1) votes went to
     B1, and the low-participation regular tally gives y the slow lock L = ⟨B1, s−1⟩ (the k-window
     results all lie on B1's ancestry).
   - (b) **Rows.** After ts(s−1), honest B-branch FG attesters sign (M−2, Th(B1)), completing a
     q-quorum. No honest block carries them: at ts(s) the honest slot-s proposer sees B1 as
     non-viable (M−2 < M−1) and builds on Z. Rows naming Th(B1) are invalid on Z.
   - (c) **The late block.** A faulty slot-s proposer builds T_W ⪰ B1 with that quorum. T_W
     reaches M−1, which is viable since the window is ¬top. T_W is released after ts(s)+3Δ and
     reaches y before ts(s+1)+Δ. It is late and not current-slot, so it is not in S.
   - (d) **The slot-(s+1) proposer is faulty** and sends y no current-slot block ⪰ B1. An honest
     one anchored at B1 would build on T_W, and that would put B1 below a current-slot viable block.
   - (e) **Honest slot-s participation is below committeeSize/2,** so L survives unlock. live
     projects L.target onto ⟨B1, PENDING⟩, because B1 ∈ viableTree(whole tree) via T_W. The anchor
     is aq = ⟨B1, PENDING⟩.
   - **Result for y.** S's viable part is Z's, so it is nonempty. B1 ∉ viableTree(S), H = B1 is not
     viable, and no slot-(s+1) child exists, so all three disjuncts fail. (i) holds, since T_W's line
     carries honest rows naming Th(B1), but those rows name an entry below Baq that is non-viable,
     so they produce no timely viable head.
4. **Verdict.**
   - The lemma looks false under HealthyRun without an absolute participation premise.
   - The obstruction to C-inv's route is the half-committee threshold of `unlock`, not retreat.
   - Still to check: whether `Healthy` bounds committee participation from below, and whether
     step (a)'s height history is realisable. Note that honest sources on Z are needed at some
     earlier time, because Z's M−1 entry must be honestly named.
   - Suggested fix, to route: add the premise
     `committeeSize ≤ 2·|{honest slot-s ballots held in q.heads}|`, or weaken the consumer of
     walkHeadViable to accept "H = beacon aq with a late viable descendant".

**§80p: participation under Healthy. The §80o run dies.**

1. **Definitions.**
   - `Healthy` (Spec/Problem/Regimes.lean:279): "full participation: every validator honest at a
     time of [max g 0, horizon] is awake then", plus `CommitteeHealthyOn … βK (max g 0) horizon`,
     with βK = 1/2 (CommitteeHalf.lean: "fewer than half of its seats faulty by the horizon").
   - So every honest seat of slot s's HEAD committee is awake, and those seats are more than half
     the committee.
   - D4's route gives the held half-committee: `honest_seat_casts` → `head_held_before_freeze_of_max`
     → `views_held_of_frozen` → `committeeHonestHalf_of_healthy_gst`.
   - Support also follows. Unlock's conflicting count needs the ballot in `V.support`, which means
     resolved: headStamp < cut. Each honest voter held its target block (and its envelope, if FULL)
     at its cast at ts(s)+Δ, so relay gives y both by ts(s)+2Δ < freeze.
   - So (a) is suppliable from the supplier's own context. It is our interface change, not an
     assumption change.
2. **The §80o run dies even with retreats aside.** The trick needed T_W ⪰ B1 to be late, so it is
   not in S, yet visible to `live`, so that y's lock projects to B1 and not below the fork.
   - Honest slot-s voters cast at ts(s)+Δ. If they held T_W by then, relay puts it in y's S, so
     B1 ∈ viableTree(S) and dq ⟨aq⟩ holds.
   - If they did not, their whole tree has no viable head on B's side, so `live` projects their
     B-side locks to the fork region or below. Their walks then reach Z, viable and timely.
   - Their ballots, more than half the committee, then support a line ⋈ B1. y's unlock at slot s+1
     moves L below the fork, and y's walk from there reaches Z.
   - The anchor mismatch is the key: `live` uses domain over Φ.tree, the walk uses S. It cannot
     be exploited across the relay delay with an absolute honest majority.
3. **What remains is C-inv's (ii), in this form.** An honest deadline voter that reaches Z but
   presents an ancestor below the fork.
   - At the tick, every FULL edge the walk crosses is ready (§80o.1). So a retreat needs an
     unready FULL node at or below the voter's *projected* anchor, i.e. at or below the fork,
     possibly below F.
   - Enough such voters would keep conflicting < committeeSize/2.
   - The case to exclude: a FULL ancestor of an honest frame that a validator awake since g has not
     sampled before ts(s)+Δ. For example, a pre-g payload missed while asleep.
   - D4 should check whether CatchRun or Admissible gives this, i.e. whether honest nodes awake
     since g hold observations for every FULL node in their frame by the window start.
   - If yes, the first-recipient case closes: (a) plus no retreat. If no, the run must be rebuilt
     around mass retreat, and §80o's version is withdrawn.
4. **Main's walkHeadViable is not shown false.** §80o's run does not survive Healthy, so the
   question goes to fradamt only if (ii) fails.

**§80q: no seed in scope. A full-participation run against the seedless `warm` supplier.**

D4 reports that a readiness retreat is excluded (`honestHead_presented_deadline`) and that the
supplier has no seed. Main's seedless route (Main.lean `warm`) asks for `WarmWindowInputs` for
**every** s₀ with FrameWindow [ts(s₀), …] and max g 0 + 4Δ ≤ ts(s₀). Its `walkHeadViable` covers
casts from ts(s₀+1).

1. **Mechanism: `live` and the walk disagree on time.** `live` projects locks by domain over the
   whole tree Φ.tree; the walk uses S (stamped before the freeze, or below a current-slot block).
   A viable block released inside (freeze_k, cast_k) = (ts(k−1)+3Δ, ts(k)+Δ) keeps a lock target
   live but stays outside S. A walk anchored there with no timely viable descendant stops at a
   non-viable head. Honest walks stop only at viable heads or at their start, given ≥ 1 step.
2. **Run sketch.** s = s₀. Full participation; more than half of every committee honest. Faulty
   proposers at slots s and s+1. All tie-breaks and the pre-g history are adversarial.
   - **Before g:** Z collects honest rows (M−1, Ez1) under asynchrony. These rows go into no
     honest Z block.
   - **After g:** Z is publicly at M−1 and the B-side at M−2. Both are viable (¬top), and honest
     votes pick the B-side. The honest slot-(s−1) proposal is B1, child of P0 by an EMPTY
     binding, at M−2. Honest votes target B1, and the regular tally at ts(s)+2Δ writes the fast
     lock f = B1 (> half the committee early).
   - **ts(s)−Δ:** a faulty withheld Z′, built from the pre-g rows, reaches M by timeout. It reaches
     all honest nodes before ts(s). From then on hmax = M everywhere, so FrameWindow holds from
     ts(s). The window stays ¬top.
   - **After ts(s−1), honest FG rows (M−2, E2 = Th(P0)) complete a quorum.**
     - Faulty old-slot T1 (child of P0, sibling of B1) carries it, reaches M−1 (viable), and is
       released in (ts(s−1)+3Δ, ts(s)+Δ).
     - Faulty old-slot T_W ⪰ B1 carries the same rows, reaches M−1, and is released in
       (ts(s)+3Δ, ts(s+1)+Δ).
   - **Slot s (honest voters at ts(s)+Δ).**
     - Anchor: their B1 lock (optimistic or older) projects to P0, because B1 has no viable
       descendant yet and P0 has T1.
     - S: T1 is late, and Z is viable and timely.
     - Walk: it stops at P0, so the target is ⟨P0, EMPTY⟩ ⪯ ⟨B1, PENDING⟩. This is comparable,
       so it does not count as conflicting.
   - **Slot s+1 (y, deadline cast).**
     - Unlock: the slot-s votes are all comparable with B1, so L = B1 stays.
     - Anchor: `live` keeps B1 through T_W.
     - S: T1 and Z are viable, T_W is late, and there is no slot-(s+1) child.
     - Walk: H = B1 is not viable and has no viable current-slot child. **walkHeadViable fails at a
       cast of slot s₀+1.** D4's first-recipient lemma fails too.
3. **Status.**
   - Unverified: the timeout, ThSlot and justification details of Z′ and T1, and that pre-g
     asynchrony really lets Z's M−1 quorum stay out of every honest Z block.
   - The pending stop is used, but harmlessly: ⟨P0, EMPTY⟩ is *below* aq, because B1 binds P0
     EMPTY. A's §33 exclusion concerns the FULL-subtree configuration, which this run avoids.
   - With A's seed (an honest proposal at a slot ≥ s₀ whose deadline casts target it), the run
     dies: slot s₀'s honest casts target ⟨P0, EMPTY⟩, not an honest proposal of slot ≥ s₀.
4. **Suggested fix (Lemmas/Proofs only, ours).** Start `walkHeadViable`'s cast range one slot
   later, so that the lock behind a cast was voted inside the window:
   - `WarmWindowInputs.walkHeadViable`:
     `slotStart r (s₀ + 1) ≤ evtTime r j` → `slotStart r (s₀ + 2) ≤ evtTime r j`;
   - D4's lemma: `hWindow : FrameWindow r (slotStart r s) …` →
     `hWindow : FrameWindow r (slotStart r (s - 1)) …`.

   Before adopting it, check:
   - that consumers only need casts ≥ s₀+2 (warm proposals are at s₀+2k ≥ s₀+4);
   - that §2's trick cannot repeat at s₀+2. A late block for slot k is timely for k+1, so a single
     withheld block unsticks the next slot. I have not proved that no chain of such releases works.

   The alternative is the seed premise in the field, which needs Main's caller to supply it.

**§80r: consolidated verdict on walkHeadViable (§80q and F2's present-EMPTY run).**

1. **Consumers.**
   - `WarmWindowInputs.walkHeadViable` is used only through `honestHeadWalkHead_of_viable`.
   - That feeds `proposerFloorPrev_of_walkHead` (via `honestHeadTargetViable_of_walkHead` and H2
     `callFloor_below_head_of_viable`), which feeds `heads_target_proposal_of_frameWindow_warm`.
   - The HEADs used there have a.slot + 1 = Q.slot with s₀+2k ≤ Q.slot, so a.slot ≥ s₀+2k−1 ≥
     s₀+3. A cast range starting at s₀+2k−1 is therefore free.
2. **Chained §80q.** Inside the window hmax = M is constant. Suppose a lock target was voted
   in-window and is non-viable at the next cast. Then the voters' own heads were non-viable, which
   is an earlier walkHeadViable failure. §80q's mechanism (hmax jumping between the lock's vote and
   the cast) exists only at the window start. Any chain must be seeded by another mechanism, so the
   shift kills §80q but not F2's run.
3. **F2's run, corrected.**
   - "W through J" is impossible. X ≺ J with h(X) = M−1 = hj contradicts J entering M−1. And
     X ⋡ J ⋡ X rules out a W above both.
   - The correct form: W ⪰ ⟨X,FULL⟩ reaches M by **timeout** on (M−1, Th(X)). Justification would
     need two target quorums at M−1, which honest e2 forbids. Honest timeout rows for Th(X) are not
     e2-slashable against target (M−1, J).
   - **No honest split is needed.** X's payload (envelope or samples) is withheld from every honest
     node. Then ⟨X,FULL⟩ ∉ dq (ReadyPayload) and ⟨X,EMPTY⟩ ∉ dq (X is not a viable head and has no
     viable EMPTY child). chooseStatus gives PENDING. ChildBinds … .pending = False, so the walk
     stops at ⟨X,PENDING⟩; it is ready, and present gives ⟨X,EMPTY⟩. With the slot-a proposer
     silent, both disjuncts fail.
   - Honest proposers would end it. An honest proposer heads ⟨X,PENDING⟩, proposes an EMPTY child
     of X with the timeout rows, and that child reaches M and is viable. So the run needs faulty
     proposers over the relevant slots. F2 says selection allows that; I have not checked it.
   - Unverified: the pre-window FG history, and whether honest Records sign timeout rows
     (M−1, Th(X)) after target (M−1, J).
   - Verdict: genuine, under those two caveats. It works at any a.slot.
4. **The guard.** It turns ⟨X,PENDING⟩ into the published target, because ⟨X,EMPTY⟩ ∉ dq. The field
   compares against the unguarded `present`, so it becomes vacuous on these casts, but that is only a
   technicality: restated for the guard, the beacon X is still non-viable. The consumer's
   `HonestHeadTargetViable` (target block viable, or a viable same-slot child) fails as well. The
   guard does not kill either run.
5. **What the consumer really needs.** ProposerFloorPrev: F_proposer ⪯ D for every honest HEAD target
   block D of slot Q.slot−1. In F2's run X is in honest frames, so X ⪰ their F. Whether the
   *proposer's* F ⪯ X needs a finality-consistency argument; F is not fixed by FrameWindow. A
   weaker H2 premise, "target block in the cast frame with a viable descendant there", is the natural
   replacement, but it is not proved.

**§80s: C-inv's counter to the rerouted H2. It is valid (argued), so fix 2 of §80r is dead.**

- **(a) A finality quorum can form in time.** X is justified at h before v's cast, so (h, X) is
  pending. FG attestations fall at multiples of Δ, giving the ts(a)+2Δ and ts(a)+3Δ rounds before
  ts(a+1). Under full participation the honest attesters on X's line sign rows with fin = (h, X),
  which makes q. A block carrying them (faulty, old-slot) reaches Q before ts(a+1).
  `updateFinality` then moves F to X: F ≺ X ⪯ J, and X has a viable descendant. FrameWindow
  does not constrain F.
- **(b) The split exists at a single deadline.** Honest receipt times of D's envelope or samples
  can differ by up to Δ. So u can be ready before ts(a)+Δ while v is not, and both cast at the
  deadline tick. For v, X.slot ≤ a−1 gives D.slot ≤ a−2, an older split:
  - ⟨D,FULL⟩ fails ReadyPayload;
  - ⟨D,EMPTY⟩ has no viable EMPTY child;
  - so v stops at PENDING and publishes ⟨D,EMPTY⟩. u goes FULL to X.
- **Consequence.** F_Q = X ≻ D, so the root-level ProposerFloorPrev fails. Its route through H2
  (original or rerouted) cannot be repaired at the root level.
- **The real defect is the published EMPTY.** v publishes ⟨D,EMPTY⟩, which contradicts the
  finalized ⟨D,FULL⟩ line. Under the §65 guard, v publishes ⟨D,PENDING⟩, an ancestor of
  ⟨X,PENDING⟩. A node-level floor ("every previous-slot honest HEAD target is comparable with
  ⟨F_Q, PENDING⟩") could then survive this run.
- **Candidate fix to evaluate:** the guard (fradamt) plus a node-level ProposerFloorPrev (ours).
  It is unchecked against the downstream heads_target_proposal argument.

**§80t: the toFG coupling run (F2/C-inv), checked against AC.lean at work/epbs-m4-base.**

1. **The coupling is correct.**
   - toFG (AC.lean:399) takes the deepest x with `domain Φ.tree x` and x ⪰ the target of a live fast
     lock with slot ≥ slot t − 2. For a PENDING x, `domain` asks only for viableTree membership;
     ReadyPayload is checked only when x itself is FULL. So x = ⟨W,PENDING⟩ with W ⪰ X ⪰ ⟨D,FULL⟩
     qualifies without D's payload.
   - The HEAD walk at the older split D is different. `olderStatus` needs `domain ⟨D,FULL⟩`, which
     includes ReadyPayload, and that fails. EMPTY fails too (no viable EMPTY child), so the status is
     PENDING and the walk stops there. The same node in the same tick FG-attests from W.
2. **Finality can land within one slot.** FG attests at every public time (Δ ∣ t, Family.lean:401).
   - If X is justified at h by ts(a)+Δ, the rows at ts(a)+2Δ come from chains with
     previousHeightJustified. `finalityPair` gives (h, X): permits holds, since honest records have
     no other target, timeout or lock at h.
   - A carrier (faulty is fine) holding q of these rows reaches Q before ts(a)+3Δ. `updateFinality`
     sets F_Q = X: F ≺ X ⪯ J, and W is a viable descendant.
   - Justification itself can take the ts(a)+Δ round.
   - Finality more than about Δ before v's cast does not work: synchrony would give v F ⪰ X, and its
     walk could not stop below F. So the run needs the late-in-slot timing, and that is available.
3. **Headline impact: none shown.** The run breaks the route's root-level floor F_Q ⪯ D, and
   HonestHeadTargetViable. I found no frozen statement it falsifies.
   - The finalized FULL payload exists, because ready honest u hold it, so this is not unavailable
     finality.
   - v's finalized ledger could transiently lack D's payload transactions if F arrives before the
     envelope. Admissible relay delivers both within Δ, and finalMonotone is proved in Main, so
     I do not claim a violation.
4. **Fix.**
   - (a) and (b) on toFG do not kill the run. Ready honest nodes alone can still finalize X, so
     F_Q = X ≻ D whatever v attests.
   - The defect is v's *published* ⟨D,EMPTY⟩, which is incomparable with the finalized FULL line.
   - Recommended:
     - **(fradamt, Spec) the §65 present guard** at AC.lean:296 (text in §61/§65). v then publishes
       ⟨D,PENDING⟩ ⪯ ⟨X,PENDING⟩.
     - **(ours) a node-level floor in place of the root-level one:**
       `Extends Φ_Q a.target ⟨F_Q.root,.pending⟩ ∨ Extends Φ_Q ⟨F_Q.root,.pending⟩ a.target`.
   - No change to AC.lean:399. The guard and the genesis-lock fix at AC.lean:255 are independent.
   - Unchecked: whether heads_target_proposal's downstream works from the node-level floor.

**§80u: §65″'s anchor exception against the §80 family. No run found.**

- An anchor-repeat EMPTY ballot needs the walk anchor a = ⟨D,EMPTY⟩. So some live lock of v projects to
  ⟨D,EMPTY⟩: `live` takes the deepest domain node ⪯ l.target. Hence l.target ⪰ ⟨D,EMPTY⟩, a confirmed
  EMPTY line at D.
- In §80t the lock sits ⪯ ⟨D,PENDING⟩, below the split, and v has no EMPTY lock. So the exception
  does not apply and the guard publishes ⟨D,PENDING⟩.
- A §80t-shaped run under the exception would need an honest EMPTY confirmation at D alongside FG
  finality of ⟨D,FULL⟩.
  - Honest toFG sources lie above their fast locks, and faulty rows are fewer than q. So finality of
    the FULL side needs honest FG sources above FULL locks, or above locks below D.
  - Together with an honest EMPTY lock, that is a conflict between AC confirmations (or between a
    confirmation and finality). It is excluded by confirmation safety, not by the walk, and is
    outside the §80 mechanism.

**§80v: which inDomain clause excludes ⟨B,FULL⟩, given the acceptance rule.**

`Family.missingDependency` (Family.lean:233–237) defers every item, own or received
(`recordOwn` → `ingest`), whose header binds its parent's payload, until the parent has
ReadyPayload. ReadyPayload's inputs only grow:
- `receive` only prepends (AC.lean:273, 275);
- `restart` clears only heads and ptc (AC.lean:410);
- `eraseState` maps only blocks.

So a node holding any FULL child of B has ReadyPayload B at every later walk. Clause (i) never
excludes ⟨B,FULL⟩ for such a node.

Per run:
- **§80t and C-inv's §80s** ("D's payload withheld from v, while v holds a viable FULL child X of D"):
  **invalid as stated.** Holding X implies ReadyPayload D. A valid timeliness variant remains:
  - **(iii):** targetStamp ⟨D,FULL⟩ = max(block stamp, envelope stamp). It omits observations. v's
    envelope receipt can fall in [freeze, freeze+Δ) while u's falls in [freeze−Δ, freeze).
  - **(ii):** X or W is released after the freeze, so it is not in S.

  (iv) does not apply, because D.slot ≤ a−2.
- **F2's present-EMPTY run** (§80r form, "X's payload withheld from all honest nodes"): **invalid as
  stated**, because every honest holder of W ⪰ ⟨X,FULL⟩ has ReadyPayload X. The valid variant is
  **(ii)**: a faulty W, or X's FULL child, is released after the freeze. Variant (iii), a late
  envelope stamp, also works.
- **§80q:** walk head B1 (an EMPTY child of P0). Both of P0's statuses are excluded by **(ii)**: T1
  and T_W are late. No FULL readiness is involved.
- **§80s / §80r** coincide with the two runs above.

**Conclusion.** Every bad stop is a timeliness or late-release effect: (ii) or (iii). It survives the
acceptance rule.

**§80w: fradamt's challenge. The view mismatch, its stock origin, and the frozen-view alternative.**

1. **Views (8312b299da).**
   - Goldilocks `Frame.viableTree S` (Spec/Frame.lean:49) is the set of blocks of S above Φ.F with a
     descendant in S ∩ Φ.viableHeads.
   - `Store.toFrame.viableHeads` (FG/Store/View.lean) holds the blocks of the *current* FG store
     that are IsViable. hmax, hj, J and σ are those of the current store, including blocks
     received after the freeze.
   - ePBS walk (AC.lean:203–214): anchor := `anchor sp U Φ t`, via `live`, which uses
     `domain … Φ.tree`, i.e. viableTree(whole current tree). The walk's own inDomain uses
     viableTree(S). viableHeads is the current set in both.
   - **Stock is the same.** `liveLocks` (Goldilocks/Spec/AC/Locks.lean:33) moves locks to
     `Φ.viableAncestor` over the whole current tree. `getAnchor` reads them. `tryVote` walks
     `Φ.viableTree (voteDomain …)`, the voter block tree (Views.lean:164–176), with the current
     Φ.viableHeads. So the anchor uses the full view and the walk the frozen one, in stock as here.
2. **(iii) collapses into (ii).**
   - With `missingDependency`, a late envelope for B means every FULL child of B, and W, is
     accepted after it, hence stamped after the freeze. So W is in S only if it lies below a
     current-slot block, and that block also satisfies (iii)'s escape clause.
   - So (iii) ⇒ (ii). fradamt is right that W is not in S.
   - B (or X) is still the anchor. `live` keeps the lock projected onto it, because its domain uses
     the full current tree, where the late W is viable. In the walk, B ∉ viableTree(S) and
     ⟨B,FULL⟩ fails (ii), so `headWalk` starts at the anchor's beacon and stops there. In F2's run
     that is ⟨X,PENDING⟩, with X the anchor; in §80q it is B1.
   - **So the stop comes from the anchor/walk view mismatch, which is inherited from stock.**
3. **Same as Goldfish/stock?**
   - The stop itself, i.e. an anchor with no descendant in the frozen viable tree, also happens in
     stock: the vote is the anchor block. That is harmless there, because a block vote names no
     edge.
   - §80q's walk-head non-viability is of this kind. It broke only our proof field, which we fixed
     by shifting the cast range and using the node floor.
   - The ePBS-specific defect is `present` turning the stopped ⟨X,PENDING⟩ into ⟨X,EMPTY⟩. That
     publishes a status choice the walk never made, and the choice can be incomparable with the
     FULL line other honest nodes confirm or finalize (§80t).
4. **Frozen-view alternative.** Make the walk's anchor use S as well:
   ```
   -noncomputable def live : List Lock := by
   +noncomputable def live (S : Set (Beacon sp.n) := Φ.tree) : List Lock := by
   ...
   -    then (Confirmation.deepest Φ fun x => domain sp A Φ Φ.tree x ∧ Extends Φ x l.target).map
   +    then (Confirmation.deepest Φ fun x => domain sp A Φ S x ∧ Extends Φ x l.target).map
   -noncomputable def anchor : Node :=
   -  (Confirmation.deepest Φ fun x => ∃ l ∈ live sp A Φ t, l.target = x).getD ⟨Φ.F.root,.pending⟩
   +noncomputable def anchor (S : Set (Beacon sp.n) := Φ.tree) : Node :=
   +  (Confirmation.deepest Φ fun x => ∃ l ∈ live sp A Φ t S, l.target = x).getD ⟨Φ.F.root,.pending⟩
   ```
   In `walk`, compute S first, then `let a := anchor sp U Φ t S`.
   - **It removes the stop.** The anchor drops to the deepest S-domain ancestor of the lock, and the
     walk proceeds.
   - **Cost: it breaks lock adherence.** In §80q, y's anchor drops from B1 to P0, and y votes Z,
     incomparable with its own live B1 lock. In F2's run the voter can vote off X's line against its
     lock. Honest votes extending the voter's locks (veto/anchor) is what confirmation safety and
     our carry lemmas use. It would also diverge from stock and change every recorded anchor
     (`walkDomain`), so it is a much larger change to the protocol and to the proofs.
5. **Recommendation: the guard (§65″).** It is local to presentation. It keeps stock's anchor/walk
   semantics and lock adherence, and it removes exactly the ePBS-specific defect: publishing EMPTY
   that the walk did not choose.

**§80x: Neon's "delete present" against §65″ (8312b299da).**

- **(1) True.**
  - `chooseStatus` (ForkChoice.lean): at slot = B.slot+1 it returns PENDING only if
    ¬(viable F ∧ FullHeld) ∧ ¬viable E. In `olderStatus`, if F is viable and E is not, then
    `fullEligible` holds and FULL is chosen. So PENDING at an older beacon implies
    ⟨B,EMPTY⟩ ∉ inDomain.
  - The walk's initial non-PENDING anchor status passes through unchanged.
  - On ready walks, `present` turns an older PENDING into EMPTY exactly where EMPTY was rejected.
  - `epbsAC.head` reads only `beacon`, that is the root, so its `present` is a no-op.
- **(2) True.** On a ready walk x = H. If H is an older PENDING, then d ⟨H,EMPTY⟩ fails. The anchor
  exception a = ⟨H.root,EMPTY⟩ would force H = anchor with initial status EMPTY, not PENDING. So
  §65″ keeps PENDING, which is identical to deletion.
- **(3) True, and deletion is better.** Retreat x is the deepest ready node ⪯ H. With an unsampled
  ⟨C,FULL⟩ ⪯ H, x = ⟨C,PENDING⟩, or the default ⟨F,PENDING⟩.
  - §65″ (via d) and the current Spec publish ⟨C,EMPTY⟩. That node is **incomparable with H and
    with everything on C's FULL side**. The default ⟨F,EMPTY⟩ conflicts with every FULL child line
    of F.
  - Deletion publishes an ancestor of H.
  - Sub-case (anchor exception): retreat below one's own anchor ⟨X,EMPTY⟩. §65″ publishes the lock
    node, deletion its parent node ⟨X,PENDING⟩. A carry that needs RunExtends ⟨X,EMPTY⟩ v.target
    would fail for that cast.
    - Under Healthy, retreats do not occur (`honestHead_presented_deadline`), so C-inv's warm
      consumers (deadlineDemotedSupport, keptDemotedLockBelow) are unaffected.
    - In outage and sleepy regimes, the carries in use (E's stepLate, the restored walks) prove FULL
      readiness below P, which excludes the retreat. I did not check every sleepy consumer.
- **(4)** walk_head_emptyOk is not on base. The derivation is plausible from (1)–(2) plus "deepest
  ready x is never EMPTY at a retreat". Unchecked.
- **(5) True.** `headStamp` (AC.lean:105) accepts B.slot < v.slot with any status. Candidate allows
  PENDING, unlock compares by Extends, and score treats PENDING as a neutral participant.
- **Genesis (§76).** ⟨G,PENDING⟩ retreat ballots are ancestors of every node, and the §76 fix keeps
  ⟨G,PENDING⟩ out of the lock path. So there is no conflict, and deletion removes the current
  ⟨G,EMPTY⟩ fabrication.
- **Frozen statements:** none mention `present` or require non-PENDING older ballots. The proofs
  using it are 22 Lemmas/Proofs files, which is the churn cost.
- **Verdict.** Yes, on protocol merits: deletion is simpler than §65″, equal on ready walks, and
  better on retreats. Conditional on one check: no outage or sleepy carry needs an honest retreat
  ballot ⪰ an EMPTY-status P.

**§80y: "never end at an older PENDING". (a)–(d) evaluated; recommendation: an anchor-status fallback.**

**Key lemma (argued, not built).** Let B be an older beacon (B.slot < s) and S any set with
B ∈ viableTree S. Then some status child of B is in domain(S).
- If B is a viable head, EMPTY is in domain(S).
- Otherwise the viable head W ∈ S above B passes through a child C ∈ viableTree S.
  - If C binds EMPTY, EMPTY is in domain(S).
  - If C binds FULL, ReadyPayload B holds, because accepting C required it (`missingDependency`).
- The walk's extra FULL clauses also hold when S is frozen. The envelope and the sample predate C's
  acceptance, so they predate the freeze. And B.slot+1 = s with C late is impossible: C would be
  current-slot, hence in S.

**Consequences.**
- A beacon the walk *enters* is in viableTree S, so the walk never stops at an older PENDING there.
- The only stuck case is the start: the anchor's beacon B, which `live` keeps via domain over
  Φ.tree while B ∉ viableTree S.
- The retreat branch is dead. Every FULL edge ⪯ H is either between held blocks (the child's
  acceptance needed the sample, at time ≤ t) or a domain FULL node (ReadyPayload). At the deadline
  tick all observations predate the tick. So `ready H` always holds.

**(d) Frozen live and anchor** (§80w text: `live S`, `anchor S`, walk uses `anchor sp U Φ t S`).
- *Invariant:* the anchor is in domain(S), so by the lemma no older PENDING occurs. The EMPTY
  default is unneeded.
- *Lock adherence breaks.* In F2/§80t, v's lock projects to X in the current view, but under (d)
  to a node below X, since W is late. The walk then reaches the timely viable Z ⋈ X and v votes Z,
  while honest FG finalizes X's FULL line by ts(a)+3Δ. So the vote is incomparable with the
  finalized line again, now a whole branch instead of a status.
- In §80q, every honest slot-s voter locked on the confirmed B1 drops to below the fork and votes
  Z. y's unlock at s+1 then counts more than half as conflicting and moves B1 below the fork. So a
  confirmed block is abandoned by adversarial release timing alone, while FG keeps its line viable
  (T_W carries honest rows). Stock's safety argument relies on honest votes extending the
  current-view highest live lock, i.e. AC follows FG viability. (d) breaks that.
- *The suggested repair* ("start at the deepest frozen-live node ⪰ the lock's ancestor") is (d)
  itself, and it is what votes Z.
- *Stock under (d):* the same. `getAnchor` via `liveLocks` over `voteDomain` would let the vote
  conflict with the current-view highest live lock, so stock's confirmation-safety lemma no
  longer applies.
- *Gloas:* it has no locks, so it does not decide this.

**(a)/(4) EMPTY default** (`else .empty` in both branches).
- It only fires at the stuck anchor. There it signs ⟨X,EMPTY⟩, the sibling of the FULL line FG
  finalizes (§80t), and possibly the sibling of a projected FULL lock.
- Gloas's "EMPTY always offered" works there because Gloas has no FG viability. ePBS's domain asks
  that EMPTY have a viable line of its own (B a viable head, or a viable EMPTY child) because
  Goldilocks votes stay in the FG-viable tree. That is the core difference. Reject.

**(b)/(c) Recommendation: an anchor-status fallback.**
- When the start beacon is outside the frozen viable tree, judge its status children in the
  current view, the view in which the start's lock is live.
- Live keeps ⟨B,PENDING⟩ in domain(Φ.tree), so B ∈ viableTree Φ.tree, and by the lemma a status
  child exists.
- Lock adherence holds. The chosen child extends the projected lock ⟨B,PENDING⟩, and the lock's
  original side was dropped by `live` already, as in stock.
- In F2/§80t it gives ⟨X,FULL⟩, comparable with the finalized line.
- Then delete the retreat (dead) and `present`.

**§80z: A3's stuck entered beacon (equivocating proposer, late sample). Recommendation (y), narrowed.**

1. **A3 is right.** §80y's lemma missed one case: a FULL child C that is in S only through the
   current-slot exception. Then freshFullReady needs fullBound (a unique proposal) or receipts
   before the freeze, and both can fail. "Only the start sticks" is withdrawn.
2. **Exhaustive check of entered older beacons B ∈ viableTree S**, via a child C ∈ viableTree S:
   - B is a viable head, or C binds EMPTY: EMPTY is in the domain.
   - C binds FULL:
     - ReadyPayload B holds by acceptance (`missingDependency`).
     - The stamp clause holds: if C is stamped before the freeze, so are B and its envelope, which
       C's acceptance required. If C is in S below a current-slot block, the escape applies.
     - freshFullReady (only when B.slot+1 = s): if C is stamped before the freeze, all three
       receipts predate it. If C is in S only below a current-slot block, then C.slot > B.slot = s−1,
       so C is current-slot. That is exactly A3's case.
   - The unrestricted case is the same, since freshFullReady still applies.
   - So **A3's case is the only other stuck case**, apart from the start, which the §80y fallback
     covers.
3. **(x) EMPTY without a viable EMPTY line: reject.**
   - It signs ⟨B,EMPTY⟩, which is incomparable with the only viable continuation C ⪰ ⟨B,FULL⟩.
   - If honest voters holding C and the payload in time go FULL, and FG justifies and finalizes C,
     or others confirm it, the late-sample voter's ballot is the §80t incomparability again.
   - It also votes off the viable tree, against Goldilocks's rule that votes stay FG-viable.
4. **(y), narrowed: waive freshness only when EMPTY is not in the walk domain.**
   - freshFullReady exists to arbitrate between two available statuses by timely receipts. That
     was the FULL/EMPTY split of §50/§61, where both statuses were in the domain.
   - When ⟨B,EMPTY⟩ is not in the domain there is nothing to arbitrate. The alternative is a stop
     at PENDING or an off-tree EMPTY.
   - The voter does hold the payload (ReadyPayload, by acceptance) before its vote.
   - The proposer's equivocation splits honest voters only across C and its rival, as in stock.
   - Lock adherence: no lock ⪰ ⟨B,FULL⟩ or ⟨B,EMPTY⟩ exists before slot-s votes, because slot-(s−1)
     votes cannot resolve B's status. A lock at or below ⟨B,PENDING⟩ is extended by ⟨C,PENDING⟩.
   - Liveness improves.
   - The §61 run is untouched: there EMPTY was in the domain.
5. **Lean** (AC.lean:216, in `walk`):
   ```
   -    (proposer ∨ atPtc ∨ freshFullReady sp A Φ s x)
   +    (proposer ∨ atPtc ∨ freshFullReady sp A Φ s x ∨
   +      (x.status = .full ∧ ¬ domain sp A Φ S ⟨x.root, .empty⟩))
   ```
   The same disjunct is needed in `recordedPtc`'s readiness test only if a PTC tally should be
   recorded for such a crossing; leave it out, which records no tally.
6. **spec.tex** (Fork choice, after "FULL requires the exact verified envelope and matching local
   sample."):
   ```
   + A voter's freshness cut on a previous-slot FULL edge applies only when EMPTY is
   + also in its walk domain; when EMPTY is not, FULL needs only the held envelope and sample.
   ```
7. **Retreat.** Keep it, as A3 asks, until a generalized readiness proof covers the changed domain
   and slot 0. With the waiver it stays unreachable at real ticks.

**§80aa: A3's two axes against the package. No new run; the splits reduce to the current Spec.**

0. **A3's correction is accepted.** At §61/§65's decisive slot, EMPTY ∉ dq, so the waiver fires. H
   then goes FULL like N, and the 6/10 lock disappears. That kills a report_follow witness, which
   is good for us.
1. **Axis (a), an asymmetric EMPTY option.**
   - In the waiver regime, the voter v has a rival slot-s proposal receipt, so fullBound fails. It
     sees no EMPTY in its domain, its sample is late, and it votes FULL via C.
   - Voter u sees EMPTY: E′, a current-slot EMPTY child of B, or B a viable head in its FG view. It
     votes EMPTY by the freshness cut.
   - **Reduction.** Modify the run so that the rival receipts that disable fullBound reach the v
     voters only at their deadline tick or later. The proposer releases them later; delays stay
     ≤ Δ and HealthyRun is kept. Then:
     - v has uniqueProposal(C) ∧ ChildBinds B C FULL, so fullBound holds, freshFullReady holds,
       and v votes the same FULL ballot under the current Spec, without the waiver;
     - u keeps its own rival (E′ itself or the same receipt delivered early to u), so its ballot is
       unchanged.
   - Every honest ballot, its content and its arrival times are identical. So the honest FULL/EMPTY
     split, and everything downstream, already occurs under the current Spec through fullBound
     asymmetry. That is the case where an equivocating proposer shows E′ to u only.
2. **Axis (b), same-slot optimistic locks.** The reduction keeps every honest ballot and its
   timing, and hence every optimistic or regular lock formed from them. Any conflicting
   confirmations, frozen-statement failure, or §80t-style incomparability (u's EMPTY against a
   finalized C line) in a package run would therefore already occur in the current Spec, where
   Main's statements are proved sorry-free on base. Example arithmetic, kept for the record: with
   K=100, f=30 and honest 45 FULL / 25 EMPTY, an optimistic FULL lock (45+30 ≥ 75) at one observer
   and a regular EMPTY confirmation (55 > 50) at another would need the 30 faulty to count as
   single supporters on both sides. That is a pre-existing question about equivocation detection
   (§61), not a package question.
3. **What the reduction needs:**
   - only the v-side receipt timing differs;
   - v's walk state matters only through uniqueProposal;
   - v is a voter, not the slot-s proposer, so the receipts feed nothing else at v before its
     cast.

   If v is also a later proposer, its slot-(s+1) proposal still sees the receipt by then (≤ Δ).
4. **Verdict.**
   - The package introduces no new run on either axis. Its other changes (the start fallback,
     deleting present) affect only ballots that were PENDING or EMPTY-presented, which makes them
     more comparable, not less.
   - Remaining obligation, as A3 says: nonempty viable heads for the default floor.

**§80ab: reconciliation with Neon and A3. Final package text.**

1. **Start fallback: Neon is right.** §80y (i) bypassed freshFullReady.
   - With the freshness test outside the disjunction, the start cannot stick. Take a start beacon B
     with B.slot+1 = s and B ∉ viableTree S, while `live` gives B ∈ viableTree Φ.tree. Any viable
     descendant W ≠ B would pass through a child of slot ≥ s, which is current-slot, so W ∈ S and
     B ∈ viableTree S. Hence B ∈ viableHeads, and EMPTY ∈ domain(Φ.tree), with no freshness
     needed.
   - For B.slot+1 < s, freshFullReady is vacuous.
2. **W1 over W2.**
   - W2 drops uniqueProposal even when both statuses are in the domain. A late-sample voter that
     sees both C and an EMPTY rival C′ then decides by the tied previous-batch scores and the PTC,
     instead of freshness. That reopens exactly the equivocation arbitration that uniqueProposal
     guarded (§50/§61).
   - W1 changes only states where EMPTY is unavailable, and its splits reduce to the existing
     fullBound asymmetry (§80aa).
   - W1's EMPTY test must range over the **whole tree**, not S. Otherwise it fires at the start
     fallback (B ∉ viableTree S makes `domain S ⟨B,EMPTY⟩` false) and admits a late ⟨B,FULL⟩
     there. In A3's case both forms agree: B ∈ S, and any EMPTY child is current-slot, so in S.
3. **Retreat:** keep it in the first landing and delete it once `tryHead_full_ready` is restated at
   run level. Agreed.

**Final Lean** (AC.lean:213–216, in `walk`):
```
-  let inDomain := fun x => domain sp A Φ S x ∧ (unrestricted ∨ x.status ≠ .full ∨
-    A.targetStamp x < ETime.of (Goldilocks.AC.freeze sp s) ∨
-    ∃ C ∈ Φ.tree, C.slot = s ∧ Extends Φ x ⟨C.root, .pending⟩) ∧
-    (proposer ∨ atPtc ∨ freshFullReady sp A Φ s x)
+  let frozen := fun x => domain sp A Φ S x ∧ (unrestricted ∨ x.status ≠ .full ∨
+    A.targetStamp x < ETime.of (Goldilocks.AC.freeze sp s) ∨
+    ∃ C ∈ Φ.tree, C.slot = s ∧ Extends Φ x ⟨C.root, .pending⟩)
+  let start := fun x => x.root = a.root ∧ x.status ≠ .pending ∧
+    beacon sp Φ a ∉ Φ.viableTree S ∧ domain sp A Φ Φ.tree x
+  let inDomain := fun x => (frozen x ∨ start x) ∧ (proposer ∨ atPtc ∨
+    freshFullReady sp A Φ s x ∨ (x.status = .full ∧ ¬ domain sp A Φ Φ.tree ⟨x.root, .empty⟩))
```
Plus: delete `present` (AC.lean:124–127), use `let x := present x …` → nothing at AC.lean:296 (keep
the retreat's x), and change AC.lean:409 `(AC.present (AC.outputHead …))` → `(AC.outputHead …)`.

**spec.tex** (Fork choice):
- Replace "If neither is in the domain, stop at raw PENDING. The proposal header … synthetic EMPTY
  edge." with:

  "At the walk's start beacon, when it lies outside the frozen viable tree (its lock is live only
  through blocks received after the freeze), its status children are judged in the domain of the
  whole current tree. Ballots, headers and the external head carry the walk's node unchanged."
- After "FULL requires the exact verified envelope and matching local sample.", add:

  "A voter's freshness cut on a previous-slot FULL edge applies only when EMPTY is also available
  at that beacon in the current tree."

**§80ac: waiver scope. Adopt A3's form `frozen x ∧ x.status = .full ∧ ¬ domain sp A Φ S ⟨x.root,.empty⟩`.**

- The waiver matters only when B.slot+1 = s. Then every child of B (including a late E′) is
  current-slot, so it is in S by the current-slot exception, whatever its stamp.
- Viable-head status does not depend on the view, and `frozen x` gives B ∈ viableTree S.
- Hence, under `frozen x`, domain(S) and domain(Φ.tree) agree on ⟨B,EMPTY⟩. The manager's
  late-E′ stop cannot arise, and the two forms are equivalent where it matters.
- A3's form states its scope directly: the frozen conjunct excludes the start. It supersedes the
  §80ab Φ.tree form.
