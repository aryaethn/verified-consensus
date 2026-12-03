# adv2: FG viability across cache changes in an outage run (`persists`)

Base `work/epbs-m4-base` 9ab167a9d. Scratch only; not for landing.
Check: `lake lean scratch/adv2/PersistsFGViability.lean` (passes with no warnings; a perturbed
`decide` expectation fails, so the fixtures are evaluated).

## Verdict

No counterexample to `Correct.Persists`. The FG withholding mechanism (`G4aRejection/FGWithhold`,
`WithholdPrefix`) cannot move `a`'s line out of the viable tree inside an `OutagePolicy` run.
To do so it needs honest FG rows naming an entry that is refined-incompatible with
`a = confirmedRead r x T`. Such rows need an honest FG source (a live fast-lock ancestor, via
`toFG`) that is refined-incompatible with `a`. The persists premises exclude that source, by the
same lock argument lane E must make anyway. No FG-height premise (H4-style) is needed for
`persists`.

**Why G1/G3 differ.** G1/G3 read a block B proposed after GST under Healthy. Honest rows signed
before GST, from asynchronous views, can name a sibling of B's line. Nothing confirmed earlier
constrains them, so `FGDrained` is needed. For `persists`, `a` is confirmed at T under
`SyncUntil b₀`, which is synchronous from time 0. Every honest fast lock before b₀ is then
comparable with `a` by event safety, and the outage counts keep that true through the outage.

## The mechanism, run in the persists geometry (`PersistsFGViability.lean`)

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

## Lemmas for lane E (in proof order)

- **E1. Refined source invariant.** Take every attest call by a node honest at it, in a run with
  the `OutageReadPoint.protection` premises. Its `toFG` source x is the deepest domain ancestor
  of a live fast-lock target with `slot ≤ l.slot + 2`. Claim: x is `CompatibleNodes`-comparable
  with `a`. Only **fast** locks matter. Slow locks at polluted labels may be incompatible, but
  `toFG` filters on `l.fast`. `live` only retreats to an ancestor, which keeps comparability.
  Fast locks come from `optimistic` (target = the `optimisticSelect` result) and from `regular`'s
  `f` (target ⪯ the `getConfirmation` result, with ≥ c/2 support).
  - **E1a: locks formed at cuts ≤ endCut b₀.** Each fast-lock target is a `ConfirmedEvent` or an
    ancestor of one. Prefix-local `EventSafety` (the `PrefixAgreement` lane E already plans)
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
    witness obligation lane E already names; it is AC, not FG.
  - If a `Full X` is viable, B's child on X's chain binds FULL and lies in the viable tree.
  - F: the store sets F only to some X with `Anc X J`. So `Good F` (the ancestors of J form a
    chain). Either F ⪯ B, or F is on the FULL side, which gives root cover
    `RunExtends a ⟨F.root,.pending⟩`.

## What would break it

- An honest attest call whose source is refined-incompatible with `a`. That is a failure of E1:
  a fast lock formed against the counts, or an event-safety failure before b₀. That would be a
  finding against `sleepySafe`/C-inv or the outage counts, not a missing FG premise.
- 2f ≥ n at a read. This is excluded by θ = 1/2.

## Stock comparison (Goldilocks)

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
