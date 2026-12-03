# adv2: Sleepy `Extension` across stored-clock changes

Base `950dd19bc`. Fixtures: `scratch/adv2/SleepyExtension.lean`. It copies
`scratch/sk-cinv/SleepyBoundaries.lean` at `20f532e9d`, whose leaf-frame lemmas are private, and
adds section `Adv2`. Check: `lake lean scratch/adv2/SleepyExtension.lean`, with no errors or
warnings.

## Verdict

- **No refutation of frozen `SleepyLayer1.Extension`.** Neither boundary fixture is a ReadyCut
  pair of a valid Sleepy run. Each needs the current split's resolved votes to go against the
  record, and the Sleepy committee bound plus the vote invariant exclude that. This is checked as
  controls and argued at run level.
- **The exclusion has one obligation that is not yet discharged: resolution at the head switch.**
  Every honest current-slot HEAD target passing the read must be in the ready reader's frame by
  `ts s + 2Δ`.
- **One run shape is not excluded by my argument and is not built:** a late old-slot faulty block
  reached through an FG-non-viable parent (see "Residual"). It is a candidate, not a refutation.

## Checked (Lean)

- **`honest_current_keeps_full`.** Same state as `stored_clock_cutoff`, at clock 56. The only
  change is the slot-3 seat's vote, which now extends the FULL record. The head and the tip stay
  `⟨B, FULL⟩`.
- **`honest_late_keeps_full`.** Same state as `stored_clock_expiry`, at clock 80, after the FULL
  lock expires. The anchor falls back to PENDING, but with a FULL slot-4 vote the head and the tip
  stay FULL.
- **Both sketch fixtures run in a one-validator world.**
  - Committee size is `min 1 headSeats = 1`. A nonempty committee needs ready > θ(ready +
    faulty), so under Sleepy the only seat is honest and ready.
  - The record `⟨B, FULL⟩` is an event (`record_origin`, C sketch item 6). C-inv's `V_s` says
    every honest slot-s HEAD extends each event of a smaller label.
  - So the seat's slot-3 (or slot-4) EMPTY vote that drives both flips cannot occur. The
    controls show that the vote the protocol actually casts keeps the read.
- **`headStamp_top_of_absent`.** A held vote whose target root is not in the reader's frame has
  stamp `⊤`. It is a participant but never support.
- **`unresolved_vote_drops`.** Take an older split whose parent is a viable head, and a view whose
  only vote is held but unresolved. If EMPTY is viable, the split is EMPTY with no faulty vote at
  all. This is the residual mechanism, at the step level.

## Argued: why Extension holds at the two boundaries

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

## Residual (not excluded, not built)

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

## Update: the candidate does not close

I set out to build the residual as a run. Ingredient 1, a non-viable parent above the read, turns
out to be infeasible under the invariants that C-inv proves first from Extension's own premises:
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
  a row before a later slot-s vote. The cap then needs C-inv's within-slot `Earlier` induction.
  It is the same argument with T replaced by the latest event before the call.

## Stock comparison (Goldilocks)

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
