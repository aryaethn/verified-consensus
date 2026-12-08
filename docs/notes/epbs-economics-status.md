# ePBS economics (G1, G3): parked proof state

The payment properties `WaitingRevealCanonicalFull` (G1) and `HonestProposerPaid` (G3) in
`Milestones/Statements/Economics.lean` are parked; correctness rows come first. This note records
what is proved and the planned route, so the work can resume.

## Proved

- `Lemmas/Healthy/CatchUp.lean`: `catchUp_of_alignedStart`. Under `AlignedStart s`, an
  `HonestRead` reader at `u` is awake on `[max (ts(s) - ΔAC) 0, u]`; it is `ReadyRead` once
  `u ≥ ts(s) + 19ΔAC + 1`. G3's last conjunct is to be proved for readers honest at `u` and awake
  since a time at most `ts(s)` (first conjunct), which covers the reads from `ts(s) + 14ΔAC`.
- `Lemmas/Economics/FirstCheck.lean`: `first_check`. G1's release conjunct reduces to one property
  `Good i q B` of the first qualifying release check of an eligible block (it fired, and its
  binding envelope is in `releasesAt i`).

## G1 release conjunct: open obligations

1. A disclosed bid of the honest waiting builder was offered by its offer duty before every
   slot-`s` release call.
2. The builder offers at most one bid per slot (by event index, not clock: a restart at the offer
   time moves the clock first).
3. A closed slot guard (`released` has a slot-`s` bid) witnesses an earlier qualifying fire for an
   eligible block with the same bid; the own-proposal branch is excluded by the one-seat proposer
   selection.
4. Release checks of an event read in call order, then candidate order, and the chosen block is
   the first eligible candidate; with 3, the first qualifying check fires.
5. The fired envelope is released in the same event. This needs the scoped retry flush and
   `final_recordOwn_outbox_stable` (in progress, for correctness).

## G1/G3 persistence: planned route

- FG viability from `fg_line_viable_step` (healing FG line) with the post-reset fast-lock
  compatibility of the carrier line (`PostResetFastOnCarrier`, beacon level) as input.
- G3 payment by the two ledger folds: FULL with a held binding envelope, or EMPTY with a carrier at
  most two slots later carrying `paymentCount` exact signers. What remains is the carrier on every
  honest reader's confirmed chain with `Anc B C` (record and anchor reach `C` by the read).
