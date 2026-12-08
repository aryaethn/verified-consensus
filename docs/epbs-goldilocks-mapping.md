# ePBS Goldilocks claims and their Lean statements

The references are the G-numbered paragraphs of [claims.tex](../specs/epbs-goldilocks/tex/claims.tex).
Each row names a proposition, not a proof. The first seven are protocol claims; the last three
are conditional economic milestones and are not correctness assumptions.

| Reference | Rule or read | Statement |
| --- | --- | --- |
| G4(a) | Direct family on every valid run; recurrence counts designated ready self-builders, not successful proposals | `Consensus.EpbsGoldilocks.EpbsGoldilocksCorrect`; certified headline `Consensus.EpbsGoldilocks.EpbsGoldilocksCorrectAll` (every parameter set with `3 · fgSlots ≤ timeout` and finite validator type, with the laws, non-framing, nesting, final monotonicity and accountable safety for every parameter set) |
| G4(b) | Refined beacon read with its bound parent status: regular at 6Δ, optimistic before 2Δ on every header. Designated self-FULL: regular at 10Δ or optimistic before 6Δ under the respective next-slot premises | `Consensus.EpbsGoldilocks.HonestProposalIncludedConfirmed` |
| G4(c) | G4(a), G4(b) and payment erasure; no PTC participation floor | `Consensus.EpbsGoldilocks.OracleBoundedPtcImmunity` |
| G4(c), erasure | Erase payment evidence but retain the root; AC actions commute and FG projection, confirmed block and head are unchanged | `Consensus.EpbsGoldilocks.PaymentNonInterference` |
| G5(a) | Every FULL on the honest confirmed prefix, including implicit parent bindings and carried locks, has its binding envelope received by the reader at the read time | `Consensus.EpbsGoldilocks.ConfirmedFullAncestorsAvailable` |
| G5(b), next slot | Honest parent binding to FULL at s+1 implies the proposer received the parent's binding envelope, whether the PTC or the proposer's own HEAD view chose FULL | `Consensus.EpbsGoldilocks.NextProposalFullAvailable` |
| G5(b), later | Every FULL ancestor, in the honest proposer's frame, of a proposal at s+2 or later has its binding envelope received by the proposer | `Consensus.EpbsGoldilocks.LaterProposalRejectsUnavailableFull` |
| G1 | The waiting builder releases for its first qualifying root. Under fast hop and retained viability, early FULL under next-slot optimism; FULL and one debit at each ready read from 10Δ if the FG drain for s+1 holds through that read | `Consensus.EpbsGoldilocks.WaitingRevealCanonicalFull` |
| G2 | Synchronous builder ingress below the release threshold and erased HEAD keys: no signed payload or debit on either ledger | `Consensus.EpbsGoldilocks.WaitingNoReleaseNoCharge` |
| G3 | A solvent header bid, bounded C1 ingress and a timely canonical carrier opportunity in s+1 or s+2 imply carrier extension. Each honest read from 14Δ gives one proposer credit if the FG drain for s+1 (the slot after the original proposal) holds through that read | `Consensus.EpbsGoldilocks.HonestProposerPaid` |

G4(a) is proved without premises as `Consensus.EpbsGoldilocks.Correct.correct_of_valid`: its network
service premise holds of every valid run (`Consensus.EpbsGoldilocks.regimeService_of_valid`). It is certified
by the comparator as `Consensus.EpbsGoldilocks.EpbsGoldilocksCorrectAll` (`Challenge.lean`).

The optimistic readers in G1 and G4(b) have Goldilocks `OptimisticInclusion`'s scope:
ready at the cutoff and awake and AC-joined throughout the closed window ending there.
The window is [ts(s), ts(s)+2Δ] for the G4(b) beacon and [ts(s+1), ts(s+1)+2Δ] for
FULL in both claims. AC-joined means no restart or a last restart at or before the
previous slot's start. The earlier confirmed read occurs strictly before the cutoff.

G1 does not establish retained viability or FG finality. G4(b) makes no payload promise for
the external block itself. At slot s the beacon can confirm the status of its **parent**; its own
status cannot confirm in s. G5 concerns payload receipt at the reader or proposer, not a
reconstruction algorithm or an unconditional guarantee about the PTC.
