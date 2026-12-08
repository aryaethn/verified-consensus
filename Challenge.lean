module
public import ConsensusLean.Statements.Review
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct

@[expose] public section

/-! # Comparator challenge (non-default library; never built by `lake build`)

The five review statements of `ConsensusLean/Statements/Review.lean`, the three Goldilocks
statements, the obligations endpoint and its headline forms (`MeetsObligations`,
`GoldilocksCorrect`, `GoldilocksCorrectWithExcuses`), and the ePBS Goldilocks headline
`EpbsGoldilocksCorrectAll` (`milestone_statements_modules` in `scripts/boundaries.toml`), with
`sorry` proofs.
`lake comparator` (`comparator.json`, CI only) checks that the solution module `Solution` proves
exactly these statements, built from Spec alone, under `propext`, `Quot.sound` and
`Classical.choice`. The other Goldilocks and ePBS milestones are proved lemmas, not certified here
(`docs/decisions.md` §"Trusted surface and Challenge scope"). -/

theorem Consensus.Review.obligationsSufficient : Consensus.Review.ObligationsSufficient := sorry
theorem Consensus.Review.regimesRealizable : Consensus.Review.RegimesRealizable := sorry
theorem Consensus.Review.logFaithful : Consensus.Review.LogFaithful := sorry
theorem Consensus.Review.heldIffServed : Consensus.Review.HeldIffServed := sorry
theorem Consensus.Review.obligationsSufficientOn : Consensus.Review.ObligationsSufficientOn := sorry
theorem Consensus.Goldilocks.meetsObligations : Consensus.Goldilocks.MeetsObligations := sorry
theorem Consensus.Goldilocks.goldilocksCorrect : Consensus.Goldilocks.GoldilocksCorrect := sorry

/-- On every structural run: the full behaviour on that single run, or a forgery,
credential failure or inadmissible selection. Collisions excuse only `Holds`
rows, never `HoldsAlways` rows. The laws `convicts_mono` and `view_mono` remain
global over all runs. `SelValid` checks every role, including slots beyond the
horizon, of selection data fixed before execution; a failure need not be observed.
No execution binding is assumed; adequacy and realizability keep their clean witnesses. -/
theorem Consensus.Goldilocks.goldilocksCorrectWithExcuses : Consensus.Goldilocks.GoldilocksCorrectWithExcuses := sorry

/-- For every parameter set `ep` and every finite validator type: if `3 * ep.fgSlots ≤ ep.timeout`,
the direct ePBS family is a correct protocol at its contract with no restriction of its valid runs
(G4(a)); and, with no bound on the timeout, the laws, non-framing, nesting and final monotonicity
hold on every valid run, and accountable safety up to hash collisions. `2 ≤ ep.fgSlots` is the
standing bound of every `EpbsParams`. -/
theorem Consensus.EpbsGoldilocks.epbsGoldilocksCorrectAll : Consensus.EpbsGoldilocks.EpbsGoldilocksCorrectAll := sorry

end
