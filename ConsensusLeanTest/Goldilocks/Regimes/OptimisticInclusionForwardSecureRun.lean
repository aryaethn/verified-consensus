module
public import ConsensusLeanTest.Goldilocks.Regimes.OptimisticInclusionRun
public import ConsensusLean.Instances.Goldilocks.Results.Statements.OptimisticInclusionForwardSecure
public import ConsensusLean.Instances.Goldilocks.Proofs.Growing.ForwardSecure.Main
@[expose] public section

/-! # Forward-secure vote keys: how the law relates to the run model, and the premises of
optimistic inclusion with forward-secure keys on a concrete run

**The law is a restriction, and only that** (`Growing.ForwardSecureVotes`,
`Results/Spec/ForwardSecure`):

* `forwardSecureVotes_receipt`: on an antitone honest set, the forward-secure law gives the ordinary
  receipt law of `Growing.LocalRunWith.msg_unforgeable` (at `sg := Vote.val`): a validator honest at
  the receipt is honest at the earlier of the receipt and the deadline. So it only removes runs.
* `forwardSecureVotes_of_const`: at a constant honest set every growing-fault Goldilocks run
  satisfies it, so with no compromise during the run it removes nothing: the run's
  `msg_unforgeable` gives the emission and `honest_votes_by_deadline` its deadline.

**The premises hold** (CONTRIBUTING "Statements", kind (a)). On the one-validator tick run of
`Regimes/OptimisticInclusionRun` (`n = 1`, `Δ = 1`, `t_s = 4s`, the constant honest set, the full
committee), every premise of `Regimes.Growing.OptimisticInclusionForwardSecure` holds together for
the own block `blk p` of every slot `p ≥ 1`, the validator as reader and every `t ≥ t_p + 2Δ`
(`optimisticInclusionForwardSecure_premises`): the premises of `optimisticInclusion_premises`, the
forward-secure law (`forwardSecureVotes_of_const`), and the committee premise with the one member
honest at `t_p + Δ`. With `n = 1` and `f = 0` this shows the premises consistent, not met with
faults.

**Reachability** (kind (b)): `optimisticInclusionForwardSecure_reached`: on that run the conclusion
holds, the own block `blk p` is in the validator's confirmed read at every `t ≥ t_p + 2Δ`, by
`Regimes.Growing.optimistic_inclusion_forward_secure` applied to those premises. -/

namespace Consensus.Goldilocks.Test.OptimisticInclusion

open AC Node Witness Witness.One ChainFrame

/-- **Forward security only restricts.** On an antitone honest set, the forward-secure vote law
gives the ordinary receipt law: a vote whose validator is honest at the receipt, received by a node
honest then, was emitted by that validator at an earlier cut. -/
theorem forwardSecureVotes_receipt {sp : ACParams} {tr : GoldilocksTrace sp}
    {H : Time → Set (Fin sp.n)} (hH : Antitone H) (h : Growing.ForwardSecureVotes tr H) :
    ∀ y i (m : Vote sp.n), y ∈ H (tr.time i) → tr.MsgCallAt y i m → m.val ∈ H (tr.time i) →
      ∃ j < i, tr.EmitAt m.val j m :=
  fun y i m hy hc hm =>
    let ⟨j, hj, _, he⟩ := h y i m hy hc (hH (min_le_left _ _) hm)
    ⟨j, hj, he⟩

/-- **Constant faults lose nothing.** At a constant honest set, every growing-fault Goldilocks run
has forward-secure vote keys: the run's `msg_unforgeable` gives an earlier emission, by a validator
honest throughout, which meets its deadline (`honest_votes_by_deadline`). -/
theorem forwardSecureVotes_of_const {sp : ACParams} {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H₀ : Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg (fun _ => H₀) tr ini) :
    Growing.ForwardSecureVotes tr (fun _ => H₀) := by
  intro y i m hy hc hm
  obtain ⟨j, hj, he⟩ := hrun.msg_unforgeable y i m hy hc hm
  exact ⟨j, hj,
    Regimes.Growing.honest_votes_by_deadline sp proposer dg _ tr ini hrun m.val j m hm he, he⟩

/-- (a) **The premises of optimistic inclusion with forward-secure keys hold together** on the tick
run, for the own block `blk p` of every slot `p ≥ 1`, the validator as reader and every
`t ≥ t_p + 2Δ`, with the first cut `8(t + 1)` after `t`. -/
theorem optimisticInclusionForwardSecure_premises (p t : Nat) (hp : 1 ≤ p)
    (ht : 4 * p + 2 ≤ t) :
    sp1.optimistic = true ∧
      Consensus.Goldilocks.Growing.GoldilocksRun (sp := sp1) (fun _ => v0) dg1
        (fun _ => Set.univ) (tickRun N1 dg1)
        (committeeStart sp1.genesisRoot (CommitteeDict.full sp1.n)) ∧
      Growing.ForwardSecureVotes (tickRun N1 dg1) (fun _ => Set.univ) ∧
      Compose.NoCollRun dg1 (tickRun N1 dg1) ∧
      Compose.Growing.CommitteeFacts (tickRun N1 dg1) (fun _ => Set.univ)
        (CommitteeDict.full sp1.n) ∧
      (tickRun N1 dg1).SleepyRunAt (fun _ => Set.univ) 1 (Regimes.Growing.ahead sp1) ∧
      Regimes.Growing.CommitteeSleepy (tickRun N1 dg1) (fun _ => Set.univ)
        (CommitteeDict.full sp1.n) ∧
      Regimes.Growing.ReadyProposalAt (tickRun N1 dg1) (fun _ => Set.univ)
        (Regimes.catchUp sp1) (sp1.ts p) (Regimes.Growing.hold sp1) (blk p) ∧
      Healing.Unanimous (tickRun N1 dg1) ((fun _ => Set.univ) (sp1.ts p + sp1.Δ)) p (blk p) ∧
      3 * sp1.committeeSize ≤
        4 * {x | x ∈ (CommitteeDict.full sp1.n).committee p ∧
          x ∈ (fun _ => Set.univ) (sp1.ts p + sp1.Δ) ∧
          (tickRun N1 dg1).awake x (sp1.ts p + sp1.Δ) ∧
          (tickRun N1 dg1).JoinedAt x (sp1.ts p + sp1.Δ)}.ncard ∧
      sp1.ts p + 2 * sp1.Δ ≤ t ∧
      Regimes.Growing.ReadyAt (tickRun N1 dg1) (fun _ => Set.univ) (Regimes.catchUp sp1)
        v0 t ∧
      (∀ d, sp1.ts p ≤ d → d ≤ sp1.ts p + 2 * sp1.Δ →
        (tickRun N1 dg1).awake v0 d ∧ (tickRun N1 dg1).JoinedAt v0 d) ∧
      Regimes.CutAfter (tickRun N1 dg1) (8 * (t + 1)) t := by
  obtain ⟨hopt, hrun, hnc, hcf, hsl, hcs, hrp, hun, -, hle, hready, haw, hcut⟩ :=
    optimisticInclusion_premises p t hp ht
  refine ⟨hopt, hrun, forwardSecureVotes_of_const hrun, hnc, hcf, hsl, hcs, hrp, hun, ?_, hle,
    hready, haw, hcut⟩
  have hts : sp1.ts p = ((4 * p : Nat) : Time) := ts_eq p
  have hts0 : (0 : Time) ≤ sp1.ts p := by rw [hts]; exact Int.natCast_nonneg _
  rw [committee_ncard (u := sp1.ts p + sp1.Δ)
    (hts0.trans (le_add_of_nonneg_right sp1.toParams.hΔ.le))]
  decide

/-- (b) **Optimistic inclusion with forward-secure keys, reached** on the tick run: the own block
`blk p` of every slot `p ≥ 1` is in the validator's confirmed read after every `t ≥ t_p + 2Δ`. -/
theorem optimisticInclusionForwardSecure_reached (p t : Nat) (hp : 1 ≤ p) (ht : 4 * p + 2 ≤ t) :
    Consensus.Goldilocks.Anc ((tickRun N1 dg1).HonestBlocksAt (fun _ => Set.univ)) (blk p)
      (Regimes.readAfter (tickRun N1 dg1) v0 (8 * (t + 1)) t) := by
  obtain ⟨hopt, hrun, hfs, hnc, hcf, hsl, hcs, hrp, hun, hq, hle, hready, haw, hcut⟩ :=
    optimisticInclusionForwardSecure_premises p t hp ht
  exact Regimes.Growing.optimistic_inclusion_forward_secure sp1 dg1 _ _ _ 1 _ hopt hrun hfs hnc
    hcf hsl hcs p (blk p) hrp hun hq v0 t (8 * (t + 1)) hle hready haw hcut

end Consensus.Goldilocks.Test.OptimisticInclusion

end
