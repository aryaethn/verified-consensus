module
public import ConsensusLean.Instances.Goldilocks.Results.Spec.ForwardSecure
public import ConsensusLean.Instances.Goldilocks.Results.Statements.OptimisticInclusion

@[expose] public section

/-! # Optimistic inclusion with forward-secure vote keys (statements)

`Regimes.Growing.OptimisticInclusion` counts the committee members awake and joined at `t_p + Δ`
and honest through `t_p + 2Δ`. Members honest only at `t_p + Δ` are not enough under ordinary keys:
a member compromised just after `t_p + Δ` can have two adversarial slot-`p` votes reach a reader
before its honest one, which admission then refuses (`goldilocks-claims.tex` §"Regime rows", OI).
Those two votes claim slot `p` after its deadline `t_p + Δ`, which forward-secure vote keys rule
out (`Growing.ForwardSecureVotes`, `Results/Spec/ForwardSecure`).

* `Regimes.Growing.OptimisticInclusionForwardSecure`: optimistic inclusion on runs with
  forward-secure vote keys, counting the members honest at `t_p + Δ`. Every other premise and the
  conclusion are those of `OptimisticInclusion`.
* `Regimes.Growing.HonestVotesByDeadline`: on every growing-fault Goldilocks run, a node honest at
  the time of a cut emits a vote at that cut only by the vote's deadline `t_s + Δ`. This is the
  honest side of the forward-secure law: honest code never needs a slot-`s` vote key after the
  deadline, so the deployment can erase it then.

Internal results, as `OptimisticInclusion`: not correctness rows, not part of the challenge or the
obligations. Statements only: no proofs here. -/

namespace Consensus.Goldilocks.Regimes.Growing

open AC (ACParams Payload Vote)

/-- **Optimistic inclusion with forward-secure vote keys.** In R.2's setting, with the optimistic
confirmation on, on a run whose vote keys are forward-secure (`Growing.ForwardSecureVotes`): let
`P` be an honest proposal released at the start `t_p` of slot `p` by a proposer ready then and
still honest at `t_p + hold`, such that every slot-`p` vote of a node honest at `t_p + Δ` has head
`P`, and such that at least three quarters of the committee size are members of slot `p`'s
committee awake and joined at `t_p + Δ` and honest at `t_p + Δ` (an adversary of at most a quarter
of the committee at the vote deadline). Then `P` is in the confirmed read of every node ready at
`t` and awake and joined throughout `[t_p, t_p + 2Δ]`, for every `t ≥ t_p + 2Δ`. -/
def OptimisticInclusionForwardSecure : Prop :=
  ∀ (sp : ACParams)
    (dg : Digest (List (FG.Att sp.n)) (Payload sp.n)) (H : Time → Set (Fin sp.n))
    (tr : GoldilocksTrace sp) (proposer : Nat → Fin sp.n) (ΔF : Time)
    (K : AC.CommitteeDict sp.n),
    sp.optimistic = true →
    Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr
      (AC.committeeStart sp.genesisRoot K) →
    Consensus.Goldilocks.Growing.ForwardSecureVotes tr H →
    Compose.NoCollRun dg tr → Compose.Growing.CommitteeFacts tr H K →
    tr.SleepyRunAt H ΔF (ahead sp) → CommitteeSleepy tr H K →
    ∀ (p : Nat) P, ReadyProposalAt tr H (catchUp sp) (sp.ts p) (hold sp) P →
      Healing.Unanimous tr (H (sp.ts p + sp.Δ)) p P →
      3 * sp.committeeSize ≤
        4 * {x | x ∈ K.committee p ∧ x ∈ H (sp.ts p + sp.Δ) ∧
          tr.awake x (sp.ts p + sp.Δ) ∧ tr.JoinedAt x (sp.ts p + sp.Δ)}.ncard →
      ∀ y t j, sp.ts p + 2 * sp.Δ ≤ t → ReadyAt tr H (catchUp sp) y t →
        (∀ d, sp.ts p ≤ d → d ≤ sp.ts p + 2 * sp.Δ → tr.awake y d ∧ tr.JoinedAt y d) →
        CutAfter tr j t → Anc (tr.HonestBlocksAt H) P (readAfter tr y j t)

/-- **Honest votes meet their deadline.** On every growing-fault Goldilocks run, from any AC
starts, a node honest at the time of cut `j` that emits the vote `m` at `j` does so by the vote's
deadline: `tr.time j ≤ t_{m.slot} + Δ`. -/
def HonestVotesByDeadline : Prop :=
  ∀ (sp : ACParams) (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (Payload sp.n)) (H : Time → Set (Fin sp.n))
    (tr : GoldilocksTrace sp) (ini : Fin sp.n → (goldilocksNode sp).State),
    Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini →
    ∀ y j (m : Vote sp.n), y ∈ H (tr.time j) → tr.EmitAt y j m →
      tr.time j ≤ Consensus.Goldilocks.Growing.voteDeadline sp m.slot

end Consensus.Goldilocks.Regimes.Growing

end
