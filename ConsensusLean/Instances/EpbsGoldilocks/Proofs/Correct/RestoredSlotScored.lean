module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService

/-! # The slot-`s` votes in every honest slot-`(s + 1)` cast view

The `scored` input of `restored_early_timing`: at a restored slot `s` (`b₁ ≤ ts s + Δ`), every
honest slot-`(s + 1)` HEAD cast's recorded scored declaration splits its participants into `H`
(the slot-`s` seats ready at the cast's time) and fewer others, with `H` among the participants,
and each `H`-signed held ballot an honest slot-`s` emission by `ts s + Δ` above `P`. The holders
cast by `ts s + Δ` (`restored_cast_prev_holder`), post-stop service relays the ballots to the
joined caster before the freeze, and the outage counts give `|O| < |H|`; `carry` is needed only for those holders, ready at
the recipient cast's time
(`outage_vote_signer_counts`, at the cast's time). Every honest slot-`(s + 1)` cast is covered,
emitting or not before `y`'s; only emitting casts are needed, since locks, toFG sources and
anchors above a block descend from honest HEAD targets. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

open Classical in
/-- **Every honest slot-`(s + 1)` cast view holds the ready slot-`s` holders' ballots above `P`,
outnumbering the others.** -/
theorem restored_slot_scored {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {avail : PayloadId → Time → Prop} (adm : Admissible ep r avail) {T b₀ b₁ : Time}
    (hout : OutagePolicy r T b₀ b₁) (pre : ACServiceBefore r b₀) (post : PostStopService r b₁)
    {s : Nat} (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC) {P : Node}
    (carry : ∀ (w c : HeadVote (Fintype.card V)) (k m : Nat), EmittedAt r w k → w.slot = s + 1 →
      EmittedAt r c m → c.slot = s →
      let η := (12 * (ep.k : Time) + 7) * r.1.ΔAC
      let cc := max ((epbsSystem ep V).cDur (epbsContract ep) r) (η - 1)
      r.2.key c.signer ∈ (r.2.point.retain (evtTime r k)).readyAt cc (evtTime r k) →
      RunExtends r P c.target) :
    ∀ (w : HeadVote (Fintype.card V)) (k : Nat) (qw : Tally (Fintype.card V)),
      qw ∈ Reads.talliesAt r (r.2.key w.signer) k → qw.emittedHead = some w → w.slot = s + 1 →
      ∃ H O : Finset (Fin (Fintype.card V)), O.card < H.card ∧ H ⊆ qw.heads.participants ∧
        qw.heads.participants ⊆ H ∪ O ∧
        ∀ c ∈ qw.heads.held, c.signer ∈ H → ∃ m, EmittedAt r c m ∧
          RunExtends r P c.target ∧ evtTime r m ≤ 4 * r.1.ΔAC * s + r.1.ΔAC := by
  sorry

end Consensus.EpbsGoldilocks.Correct

end
