module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastStatus
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs

/-! # The proposer's walk cover of a node the previous slot's HEADs extend, in a Sleepy run

The Sleepy analogue of `proposerStatusCover_of_casts`: a ready proposer of slot `s + 1`, held one
delay after its slot start, reads at `ts(s + 1)` a view in which the honest slot-`s` ballots that
extend `x` outnumber the others (`committee_bound_capped` in place of `CommitteeHonestHalf`, and AC
service before the horizon in place of `NetService`), so its walk covers `x`
(`ProposerStatusCover`, consumed by `runExtends_of_proposerStatusCover`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The proposer's walk covers a node the previous slot's HEADs extend**, in a Sleepy run. -/
theorem proposerStatusCover_of_sleepy (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i + r.1.ΔAC))
    (hFB : ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B)
    {x : Node}
    (hx : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = x.root ∧ B.slot < C.slot ∧
      (x.status ≠ .pending → B.slot + 1 < C.slot))
    (habove : ∀ a j, EmittedAt r a j → s ≤ a.slot →
      r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r x a.target)
    (hDom : ∀ y, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
        (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) y x →
      AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node)).tree y) :
    ProposerStatusCover r i C x := by
  sorry

end Consensus.EpbsGoldilocks

end
