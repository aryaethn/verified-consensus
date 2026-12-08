module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The EMPTY binding of an honest proposal attaches to a viable head in its proposer tally.
This supplies the EMPTY-eligibility arm of deadline replay even when the proposer's tip is
PENDING; it does not depend on the caster's frame or on network service. -/
theorem deadline_proposer_resolved_or_empty {g : Time} (hh : HealthyRun r g) {i k : Nat}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hk : Q.slot = k + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {j : Nat} :
    let sp := Family.params (Reads.atCut r y j)
    (AC.walk sp (eraseState (proposalRead ep r i (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
      (∀ R ∈ p.frame.tree, ChildBinds R Q .empty → R ∈ p.frame.viableHeads ∨
        ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty) := by
  refine Or.inr fun R hR hBind => Or.inl ?_
  have hit := (hh.1.1.in_horizon _ (List.mem_of_getElem? hQ.1.1)).2
  have hle : evtTime r i ≤ r.2.horizon := by
    simpa only [evtTime, Model.Run.cutTime, hQ.1.1] using hit
  have hmargin := horizon_faults_below_intersection hh.2.2.2.1.1
  have heq : ({a | r.2.point.HonestAt (r.2.key a) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ =
      r.2.key ⁻¹' (↑(r.2.point.faultyAt r.2.horizon) : Set V) := by
    ext a
    simp [EnvPoint.HonestAt]
  have hrange : (↑(r.2.point.faultyAt r.2.horizon) : Set V) ⊆ Set.range r.2.key := by
    rw [r.2.key.surjective.range_eq]
    exact Set.subset_univ _
  rw [heq, Set.ncard_preimage_of_injective_subset_range r.2.key.injective hrange,
    Set.ncard_coe_finset] at hmargin
  have hV := proposal_read_walk_parent_viable hh.1 hQ.1 (by omega)
    ((Finset.card_le_card (r.2.faultyAt_mono hle)).trans_lt hmargin)
  obtain ⟨-, hframe, -, -, hparent, -⟩ := proposed_read_walk r hk hQ.1 hp hpk
  rw [← hk] at hframe hparent
  let t := slotStart r Q.slot
  let L := proposalRead ep r i (r.2.key Q.proposer) t
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  change p.frame = Φ at hframe
  change (AC.walk (Family.params L) (eraseState L.node.ac) Φ t true).2.2.head ∈ Φ.viableHeads at hV
  rw [← hframe] at hV
  have hOK := deadline_proposer_frame_ok hk hQ hp hpk
  change Q.parent = some (AC.walk (Family.params L) (eraseState L.node.ac) Φ t true).2.2.head.root
    at hparent
  rw [← hframe] at hparent
  obtain rfl := hOK.coherent.1 hR (hOK.viableHeads_subset hV)
    (Option.some.inj (hBind.1.symm.trans hparent))
  exact hV

end Consensus.EpbsGoldilocks

end
