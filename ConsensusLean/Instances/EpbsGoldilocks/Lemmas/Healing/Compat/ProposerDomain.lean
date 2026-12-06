module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FullDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.DomainLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OlderFastRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerStatusLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerLocks
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws
import Mathlib.Tactic.Ring

/-! # The proposer walk's domain on a node's line after a reset

The per-lock domain input of `proposal_extends_prevSlot_lock` (`hDom`): every node at or below a
node `x` is in the proposer walk's domain over its erased read frame, given `x`'s block on a
viable line with a child binding `x`'s status after a line reset (`viable_line_at_read_erase` at
the proposer's cut) and the FULL edges of `x`'s line ready in the read state (as
`proposalRead_line_ready` supplies them), by `AC.domain_on_line_tree`. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- **An honest supporter of an optimistic writer's quorum emitted its ballot.** The quorum is
three quarters of the slot's committee and fewer than half of the seats are faulty by the
horizon, so a supporter's signer is honest by the horizon; its pooled ballot was emitted
(`pool_ballot_emitted`). -/
theorem optimisticSupporter_emitted (hv : (epbsSystem ep V).Valid r) {s : Nat}
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {v₁ : V} {j₁ : Nat} {q : Tally (Fintype.card V)} {x' : Node}
    (hk : q.kind = .optimistic) (hqs : q.slot = s) (hj₁ : j₁ < r.2.events.length)
    (hp : ReadPooled r v₁ j₁ q) (hc : Compat.Confirms (Family.params (Reads.atCut r v₁ j₁)) q x') :
    ∃ a ∈ optimisticSupporters q x', ∃ ja, EmittedAt r a ja ∧ a.slot = s := by
  set seats := r.2.sel (.c1 s)
  set F := seats.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon
  set S := (optimisticSupporters q x').image Ballot.signer
  obtain ⟨hQq, hQs⟩ := optimistic_quorum hk hc
  have hSseats : S ⊆ seats := by
    intro k hk'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
    have := hp.seated hv b (Finset.mem_union_right _ (hQs b hb).1)
    rw [hqs] at this
    exact this
  have hQ' : 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card := hQq
  obtain ⟨k, hkS, hkF⟩ : ∃ k ∈ S, k ∉ F := by
    by_contra hall
    push Not at hall
    have := Finset.card_le_card (show S ⊆ F from hall)
    omega
  have hkh : r.2.point.HonestAt (r.2.key k) r.2.horizon := by
    by_contra h
    exact hkF (Finset.mem_filter.mpr ⟨hSseats hkS, h⟩)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hkS
  obtain ⟨hasl, u, hu⟩ := readPooled_iff.mp hp a (Finset.mem_union_right _ (hQs a ha).1)
  have hτ : r.2.cutTime (j₁ + 1) ≤ r.2.horizon := by
    have hv' : r.2.ExecutionValid := hv
    simp only [Model.Run.cutTime, List.getElem?_eq_getElem hj₁]
    exact (hv'.in_horizon _ (List.getElem_mem hj₁)).2
  obtain ⟨ja, -, he⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hj₁) hu
    (fun hf => hkh (r.2.point.faultyAt_mono hτ hf))
  exact ⟨a, ha, ja, he, hasl.trans hqs⟩

end Consensus.EpbsGoldilocks

end
