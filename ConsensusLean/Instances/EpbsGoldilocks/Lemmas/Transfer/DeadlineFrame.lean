module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame

public section

namespace Consensus.EpbsGoldilocks

private theorem erased_frame_ok {n : Nat} {Φ : Frame n} (hΦ : Goldilocks.FrameOK Φ) :
    Goldilocks.FrameOK (eraseFrame Φ) := by
  refine ⟨hΦ.finite.image _, ⟨?_, ?_⟩, ⟨⟨_, hΦ.rooted.1, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    exact congrArg eraseBlock (hΦ.coherent.1 hB hC he)
  · rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ he
    exact hΦ.coherent.2 B hB C hC he
  · rintro _ ⟨C, hC, rfl⟩
    exact anc_erase (hΦ.rooted.2 C hC)
  · rintro _ ⟨C, hC, rfl⟩
    exact ⟨C, hΦ.viableHeads_subset hC, rfl⟩

/-- An emitted HEAD's tally frame is well formed at its actual call, not merely backed by
blocks retained at the next cut. -/
theorem deadline_cast_frame_ok {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) :
    Goldilocks.FrameOK q.frame := by
  obtain ⟨p, -, -, -, -, -, hf⟩ := cast_call_store hv hq hh
  rw [hf]
  exact erased_frame_ok (Goldilocks.Store.frame_realization _ _ _ _
    (reachable_fgBeforeCall (r := r) y j p))

/-- The recorded proposer frame is well formed: the advance to the proposal read leaves the
reachable FG store at its pre-event cut unchanged. -/
theorem deadline_proposer_frame_ok {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {i k : Nat}
    {Q : Beacon (Fintype.card V)} (hQs : Q.slot = k + 1) (hQ : HonestProposal r i Q)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) : Goldilocks.FrameOK p.frame := by
  obtain ⟨-, hpFrame, -, -, -, -⟩ := proposed_read_walk r hQs hQ.1 hp hpk
  rw [hpFrame]
  change Goldilocks.FrameOK (eraseFrame
    (proposalRead ep r i (r.2.key Q.proposer) (slotStart r (k + 1))).node.fg.toFrame)
  rw [proposalRead_fg_eq_atCut]
  exact erased_frame_ok (Goldilocks.Store.frame_realization _ _ _ _
    (reachable_atCut (r := r) (r.2.key Q.proposer) i))

end Consensus.EpbsGoldilocks

end
