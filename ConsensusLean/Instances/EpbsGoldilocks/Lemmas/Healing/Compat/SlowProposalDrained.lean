module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowProposalCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerStatusLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Older slow locks are below a post-drain honest proposal

An honest node's slow lock of slot at least `Q.slot − k` and at most `Q.slot − 2`, held at a cut
before `ts(Q)`, is a slow source lock at the floor `Q.slot − k`. The run is drained at `Q`'s slot,
the reset seed carries to `Q` (`seedCarry_at_proposal`), and the slow ballot carry places the
lock's target below `⟨Q, PENDING⟩` (`slowLock_runExtends_proposal_of_ballotCarry`).
-/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Older slow locks lie below a post-drain honest proposal** (the slow input of the cast lock
lines): in a drained admissible run, for an honest proposal `Q` of a slot at least the drained slot
whose first delay ends by `z`, every slow lock of an honest node at a cut before `ts(Q)`, of slot
between `Q.slot − k` and `Q.slot − 2`, has its target below `⟨Q, PENDING⟩`. -/
theorem slowLock_runExtends_proposal_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hu : u ≤ Q.slot) (hzQ : slotStart r Q.slot + r.1.ΔAC ≤ z) :
    ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r Q.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = false →
        Q.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ Q.slot →
        RunExtends r l.target ⟨Q.root, .pending⟩ := by
  intro v n hn hvn hnQ l hl hf hσl hgap
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hdr : drainTime ep r aR ≤ u := hD.2.2.2.2.1
  unfold drainTime at hdr
  have hk2 := ep.two_le_k
  obtain ⟨s, hs⟩ : ∃ s, Q.slot = s + 1 := ⟨Q.slot - 1, by omega⟩
  have hD' : DrainedAt ep r g aR Q.slot z :=
    ⟨hD.1, hD.2.1.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hu) (by linarith)) _), hD.2.2.1, hD.2.2.2.1,
      hD.2.2.2.2.1.trans hu, hD.2.2.2.2.2⟩
  have hti : evtTime r i = slotStart r Q.slot := proposed_evtTime hQ.1
  have hzi : evtTime r i ≤ z := by rw [hti]; linarith
  have hil : i < r.2.events.length := (Family.tick_isCall hv hQ.1.1).1
  have hy : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf' =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hti]; linarith) hf')
  have hcut : HonestCut r (r.2.key Q.proposer) i := ⟨hil.le, fun hf' => hy
    (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ i) hil) hf')⟩
  have hCH := honestProposal_mem_honestBlocks hv hnc hQ (by omega)
  -- the proposal is not the first event: the reset's signature comes before it
  obtain ⟨j, hij⟩ : ∃ j, i = j + 1 := by
    refine ⟨i - 1, ?_⟩
    obtain ⟨-, k₀, -, -, ⟨-, hk₀, -⟩, -, hka⟩ := hD.2.2.2.1.2.1.1
    by_contra hne
    have hi0 : i = 0 := by omega
    have hle : evtTime r i ≤ evtTime r k₀ :=
      cutTime_le hv (by omega) (Nat.succ_le_of_lt hk₀)
    have hd : (0 : Int) < 4 * r.1.ΔAC := by positivity
    have h0 : 0 ≤ aR := hka ▸ evtTime_nonneg hv k₀
    have h1 := Int.lt_ediv_add_one_mul_self aR hd
    have h2 := Int.toNat_of_nonneg (Int.ediv_nonneg h0 hd.le)
    have h3 : ((aR / (4 * r.1.ΔAC)).toNat + 1 : Int) ≤ (Q.slot : Int) := by
      exact_mod_cast (show (aR / (4 * r.1.ΔAC)).toNat + 1 ≤ Q.slot by omega)
    rw [h2] at h3
    rw [hti, hka] at hle
    change 4 * r.1.ΔAC * (Q.slot : Int) ≤ aR at hle
    nlinarith
  have hseed := seedCarry_at_proposal hv hnc hD' hAdm hQ.1 hs hij hCH hcut hy hzi
  have hSrc : SourceLock r (Q.slot - ep.k) l n :=
    sourceLock_iff.mpr (Or.inr ⟨hn, v, hvn, hl, hσl⟩)
  exact slowLock_runExtends_proposal_of_ballotCarry hv hnc hQ hD' hSrc
    (by rw [← hti] at hnQ; linarith) hf (by omega) hgap hAdm hzi hnQ hseed

end Consensus.EpbsGoldilocks

end
