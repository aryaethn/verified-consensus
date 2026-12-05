module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- Each HEAD held by the recorded proposer is backed in the fixed deadline cast input.
The actual proposal read supplies a pool entry by the end of the proposal event, and the
deadline relay supplies the ballot or its signer's equivocation at the cast. -/
theorem deadline_proposer_heads_backed_of_relayAt (hv : (epbsSystem ep V).Valid r) {g : Time}
    {s i j : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hs : Q.slot = s + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC)
    (hrow : HeadRelayAt r g y j) (hg : g ≤ slotStart r s)
    {A : State (Fintype.card V)} (hCS : CastState r y j q h A) :
    ∀ v ∈ p.heads.held, A.heads.counts v := by
  have hdl : q.time = 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC := by rw [ht, hs]; rfl
  refine transport_backed_of_relayAt hv hQ.1 hs ?_ hq hh (hhs.trans hs) (ht ▸ hQ.2)
    hdl hrow hg (castState_keeps hCS).1
  have hP := proposed_read_walkInput r hs hQ.1 hp hpk
  obtain ⟨-, -, hpTime, -, -, -⟩ := proposed_read_walk r hs hQ.1 hp hpk
  have hpSlot : (Family.params (Reads.atCut r (r.2.key Q.proposer) i)).slot p.time = s + 1 :=
    hpTime ▸ slot_at_start r _ (s + 1)
  have he : r.2.events[i]? = some (.tick (r.2.key Q.proposer) (4 * r.1.ΔAC * (s + 1 : Nat))) := by
    rw [← hs]; exact hQ.1.1
  intro v hv'
  unfold WalkInput at hP
  rw [← congrArg Tally.heads (List.cons.inj hP).1] at hv'
  simp only [AC.views, hpSlot, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel, dite_true,
    ite_true] at hv'
  obtain ⟨u, hu, hvs⟩ := AC.mem_headView_held hv'
  obtain ⟨k, hk, ha, -⟩ := pool_head_admitted hv (proposalRead_heads_sub_next hv he _ hu)
  exact ⟨hvs, k, Nat.lt_succ_iff.mp hk, ha⟩

theorem deadline_proposer_heads_backed (hv : (epbsSystem ep V).Valid r) {b g : Time}
    (hrow : HeadRelayRow r b g) {s i j : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hs : Q.slot = s + 1)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) (hhs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hb : q.time ≤ b) (hg : g ≤ slotStart r s)
    {A : State (Fintype.card V)} (hCS : CastState r y j q h A) :
    ∀ v ∈ p.heads.held, A.heads.counts v := by
  obtain ⟨⟨-, -, e, he, ℓ, hℓ, -⟩, hjt, -, -⟩ := head_cast_sends hv hq hh
  obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp he
  exact deadline_proposer_heads_backed_of_relayAt hv hQ hs hp hpk hq hh hhs ht
    (headRelayAt_of_row hrow (hjt ▸ hy) ⟨idx, e, ℓ, hidx, hℓ⟩ (hjt ▸ hb)) hg hCS

end Consensus.EpbsGoldilocks

end
