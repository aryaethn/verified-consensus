module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSubset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ExtraOld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The resolution fields of earlier HEAD transport at a deadline cast, with unequal floors

The two resolution fields of `EarlierHeadTransport` between an honest proposal's proposer tally
`p` (slot `k + 1`) and an honest deadline cast `q` of that slot, on the cast's actual input `A`,
without assuming that the two frames share their tree below the slot. Each needs the target
block on the other side, which the frames' floors decide:

* `resolvedAtCast_of_floor`: a name the proposer supports has its target block in the cast frame
  (`deadline_sub_cast_of_served`), given that block above the caster's floor when that floor is in
  the proposer's tree (the target-local guard `hFloor`);
* `resolvedAtProposal_of_floor`: a name in the cast input's frozen support that the proposer holds
  has its target block in the proposer's frame, else the block is an extra old block of the
  caster, stamped no earlier than the freeze (`extraOld_late`), given that block above the
  proposer's floor when the caster's floor is not in the proposer's tree (the guard `hFloor`).

The guards are the floor conditions the existing transports need, per target: equal floors
supply both. -/

public section

namespace Consensus.EpbsGoldilocks

open Family Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The proposer tally's HEAD declaration is the read state's unbounded view** of the slot
before the proposal, over the tally's frame. -/
theorem proposer_heads_eq_read {i k : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : Proposed ep r i Q) (hk : Q.slot = k + 1) {p : Tally (Fintype.card V)}
    (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i) (hpk : p.kind = .proposer) :
    p.heads = (eraseState (proposalRead ep r i (r.2.key Q.proposer)
      (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac).headView p.frame k ⊤ := by
  have hP := proposed_read_walkInput r hk hQ hp hpk
  obtain ⟨_, _, hpTime, _, _, _⟩ := proposed_read_walk r hk hQ hp hpk
  have hpSlot : (Family.params (Reads.atCut r (r.2.key Q.proposer) i)).slot p.time = k + 1 :=
    hpTime ▸ slot_at_start r _ (k + 1)
  unfold WalkInput at hP
  rw [← congrArg Tally.heads (List.cons.inj hP).1]
  simp only [AC.views, hpSlot, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel, dite_true,
    ite_true]
  rfl

/-- **`resolvedAtCast` at an honest deadline cast with unequal floors.** Every name the proposer
supports is resolved in the cast frame at the cast input `A`, when each supported target's block
of the proposer's frame is above the caster's floor whenever that floor is in the proposer's
tree (`hFloor`). The block is then in the cast frame (`deadline_sub_cast_of_served`), `A` holds
the cast frame's blocks, and a FULL target's envelope, admitted by the proposer by its proposal,
reached the caster (`transport_envelopes`). -/
theorem resolvedAtCast_of_floor {g z b : Time} (hh : HealthyRun r g) (hnet : NetService r g z)
    (hsvc : ACServiceBefore r b) {i k : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hk : Q.slot = k + 1) (hg : max g 0 ≤ slotStart r Q.slot)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh' : q.emittedHead = some h) (hs : h.slot = Q.slot)
    (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time)
    (hz : q.time ≤ z) (hb : q.time ≤ b) (hMem : Q ∈ q.frame.tree) {A : State (Fintype.card V)}
    (hAenv : ∀ x ∈ (Reads.atCut r y j).node.ac.envelopes, x ∈ A.envelopes)
    (hAblocks : ∀ B ∈ q.frame.tree, ∃ t, (B, t) ∈ A.blocks)
    (hroot : ∀ v ∈ p.heads.support, ∀ B u, (B, u) ∈ (eraseState (proposalRead ep r i
      (r.2.key Q.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac).blocks →
      B.root = v.target.root → ∀ C ∈ p.frame.tree, C.root = v.target.root → C = B)
    (hFloor : q.frame.F ∈ p.frame.tree → ∀ v ∈ p.heads.support, ∀ X ∈ p.frame.tree,
      X.root = v.target.root → p.frame.Anc q.frame.F X) :
    ∀ v ∈ p.heads.support, A.headStamp q.frame v < ⊤ := by
  have hv := hh.1.1
  have hsub := deadline_sub_cast_of_served hh hnet hQ hk hg hp hpk hq hh' hs ht hy hz hMem
  have hhon : r.2.point.HonestAt (r.2.key Q.proposer) q.time := ht ▸ hQ.2
  have hdl : q.time = 4 * r.1.ΔAC * (k + 1 : Nat) + r.1.ΔAC := by rw [ht, hk]; rfl
  have he : r.2.events[i]? = some (.tick (r.2.key Q.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))) := by
    rw [← hk]; exact hQ.1.1
  exact resolvedAtCast_of_shared (proposer_heads_eq_read hQ.1 hk hp hpk)
    (fun v hv' X hX hXr hXs => hsub X hX hXs fun hF => hFloor hF v hv' X hX hXr) hroot hAblocks
    fun _ _ _ E _ hE => transport_envelopes hv hsvc hQ.1 hk
      (proposalRead_envelope_admitted hv he hE) hq hh' (hs.trans hk) hy hhon hdl hb hAenv

/-- **`resolvedAtProposal` at an honest deadline cast with unequal floors.** Every name in the
cast input's frozen slot-`k` support that the proposer holds is supported by the proposer, when
each such target's block of the cast frame is above the proposer's floor whenever the caster's
floor is not in the proposer's tree (`hFloor`). The block is in the proposer's frame: else it is
an extra old block of the caster, stamped no earlier than the freeze in the cast input
(`extraOld_late`), against the frozen support. The rest is `resolvedAtProposal_of_service`. -/
theorem resolvedAtProposal_of_floor {g b : Time} (hh : HealthyRun r g)
    (hsvc : ACServiceBefore r b) {i k : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hk : Q.slot = k + 1)
    (hgQ : max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot)
    (hready : ReadyRead ep r (r.2.key Q.proposer) (evtTime r i))
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh' : q.emittedHead = some h) (ht : q.time = slotStart r Q.slot + r.1.ΔAC)
    (hy : r.2.point.HonestAt y q.time) (hb : q.time ≤ b) {A : State (Fintype.card V)}
    (hW : WalkInput (Family.params (Reads.atCut r y j)) q false A)
    (hAup : ∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
      (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks)
    (hAenv' : ∀ x ∈ A.envelopes, x ∈ (Reads.atCut r y (j + 1)).node.ac.envelopes)
    (hAroot : ∀ B t, (B, t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B)
    (hPblocks : ∀ B ∈ p.frame.tree, ∃ t, (B, t) ∈ (eraseState (proposalRead ep r i
      (r.2.key Q.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac).blocks) :
    let sp := Family.params (Reads.atCut r y j)
    let F := Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (k + 1))
    (q.frame.F ∉ p.frame.tree → ∀ v ∈ (A.headView q.frame k F).support, ∀ X ∈ q.frame.tree,
      X.root = v.target.root → q.frame.Anc p.frame.F X) →
    ∀ v ∈ (A.headView q.frame k F).support, v ∈ p.heads.held → v ∈ p.heads.support := by
  intro sp F hFloor
  have hv := hh.1.1
  have hFreeze : Goldilocks.AC.freeze sp (k + 1) = 4 * r.1.ΔAC * k + 3 * r.1.ΔAC := by
    unfold Goldilocks.AC.freeze Goldilocks.AC.ACParams.ts
    rw [show ((k + 1 : Nat) : Int) - 1 = k by omega]
    rfl
  have hbi : evtTime r i ≤ b := by
    have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
    have hΔ := r.1.ΔAC_pos
    rw [hit]; rw [ht] at hb; linarith
  refine resolvedAtProposal_of_service hv hsvc hQ.1 hk hready hbi hp hq hh' hy hAenv' hAroot
    (proposer_heads_eq_read hQ.1 hk hp hpk) ?_ hPblocks hFreeze.le
  intro v hv' X hX hXr hXs
  by_contra hXp
  have hlate := (extraOld_late hh hQ hk hgQ hp hpk hq hh' ht hy X hX hXs hXp
    fun hF => hFloor hF v hv' X hX hXr).1 A hW hAup
  obtain ⟨-, ⟨B, u, hBu, hBr, hu⟩, -⟩ := headStamp_lt_iff_parts.mp (Finset.mem_filter.mp hv').2
  have hlt : A.targetStamp ⟨X.root, .pending⟩ < Goldilocks.AC.ETime.of
      (Goldilocks.AC.freeze sp (k + 1)) := by
    unfold State.targetStamp
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => by cases h))]
    exact stamp_lt_iff_entry.mpr ⟨(B, u), hBu, hBr.trans hXr.symm, hu⟩
  exact absurd hlate (not_le.mpr hlt)

end Consensus.EpbsGoldilocks

end
