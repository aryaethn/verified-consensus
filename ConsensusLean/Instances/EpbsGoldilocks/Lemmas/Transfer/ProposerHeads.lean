module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

open Model

/-- Admission synchrony at the proposal uses its full previous-slot HEAD view, not a
view frozen at `ts(s) + 3Δ`. A receipt just before the freeze can still relay by slot start. -/
theorem admissionSync_of_headRelayAt {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g : Time} {s i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : Proposed ep r i Q) (hs : Q.slot = s + 1)
    (hrow : HeadRelayAt r g (r.2.key Q.proposer) i) (hg : g ≤ slotStart r s)
    (hrs : ∀ l ≤ i, RestartAt r (r.2.key Q.proposer) l → evtTime r l ≤ slotStart r s)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) : AdmissionSync ep r s State.heads p.heads := by
  let y := r.2.key Q.proposer
  let t := slotStart r (s + 1)
  let P := eraseState (proposalRead ep r i y t).node.ac
  have hit : evtTime r i = t := by
    have he := (show r.2.events[i]? = some (.tick y (slotStart r Q.slot)) from hQ.1)
    rw [hs] at he
    exact Family.evtTime_of he
  have hΔ := r.1.ΔAC_pos
  have h0 : 0 ≤ t := by dsimp [t, slotStart]; positivity
  have ht : t = slotStart r s + 4 * r.1.ΔAC := by
    simp only [t, slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hil := (List.getElem?_eq_some_iff.mp hQ.1).1
  obtain ⟨_, _, hpTime, _, _, _⟩ := proposed_read_walk r hs hQ hp hpk
  have hP := proposed_read_walkInput r hs hQ hp hpk
  unfold WalkInput at hP
  have hViews := congrArg Tally.heads (List.cons.inj hP).1
  change AC.views (Family.params (Reads.atCut r y i)) P p.frame p.time true = p.heads at hViews
  have hpSlot : (Family.params (Reads.atCut r y i)).slot p.time = s + 1 :=
    hpTime ▸ slot_at_start r _ (s + 1)
  unfold AdmissionSync
  rw [← hViews]
  simp only [AC.views, hpSlot, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel, dite_true,
    ite_true]
  intro x j hj a u ha has hu hx
  obtain ⟨l, hl, hsend, hlu⟩ := pool_head_admitted hv ha
  have hln : l < r.2.events.length := hl.trans_le hj
  have hl0 : 0 ≤ evtTime r l := (Family.evtTime_of (List.getElem?_eq_getElem hln)).symm ▸
    (hv.in_horizon _ (List.getElem_mem hln)).1
  have hT : max (max (evtTime r l) g) (4 * r.1.ΔAC * a.slot) + r.1.ΔAC ≤ t := by
    rw [hlu, has, ht]
    have hMax : max (max u g) (slotStart r s) ≤ slotStart r s + 3 * r.1.ΔAC :=
      max_le (max_le hu.le (by linarith only [hg, hΔ])) (by linarith only [hΔ])
    change max (max u g) (slotStart r s) + r.1.ΔAC ≤ _
    linarith only [hMax]
  have held (v : HeadVote (Fintype.card V)) (hvs : v.slot = s) {w : Time}
      (hw : (v, w) ∈ (Reads.atCut r y i).node.ac.heads) :
      v ∈ (P.headView p.frame s ⊤).held :=
    mem_headView_top_held (proposalRead_heads y i h0 _ hw) hvs
  have hrs' : ∀ j ≤ i, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot := by
    simpa only [has, slotStart] using hrs
  have hdk := Family.deadline_le (r := r) (y := y) (k := i) (τ := max (evtTime r l) g)
    (δ := r.1.ΔAC) hrs'
  obtain h | h := head_held_of_relayAt hv hT
    (by rw [ht, has]; unfold slotStart; linarith only [hΔ])
    (hrow.relay (hlu.symm ▸ hx) hsend hl0 (hdk.trans (hT.trans hit.ge))) hil hit.ge hrs'
  · obtain ⟨w, -, hw⟩ := h
    exact Or.inl (held a has hw)
  · obtain ⟨c, d, hcd, -, -, hc, hd, hcs, hds, ⟨_, -, hmc⟩, _, -, hmd⟩ := h
    exact Or.inr ⟨c, held c (hcs.trans has) hmc, d, held d (hds.trans has) hmd, hcd,
      hcs.trans has, hds.trans has, hc, hd⟩

theorem admissionSync_of_headRelayRow {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {b g : Time} (hrow : HeadRelayRow r b g) {s i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : Proposed ep r i Q) (hs : Q.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i))
    (hb : evtTime r i ≤ b) (hg : g ≤ slotStart r s)
    (hrs : ∀ l ≤ i, RestartAt r (r.2.key Q.proposer) l → evtTime r l ≤ slotStart r s)
    {p : Tally (Fintype.card V)} (hp : p ∈ Reads.talliesAt r (r.2.key Q.proposer) i)
    (hpk : p.kind = .proposer) : AdmissionSync ep r s State.heads p.heads := by
  obtain ⟨idx, e, he, hpe⟩ := (mem_talliesAt_iff hv).mp hp
  obtain ⟨ℓ, hℓ⟩ := tallyDelta_ac he hpe
  exact admissionSync_of_headRelayAt hv hQ hs (headRelayAt_of_row hrow hy ⟨idx, e, ℓ, he, hℓ⟩ hb)
    hg hrs hp hpk

end Consensus.EpbsGoldilocks
