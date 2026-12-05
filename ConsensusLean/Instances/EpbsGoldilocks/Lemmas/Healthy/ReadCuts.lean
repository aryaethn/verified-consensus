module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Lemmas.Model.Laws

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

/-- The clock of the proposing event is the slot start, not the clock of the cut
before it. -/
theorem Proposed.evtTime_eq_slotStart {i : Nat} {B : Beacon (Fintype.card V)}
    (h : Proposed ep r i B) : evtTime r i = slotStart r B.slot := by
  have he : r.2.events[i]? = some (.tick (r.2.key B.proposer) (slotStart r B.slot)) := h.1
  simp [evtTime, Model.Run.cutTime, he, Model.Event.time]

/-- A ready validator on a valid run ticks at the query time, even at the horizon.
Consequently the last cut through that time has that exact stamp and is ready. -/
theorem ReadyRead.readyCut_endCut (hv : (epbsSystem ep V).Valid r)
    {y : V} {t : Time} (h : ReadyRead ep r y t) :
    let j := ((epbsSystem ep V).trace r).endCut t
    r.2.cutTime j = t ∧ ReadyCut r y j := by
  have hv : r.2.ExecutionValid := hv
  let j := ((epbsSystem ep V).trace r).endCut t
  have hawake := h.2.2.2 t (max_le h.1 (by
    have hc : 0 ≤ (epbsSystem ep V).cDur (epbsContract ep) r :=
      mul_nonneg (Int.natCast_nonneg _) r.1.ΔAC_pos.le
    exact (sub_le_self _ zero_le_one).trans (sub_le_self _ hc))) le_rfl
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem (hv.tick_total y t h.1 h.2.1 h.2.2.1 hawake)
  have htick : r.2.cutTime (i + 1) = t := by
    simp [Model.Run.cutTime, List.getElem?_eq_getElem hi, he, Model.Event.time]
  have hij : i + 1 ≤ j := Nat.le_findGreatest (Nat.succ_le_of_lt hi) htick.le
  have hj : j ≤ r.2.events.length := Nat.findGreatest_le _
  have hle : r.2.cutTime j ≤ t := Nat.findGreatest_spec (P := fun i => r.2.cutTime i ≤ t)
    (Nat.succ_le_of_lt hi) htick.le
  have htime : ∀ a b, a ≤ b → b ≤ r.2.events.length → r.2.cutTime a ≤ r.2.cutTime b :=
    ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hstamp := le_antisymm hle (htick ▸ htime (i + 1) j hij hj)
  exact ⟨hstamp, hj, hstamp.symm ▸ h.2.2⟩

/-- All events stamped at or before `t` precede the end-of-time read. This includes
the regular confirmation at exactly the six-delay deadline. -/
theorem event_lt_endCut {i : Nat} {t : Time} (hi : i < r.2.events.length)
    (ht : evtTime r i ≤ t) : i < ((epbsSystem ep V).trace r).endCut t := by
  exact lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_findGreatest (Nat.succ_le_of_lt hi) ht)

/-- At the regular confirmation time, the native AC tick writes the previous batch's
locks and record. The simultaneous PTC vote cannot overwrite either. -/
theorem AC.tick_regular_read_fields {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} (self : Fin sp.n)
    (hjoin : joined sp A t) (hslot : sp.slot t = s + 1)
    (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ) :
    (tick sp A Φ t self).1.locks = (regular sp A Φ t s).locks ∧
      (tick sp A Φ t self).1.latestConfirmed = (regular sp A Φ t s).latestConfirmed := by
  classical
  have hhead : t ≠ sp.ts (sp.slot t) + sp.Δ := by
    have hΔ : 0 < sp.Δ := sp.toParams.hΔ
    intro he
    have he' : sp.Δ + sp.Δ = sp.Δ := by
      simpa only [two_mul] using add_left_cancel (ht.symm.trans he)
    exact (ne_of_gt (lt_add_of_pos_right _ hΔ)) he'
  unfold tick
  rw [ite_eq_right (not_not_intro hjoin), ite_eq_right hhead, ite_eq_left ht, hslot]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  split <;> exact ⟨rfl, rfl⟩

end Consensus.EpbsGoldilocks

end
