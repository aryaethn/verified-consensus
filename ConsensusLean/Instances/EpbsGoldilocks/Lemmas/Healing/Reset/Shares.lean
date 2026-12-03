module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
import ConsensusLean.Lemmas.Model.Laws

public section

/-! # The FG share boundary at the reset -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {g : Time}

/-- A member of the finite honest snapshot is bounded by the snapshot height. -/
theorem hmax_at_resetCut_le_resetHeight {y : V} (hy : r.2.point.HonestAt y (resetCut r g)) :
    (Reads.atCut r y (((epbsSystem ep V).trace r).endCut (resetCut r g))).node.fg.hmax ≤
      resetHeight r g := by
  unfold resetHeight
  apply le_csSup
  · let i := ((epbsSystem ep V).trace r).endCut (resetCut r g)
    refine (Set.finite_range fun v : V => (Reads.atCut r v i).node.fg.hmax).bddAbove.mono ?_
    rintro _ ⟨v, _, rfl⟩
    exact ⟨v, rfl⟩
  · exact ⟨y, hy, rfl⟩

/-- A high signature produces an exact-height reset candidate no later than its own event.
The crossing hypothesis is the FG provenance obligation for a signature strictly above `H+1`. -/
theorem height_one_sign_of_high
    (hcross : ∀ y i att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) →
      SignAt r y i att → resetHeight r g + 1 < att.h → ∃ v j row,
        r.2.point.HonestAt v (max (resetCut r g) (evtTime r j)) ∧ SignAt r v j row ∧
        row.h = resetHeight r g + 1 ∧ evtTime r j ≤ evtTime r i)
    {y i att} (hy : r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)))
    (hs : SignAt r y i att) (hh : resetHeight r g < att.h) :
    ∃ v j row, r.2.point.HonestAt v (max (resetCut r g) (evtTime r j)) ∧ SignAt r v j row ∧
      row.h = resetHeight r g + 1 ∧ evtTime r j ≤ evtTime r i := by
  by_cases he : att.h = resetHeight r g + 1
  · exact ⟨y, i, att, hy, hs, he, le_rfl⟩
  · exact hcross y i att hy hs (by omega)

/-- Before the reset, a share by a signer honest at the snapshot and signing has height at
most the snapshot height. A strictly higher share needs no justification at its own height:
its chain already crossed `H+1`, and the crossing supplies an earlier share of that height. -/
theorem signed_height_le_before_reset {a : Time} (hr : IsReset r g a)
    (hcross : ∀ y i att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) →
      SignAt r y i att → resetHeight r g + 1 < att.h → ∃ v j row,
        r.2.point.HonestAt v (max (resetCut r g) (evtTime r j)) ∧ SignAt r v j row ∧
        row.h = resetHeight r g + 1 ∧ evtTime r j ≤ evtTime r i)
    {y i att} (hy : r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)))
    (hs : SignAt r y i att) (ht : evtTime r i < a) : att.h ≤ resetHeight r g := by
  by_contra! hh
  obtain ⟨v, j, row, hv, hj, he, hjt⟩ := height_one_sign_of_high hcross hy hs hh
  exact (not_le_of_gt (hjt.trans_lt ht)) (hr.2 v j row hv hj he)

/-- Take the first event with a height-`H+1` signature, including when several signatures
share its timestamp. The valid event trace turns minimal event index into minimal time. -/
theorem exists_reset_le_of_height_one_sign (hv : (epbsSystem ep V).Valid r) {T : Time}
    (hex : ∃ y i att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) ∧
      SignAt r y i att ∧ att.h = resetHeight r g + 1 ∧ evtTime r i ≤ T) :
    ∃ a, IsReset r g a ∧ a ≤ T := by
  classical
  let P (i : Nat) := ∃ y att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) ∧
    SignAt r y i att ∧ att.h = resetHeight r g + 1
  obtain ⟨y, i, att, hy, hs, hh, ht⟩ := hex
  have hP : P i := ⟨y, att, hy, hs, hh⟩
  have hex' : ∃ j, P j := ⟨i, hP⟩
  have time_le {j k : Nat} {v row} (hjk : j ≤ k) (h : SignAt r v k row) :
      evtTime r j ≤ evtTime r k := by
    obtain ⟨_, hk, _⟩ := h
    have hcut : k + 1 ≤ r.2.events.length := hk
    exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
      (j + 1) (k + 1) (Nat.succ_le_succ hjk) hcut
  obtain ⟨w, row, hw, hsign, hheight⟩ := Nat.find_spec hex'
  refine ⟨evtTime r (Nat.find hex'), ⟨⟨w, Nat.find hex', row, hw, hsign, hheight, rfl⟩, ?_⟩,
    (time_le (Nat.find_min' hex' hP) hs).trans ht⟩
  intro v j row hv hj hh
  exact time_le (Nat.find_min' hex' (show P j from ⟨v, row, hv, hj, hh⟩)) hj

/-- Separate the reset search from its protocol-specific height facts: a bounded high
signature, crossing provenance, and the snapshot ceiling produce a bounded reset strictly
after the snapshot, even if its earliest event shares a timestamp with other signatures. -/
theorem exists_after_snapshot_reset_of_high (hv : (epbsSystem ep V).Valid r) {T : Time}
    (hceiling : ∀ y i att, r.2.point.HonestAt y (resetCut r g) → SignAt r y i att →
      evtTime r i ≤ resetCut r g → att.h ≤ resetHeight r g)
    (hcross : ∀ y i att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) →
      SignAt r y i att → resetHeight r g + 1 < att.h → ∃ v j row,
        r.2.point.HonestAt v (max (resetCut r g) (evtTime r j)) ∧ SignAt r v j row ∧
        row.h = resetHeight r g + 1 ∧ evtTime r j ≤ evtTime r i)
    (hex : ∃ y i att, r.2.point.HonestAt y (max (resetCut r g) (evtTime r i)) ∧
      SignAt r y i att ∧ resetHeight r g < att.h ∧ evtTime r i ≤ T) :
    ∃ a, IsReset r g a ∧ resetCut r g < a ∧ a ≤ T := by
  obtain ⟨y, i, att, hy, hs, hh, ht⟩ := hex
  obtain ⟨v, j, row, hvj, hj, he, hjt⟩ := height_one_sign_of_high hcross hy hs hh
  obtain ⟨a, ha, hab⟩ := exists_reset_le_of_height_one_sign hv
    ⟨v, j, row, hvj, hj, he, hjt.trans ht⟩
  refine ⟨a, ha, ?_, hab⟩
  by_contra! hle
  obtain ⟨w, k, row', hw, hk, hh', hka⟩ := ha.1
  have ht' := hka.le.trans hle
  have := hceiling w k row' ((max_eq_left ht') ▸ hw) hk ht'
  omega

end Consensus.EpbsGoldilocks

end
