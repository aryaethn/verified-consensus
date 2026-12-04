module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family

public section

/-! # Future-slot objects are ignored on receipt

`Family.ingest` ignores a HEAD or PTC ballot or a block item of a slot after the node's current
slot before marking it seen, relaying it or queueing it (`ingest_of_futureSlot`). Objects of other
kinds are never of a future slot (`not_futureSlot_of_msg`). A signed forwarding wrapper is not
marked seen (`ingest_of_forwarding`); its carried objects are processed on their own. -/

namespace Consensus.EpbsGoldilocks.Family

variable {ep : EpbsParams} {p : Model.Public}

/-- A future-slot object leaves the node unchanged. -/
theorem ingest_of_futureSlot (L : Local ep p) {o : Wire.Object p.n}
    (ds : List (Wire.Item p.n × Nat)) (h : futureSlot L o) : ingest L o ds = L := by
  classical
  unfold ingest
  by_cases hf : Wire.Forwarding o
  · exact ite_eq_left_of_eq_true _ _ (eq_true hf)
  rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
  by_cases hs : o ∈ L.seen
  · exact ite_eq_left_of_eq_true _ _ (eq_true hs)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-- A forwarding wrapper leaves the node unchanged. -/
theorem ingest_of_forwarding (L : Local ep p) {o : Wire.Object p.n}
    (ds : List (Wire.Item p.n × Nat)) (h : Wire.Forwarding o) : ingest L o ds = L := by
  classical
  unfold ingest
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-- Recording an own forwarding wrapper only notes proposals, runs the builder release and retries:
the wrapper itself is not ingested. -/
theorem recordOwn_of_forwarding (L : Local ep p) {o : Wire.Object p.n} (hw : Wire.Forwarding o)
    (ds : List (Wire.Item p.n × Nat)) :
    recordOwn L o ds =
      retry (if L.atTick then 0 else (release (noteProposals L [o] ds)).pending.length)
        (release (noteProposals L [o] ds)) := by
  unfold recordOwn
  rw [ingest_of_forwarding _ ds hw]
  obtain ⟨t, h | ⟨m, h⟩⟩ := hw <;> rw [h]

/-- An object whose message is not a forwarding body is no forwarding wrapper. -/
theorem not_forwarding_of_msg {o : Wire.Object p.n}
    (hf : ∀ t, o.msg ≠ .data (.forward t)) (hm : ∀ t m, o.msg ≠ .data (.messageForward t m)) :
    ¬ Wire.Forwarding o := by
  rintro ⟨t, h | ⟨m, h⟩⟩
  · exact hf t h
  · exact hm t m h

/-- An object that is neither a HEAD or PTC ballot nor an item is not of a future slot. -/
theorem not_futureSlot_of_msg (L : Local ep p) {o : Wire.Object p.n}
    (hh : ∀ v, o.msg ≠ .data (.ac (.head v))) (hp : ∀ v, o.msg ≠ .data (.ac (.ptc v)))
    (hi : ∀ i, o.msg ≠ .item i) : ¬ futureSlot L o := by
  rintro (⟨v, hv, -⟩ | ⟨v, hv, -⟩ | ⟨i, hv, -⟩)
  · exact hh v hv
  · exact hp v hv
  · exact hi i hv

/-- An item of the current or an earlier slot is not of a future slot. -/
theorem not_futureSlot_item (L : Local ep p) {o : Wire.Object p.n} {i : Wire.Item p.n}
    (hm : o.msg = .item i) (h : i.slot ≤ (params L).slot L.time) : ¬ futureSlot L o := by
  rintro (⟨v, hv, -⟩ | ⟨v, hv, -⟩ | ⟨j, hj, hs⟩)
  · rw [hm] at hv; cases hv
  · rw [hm] at hv; cases hv
  · rw [hm] at hj; cases hj; exact absurd h (Nat.not_le.2 hs)

/-- A HEAD ballot of the current or an earlier slot is not of a future slot. -/
theorem not_futureSlot_head (L : Local ep p) {o : Wire.Object p.n} {v : HeadVote p.n}
    (hm : o.msg = .data (.ac (.head v))) (h : v.slot ≤ (params L).slot L.time) :
    ¬ futureSlot L o := by
  rintro (⟨w, hw, hs⟩ | ⟨w, hw, -⟩ | ⟨j, hj, -⟩)
  · rw [hm] at hw; cases hw; exact absurd h (Nat.not_le.2 hs)
  · rw [hm] at hw; cases hw
  · rw [hm] at hj; cases hj

/-- A PTC ballot of the current or an earlier slot is not of a future slot. -/
theorem not_futureSlot_ptc (L : Local ep p) {o : Wire.Object p.n} {v : PtcVote p.n}
    (hm : o.msg = .data (.ac (.ptc v))) (h : v.slot ≤ (params L).slot L.time) :
    ¬ futureSlot L o := by
  rintro (⟨w, hw, -⟩ | ⟨w, hw, hs⟩ | ⟨j, hj, -⟩)
  · rw [hm] at hw; cases hw
  · rw [hm] at hw; cases hw; exact absurd h (Nat.not_le.2 hs)
  · rw [hm] at hj; cases hj

end Consensus.EpbsGoldilocks.Family

end
