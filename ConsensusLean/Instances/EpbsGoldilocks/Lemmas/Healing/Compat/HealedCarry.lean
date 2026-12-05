module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarryLater
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The supplier of `CarriedOn`: honest supporters and reset sources

`CarriedOn` (HealedSources) asks three things of a confirmation output `x` of slot `m` by a
reader honest at its event in `(b, z]`. This file proves two of them under `DrainedAt`, for a base
with `max g 0 + 10Δ ≤ b`, and assembles `CarriedOn` from the third (the carry to later-slot
honest ballots, `LaterCarry`).

* **Clause 0, an honest supporter** (`confirmation_honestSupporter`): a regular confirmation
  counts a horizon-honest signer (`slowCarry_regularSupporter`), an optimistic three-quarter
  quorum contains one (`optimistic_supporter_emitted`); the supporter's ballot, cast by the
  event, is above `x`. Stock: the counted supporter of a confirmation,
  Goldilocks/Lemmas/Growing/AC/Transfer.lean:154-158.
* **Clause 2, reset sources of slot at most `m`** (`confirmation_resetSource_comparable`): an
  earlier source is below every later honest ballot with its status (`resetSource_below_ballot`:
  `ballotAbove_of_boundedHighSource` and R's status carry), so below `x`'s supporter; a source of
  slot `m` lies below its writing read, a read of slot `m` comparable with `x`'s
  (`sameSlotReads_comparable`). Stock compares authenticated record sources the same way,
  Goldilocks/Lemmas/Growing/Obligations/Healthy/CurrentSources.lean:126-150.

The base `max g 0 + 10Δ ≤ b` makes every confirmation after it of a slot `m ≥ 1` with
`g ≤ ts(m-1)`, where the honest committee of slot `m` casts (`slowCarry_regularSupporter`). The
healed read point's `d = evtTime i + 6Δ` satisfies it (`max g 0 + 4Δ ≤ evtTime i`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

set_option backward.isDefEq.respectTransparency false in
/-- **Clause 0: a confirmation after the base has an honest supporter of its slot**, cast by the
event, with a target above the output. -/
theorem confirmation_honestSupporter (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    {g aR z b : Time} {u : Nat} (hD : DrainedAt ep r g aR u z)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) {v : V} {e p m : Nat} {x : Node}
    (hx : ConfirmedEventAt r v e p x m) (hbe : b < evtTime r e) (hez : evtTime r e ≤ z)
    (hon : r.2.point.HonestAt v (evtTime r e)) :
    ∃ c j, EmittedAt r c j ∧ c.slot = m ∧ r.2.cutTime (j + 1) ≤ evtTime r e ∧
      RunExtends r x c.target := by
  have hΔ := r.1.ΔAC_pos
  have hg0 := le_max_left g 0
  have h00 := le_max_right g 0
  obtain ⟨hi, q, hq, hqm, hc⟩ := hx.read hv
  have T := tallyRead_timing hv hi hq
  rw [hqm] at T
  have hcut : ∀ {j}, j ≤ e → r.2.cutTime (j + 1) ≤ evtTime r e := fun hj =>
    cutTime_le hv (by omega) (Nat.succ_le_of_lt hi)
  rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
  · obtain ⟨ht, -⟩ := T.1 hk
    have hm1 : 1 ≤ m := by
      by_contra! h
      have : m = 0 := by omega
      subst this
      push_cast at ht
      linarith
    have hg : g ≤ 4 * r.1.ΔAC * (m - 1 : Nat) := by
      rw [Nat.cast_sub hm1]
      push_cast
      linarith
    obtain ⟨a, -, j, hji, hjE, has, -, hax⟩ :=
      slowCarry_regularSupporter hv hD (regularRead_of_confirms hi hon hq hk hqm hc) hez hm1 hg
    exact ⟨a, j, hjE, has, hcut hji, runExtends_of_tally hv hi hon hq hax⟩
  · obtain ⟨hl, ht⟩ := T.2 hk
    have hg : g ≤ 4 * r.1.ΔAC * m := by linarith
    have hH : 4 * r.1.ΔAC * m ≤ r.2.horizon := hl.trans (hez.trans hD.2.2.2.2.2)
    have hF := committeeHonestHalf_iff.mp (committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hg) m
      le_rfl hH
    rw [← hqm] at hF
    obtain ⟨hX, hXs⟩ := optimistic_quorum hk hc
    obtain ⟨a, j, hji, hjE, has, hxa, -, -⟩ := optimistic_supporter_emitted hv hi hon hq hk
      (hez.trans hD.2.2.2.2.2) hF hX hXs
    exact ⟨a, j, hjE, has.trans hqm, hcut hji, hxa⟩

set_option backward.isDefEq.respectTransparency false in
/-- **A reset source is below every later honest ballot by `z`, with its status**: above its beacon
(`ballotAbove_of_boundedHighSource`), at its FULL or EMPTY status by R's status carry
(`statusCarry_all`, `statusCarryStep_of_drained_resetHigh`), at PENDING since the honest blocks
bind their parents (`runExtends_pending_of_anc`). -/
theorem resetSource_below_ballot (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    {l : Lock} {n : Nat} (hl : ResetSources r g z l n) {c : HeadVote (Fintype.card V)} {j : Nat}
    (hc : EmittedAt r c j) (hjz : r.2.cutTime (j + 1) ≤ z) (hlt : l.slot < c.slot) :
    RunExtends r l.target c.target := by
  have hl' := resetSources_iff.mp hl
  have hab := ballotAbove_of_boundedHighSource hv hnc hD l n hl' hl'.2.2 c j hc hjz hlt
  by_cases hp : l.target.status = .pending
  · obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hab
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT c.target.status
    rwa [hRr, hTr, ← hp] at h
  · exact statusCarry_all (statusCarryStep_of_drained_resetHigh hv hnc hD hAdm) l n hl' hp c j hc
      hjz hlt hab

set_option backward.isDefEq.respectTransparency false in
/-- **Clause 2: a confirmation after the base is comparable with every reset source of slot at
most its own.** An earlier source is below the confirmation's honest supporter
(`confirmation_honestSupporter`, `resetSource_below_ballot`); a source of the same slot is below
the confirmation of its writing read (`sourceLock_writer`), comparable with the confirmation
(`sameSlotReads_comparable`). -/
theorem confirmation_resetSource_comparable (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) {v : V} {e p m : Nat} {x : Node}
    (hx : ConfirmedEventAt r v e p x m) (hbe : b < evtTime r e) (hez : evtTime r e ≤ z)
    (hon : r.2.point.HonestAt v (evtTime r e)) {l : Lock} {n : Nat}
    (hl : ResetSources r g z l n) (hlm : l.slot ≤ m) : NodesComparable r l.target x := by
  rcases hlm.lt_or_eq with hlt | heq
  · obtain ⟨c, j, hc, hcs, hje, hxc⟩ := confirmation_honestSupporter hv hD hb hx hbe hez hon
    exact nodesComparable_of_common hv hnc
      (resetSource_below_ballot hv hnc hD hAdm hl hc (hje.trans hez) (hcs ▸ hlt)) hxc
  · have hl' := resetSources_iff.mp hl
    obtain ⟨v', j', q', x', hw, -⟩ := sourceLock_writer hv (highSourceLock_iff.mp hl'.1).1
    obtain ⟨hjn, hj', hon', hq', hqs', -, hc', hlx'⟩ := writtenBy_iff.mp hw
    obtain ⟨hi, q, hq, hqm, hc⟩ := hx.read hv
    have hg : g ≤ 4 * r.1.ΔAC * m :=
      hx.gst_le hv (by linarith [le_max_left g 0, r.1.ΔAC_pos]) hbe
    have hj'z : evtTime r j' ≤ z :=
      (cutTime_le hv (Nat.succ_le_of_lt hjn) hl'.2.1).trans hl'.2.2
    rcases nodesComparable_iff.mp (sameSlotReads_comparable hv hnc hD hg hj' hon' hq'
        (hqs'.trans heq) hc' hj'z hi hon hq hqm hc hez) with h | h
    · exact nodesComparable_iff.mpr (Or.inl (runExtends_trans hlx' h))
    · exact nodesComparable_of_common hv hnc hlx' h

/-- **Clause 1, the remaining input: confirmations after the base are below later-slot honest
ballots by `z`**, under the premise `P`. -/
def LaterCarry (r : (epbsSystem ep V).Run) (b z : Time) (P : Node → Nat → Prop) : Prop :=
  ∀ v e p x m, ConfirmedEventAt r v e p x m → b < evtTime r e → evtTime r e ≤ z →
    r.2.point.HonestAt v (evtTime r e) → P x m →
    ∀ c j, EmittedAt r c j → m < c.slot → r.2.cutTime (j + 1) ≤ z → RunExtends r x c.target

theorem laterCarry_iff {b z : Time} {P : Node → Nat → Prop} : LaterCarry r b z P ↔
    ∀ v e p x m, ConfirmedEventAt r v e p x m → b < evtTime r e → evtTime r e ≤ z →
      r.2.point.HonestAt v (evtTime r e) → P x m →
      ∀ c j, EmittedAt r c j → m < c.slot → r.2.cutTime (j + 1) ≤ z →
        RunExtends r x c.target := Iff.rfl

/-- **`CarriedOn` from the carry clause** (`LaterCarry`), with clauses 0 and 2 proved
(`confirmation_honestSupporter`, `confirmation_resetSource_comparable`). Taking `lo := b` and
`hi := z` gives both of the read point's windows (`CarriedOn.append`'s inputs are restrictions
of it). -/
theorem carriedOn_of_laterCarry (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) {P : Node → Nat → Prop} (hL : LaterCarry r b z P) :
    CarriedOn r g z b z P :=
  carriedOn_iff.mpr fun v e p x m hx hbe hez hon hP =>
    ⟨confirmation_honestSupporter hv hD hb hx hbe hez hon,
      hL v e p x m hx hbe hez hon hP,
      fun _ _ hl hlm => confirmation_resetSource_comparable hv hnc hD hAdm hb hx hbe hez hon hl hlm⟩

end Consensus.EpbsGoldilocks

end
