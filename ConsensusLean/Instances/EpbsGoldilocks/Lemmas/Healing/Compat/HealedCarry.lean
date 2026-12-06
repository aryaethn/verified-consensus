module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedSameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SlowCarryLater
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusFirst
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusParts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCoverLater
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastViewCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusReadinessRun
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
    ∃ c j, j ≤ e ∧ EmittedAt r c j ∧ c.slot = m ∧ r.2.cutTime (j + 1) ≤ evtTime r e ∧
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
    exact ⟨a, j, hji, hjE, has, hcut hji, runExtends_of_tally hv hi hon hq hax⟩
  · obtain ⟨hl, ht⟩ := T.2 hk
    have hg : g ≤ 4 * r.1.ΔAC * m := by linarith
    have hH : 4 * r.1.ΔAC * m ≤ r.2.horizon := hl.trans (hez.trans hD.2.2.2.2.2)
    have hF := committeeHonestHalf_iff.mp (committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hg) m
      le_rfl hH
    rw [← hqm] at hF
    obtain ⟨hX, hXs⟩ := optimistic_quorum hk hc
    obtain ⟨a, j, hji, hjE, has, hxa, -, -⟩ := optimistic_supporter_emitted hv hi hon hq hk
      (hez.trans hD.2.2.2.2.2) hF hX hXs
    exact ⟨a, j, hji, hjE, has.trans hqm, hcut hji, hxa⟩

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
  · obtain ⟨c, j, -, hc, hcs, hje, hxc⟩ := confirmation_honestSupporter hv hD hb hx hbe hez hon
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
    ⟨let ⟨c, j, _, h⟩ := confirmation_honestSupporter hv hD hb hx hbe hez hon; ⟨c, j, h⟩,
      hL v e p x m hx hbe hez hon hP,
      fun _ _ hl hlm => nodesComparable_effTarget hv hnc (hl.root hv)
        (confirmation_resetSource_comparable hv hnc hD hAdm hb hx hbe hez hon hl hlm)⟩

/-! ### Clause 1 through the joint induction

A confirmation event is a pseudo-lock (`ConfLock`): its output at its slot, held from the cut after
the event. The joint induction (`ballotAbove_of_joint_sources`, Joint.lean) carries any family
with a counted honest ballot of its slot (clause 0), same-slot comparability
(`sameSlotConfirmationsComparable_of_drained`), and the induction step `LockCarryCore`; the status
then follows from the status step `StatusCarryStep` (`statusCarry_all`). Stock's latest-result
induction takes its step inputs the same way (`late_result_prefix_votes_before_at`,
Goldilocks/Lemmas/Growing/Healing/Kernel/ResultPrefix.lean:55-75: the domain input `hdomain`, P2,
and the stored-lock input `hstored`, P1). -/

/-- **Confirmation events as pseudo-locks**: the output `l.target` of a confirmation of slot
`l.slot`, by a node honest at its event `e` in `(b, z]`, with `P`, held from cut `n = e + 1`. -/
def ConfLock (r : (epbsSystem ep V).Run) (b z : Time) (P : Node → Nat → Prop) (l : Lock)
    (n : Nat) : Prop :=
  ∃ v e p, n = e + 1 ∧ ConfirmedEventAt r v e p l.target l.slot ∧ b < evtTime r e ∧
    evtTime r e ≤ z ∧ r.2.point.HonestAt v (evtTime r e) ∧ P l.target l.slot

theorem confLock_iff {b z : Time} {P : Node → Nat → Prop} {l : Lock} {n : Nat} :
    ConfLock r b z P l n ↔ ∃ v e p, n = e + 1 ∧ ConfirmedEventAt r v e p l.target l.slot ∧
      b < evtTime r e ∧ evtTime r e ≤ z ∧ r.2.point.HonestAt v (evtTime r e) ∧
        P l.target l.slot := Iff.rfl

/-- An emitted ballot's target root is an honest block. -/
private theorem emitted_target_honest (hv : (epbsSystem ep V).Valid r)
    {c : HeadVote (Fintype.card V)} {j : Nat} (hc : EmittedAt r c j) :
    ∃ T ∈ HonestBlocks r, T.root = c.target.root := by
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp hc
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  exact ⟨T, store_subset_honestBlocks hv (emittedAt_lt_length hv hc) (hcut ▸ hqh) hT, hTr⟩

/-- A node below an emitted ballot's target, at the beacon level. -/
private theorem ballotAbove_of_runExtends (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {c : HeadVote (Fintype.card V)} {j : Nat}
    (hc : EmittedAt r c j) {x : Node} (h : RunExtends r x c.target) :
    (∃ X ∈ HonestBlocks r, X.root = x.root) ∧ BallotAbove r x.root c := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp h
  obtain ⟨X, hX, hXr⟩ := root_of_extends_left (Φ := ⟨HonestBlocks r, B0, ∅⟩)
    (emitted_target_honest hv hc) hE
  have hxe : x = ⟨X.root, x.status⟩ := by
    cases x; simp only [Node.mk.injEq, and_true]; exact hXr.symm
  rw [hxe] at hE
  obtain ⟨Y, hY, hYr, hXY⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hX hE
  exact ⟨⟨X, hX, hXr⟩, ballotAbove_iff.mpr ⟨X, hX, hXr, Y, hY, hYr, hXY⟩⟩

/-- **Clause 1 from the joint induction, without a drain.** For the confirmation pseudo-locks,
`LaterCarry` follows from the joint induction's inputs (`ballotAbove_of_joint_sources`: the relays,
the line sampling, the counted ballot, the GST floor, same-slot comparability and the carry step)
and the status step (`statusCarry_all`); a PENDING output by its beacon
(`runExtends_pending_of_anc`).
The frame-window carry consumes this form. -/
theorem laterCarry_of_carry (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g z b : Time} {P : Node → Nat → Prop} (hRH : HeadRelay r g z) (hRR : ResolvedRelay r g z)
    (hLS : LockLineSampled r g z (ConfLock r b z P)) (hC : CountedBefore r (ConfLock r b z P))
    (hQg : ∀ l n, ConfLock r b z P l n → g ≤ 4 * r.1.ΔAC * l.slot)
    (hS : SameSlotComparable r (ConfLock r b z P) z)
    (hK : LockCarryCore r z (ConfLock r b z P)) (hSt : StatusCarryStep r (ConfLock r b z P) z) :
    LaterCarry r b z P := by
  have hBA := ballotAbove_of_joint_sources hv hnc hRH hC hQg hS hRR hLS hK
  refine laterCarry_iff.mpr fun v e p x m hx hbe hez hon hP c j hc hm hjz => ?_
  let l : Lock := ⟨x, m, true, 0⟩
  have hl : ConfLock r b z P l (e + 1) := ⟨v, e, p, rfl, hx, hbe, hez, hon, hP⟩
  have hab := hBA l (e + 1) hl c j hc hjz hm
  by_cases hp : x.status = .pending
  · obtain ⟨R, hR, hRr, T, -, hTr, hRT⟩ := ballotAbove_iff.mp hab
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT c.target.status
    have hx' : x = ⟨x.root, .pending⟩ := by cases x; simp_all
    rw [hx']
    rwa [hRr, hTr] at h
  · exact statusCarry_all hSt l (e + 1) hl hp c j hc hjz hm hab

/-- The joint induction's family inputs for the confirmation pseudo-locks in a drained run: the
counted ballot (clause 0), the GST floor (`ConfirmedEventAt.gst_le`), same-slot comparability
(`sameSlotConfirmationsComparable_of_drained`). -/
private theorem confLock_jointInputs (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (P : Node → Nat → Prop) :
    CountedBefore r (ConfLock r b z P) ∧
      (∀ l n, ConfLock r b z P l n → g ≤ 4 * r.1.ΔAC * l.slot) ∧
      SameSlotComparable r (ConfLock r b z P) z := by
  have hb6 : g + 6 * r.1.ΔAC ≤ b := by linarith [le_max_left g 0, r.1.ΔAC_pos]
  have sup : ∀ {l n}, ConfLock r b z P l n → ∃ c j, j < n ∧ EmittedAt r c j ∧ c.slot = l.slot ∧
      (∃ X ∈ HonestBlocks r, X.root = l.target.root) ∧ BallotAbove r l.target.root c := by
    intro l n hl
    obtain ⟨v, e, p, rfl, hx, hbe, hez, hon, -⟩ := hl
    obtain ⟨c, j, hje, hc, hcs, -, hxc⟩ := confirmation_honestSupporter hv hD hb hx hbe hez hon
    exact ⟨c, j, by omega, hc, hcs, ballotAbove_of_runExtends hv hnc hc hxc⟩
  refine ⟨countedBefore_iff.mpr fun l n hl =>
    let ⟨c, j, hjn, hc, hcs, _, hab⟩ := sup hl
    ⟨c, j, hjn, hc, hcs, hab⟩, fun l n hl => ?_, ?_⟩
  · obtain ⟨v, e, p, -, hx, hbe, -⟩ := hl
    exact hx.gst_le hv hb6 hbe
  · refine sameSlotComparable_iff.mpr fun l₁ n₁ l₂ n₂ h₁ h₂ hs _ => ?_
    obtain ⟨-, -, -, -, -, hr₁, -⟩ := sup h₁
    obtain ⟨-, -, -, -, -, hr₂, -⟩ := sup h₂
    obtain ⟨v₁, e₁, p₁, -, hx₁, hb₁, hz₁, hon₁, hP₁⟩ := h₁
    obtain ⟨v₂, e₂, p₂, -, hx₂, hb₂, hz₂, hon₂, hP₂⟩ := h₂
    rw [hs] at hx₁ hP₁
    exact rootsComparable_of_nodesComparable hv hnc hr₁ hr₂
      (sameSlotConfirmationsComparable_iff.mp (sameSlotConfirmationsComparable_of_drained hv hnc
        hD hb6 P) v₁ e₁ p₁ l₁.target v₂ e₂ p₂ l₂.target l₂.slot hx₁ hx₂ hb₁ hz₁ hon₁ hP₁ hb₂ hz₂
        hon₂ hP₂)

/-- **Clause 1 in a drained run, from the two step inputs** (`laterCarry_of_carry`): the relays and
line sampling from `DrainedAt`, the family inputs by `confLock_jointInputs`. -/
theorem laterCarry_of_steps (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) (hb : max g 0 + 10 * r.1.ΔAC ≤ b) {P : Node → Nat → Prop}
    (hK : LockCarryCore r z (ConfLock r b z P)) (hSt : StatusCarryStep r (ConfLock r b z P) z) :
    LaterCarry r b z P := by
  obtain ⟨hC, hQg, hS⟩ := confLock_jointInputs hv hnc hD hb P
  exact laterCarry_of_carry hv hnc (headRelay_of_drained hv hD) (resolvedRelay_of_drained hv hnc hD)
    (lockLineSampled_of_drained hv hD _) hC hQg hS hK hSt

/-! ### The two step inputs for the confirmation pseudo-locks

Stated with explicit premises and no drain: the network service and the Healthy regime from the
GST `g`, the committee bound from a floor `σ`, the GST floor, and the two per-cast inputs of the
walk, as stock's latest-result induction takes `hdomain` and `hstored`
(Goldilocks/Lemmas/Growing/Healing/Kernel/ResultPrefix.lean:63-72):
* `ConfWalkDomain` (P2): the recorded walk domain of every later honest cast contains the line
  from its frame's finalized node up to the output;
* `ConfAnchor` (P1): the recorded walk anchor of every later honest cast is comparable with the
  output in its frame.
The first successor passes the output by the confirming read's relayed majority
(`walk_through_of_majority`; for an optimistic read its quorum, `cast_through_quorum_run`); later
successors by the previous slot's honest ballots, all above the output by the induction. -/

/-- **Named input (P2): the walk domain covers the output's line.** For a pseudo-lock of `Q` and
an honest HEAD `a` of a later slot cast by `z` through tally `q` with recorded walk domain
`(aq, dq)`, every node of `q`'s frame between its finalized node and the output is in `dq`. -/
def ConfWalkDomain (r : (epbsSystem ep V).Run) (z : Time) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
    ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
      ∀ aq dq, q.walkDomain = some (aq, dq) → ∀ x,
        Extends q.frame ⟨q.frame.F.root, .pending⟩ x → Extends q.frame x l.target → dq x

theorem confWalkDomain_iff {z : Time} {Q : Lock → Nat → Prop} : ConfWalkDomain r z Q ↔
    ∀ l n, Q l n → ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        ∀ aq dq, q.walkDomain = some (aq, dq) → ∀ x,
          Extends q.frame ⟨q.frame.F.root, .pending⟩ x → Extends q.frame x l.target → dq x :=
  Iff.rfl

/-- **Named input (P1): the walk anchor is comparable with the output.** For a pseudo-lock of `Q`
and an honest HEAD `a` of a later slot cast by `z` through tally `q` with recorded walk domain
`(aq, dq)`, the anchor `aq` is comparable with the output in `q`'s frame. -/
def ConfAnchor (r : (epbsSystem ep V).Run) (z : Time) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
    ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
      ∀ aq dq, q.walkDomain = some (aq, dq) →
        Extends q.frame aq l.target ∨ Extends q.frame l.target aq

theorem confAnchor_iff {z : Time} {Q : Lock → Nat → Prop} : ConfAnchor r z Q ↔
    ∀ l n, Q l n → ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
          Extends q.frame aq l.target ∨ Extends q.frame l.target aq := Iff.rfl

/-- **Named input: a majority cover at the cast** (`CastCover` without the half-committee bound
and the walk-domain clause). For a pseudo-lock of `Q` with beacon `P`, an honest HEAD `a` of a
later slot cast by `z` through tally `q` at a cast state `A`, given the induction's facts, and a
block `b` of `P`'s root in the cast frame: a signer set `S` of participants of the cast's views,
each equivocating there or holding a supported ballot above `⟨b, PENDING⟩`, outnumbering the
other participants and the equivocators; for outputs off genesis (a genesis output is below every
honest ballot, `ballotAbove_genesis`). At the first successor it is the confirming read's
relayed majority; at later ones the previous slot's honest seats. -/
def MajorityCastCover (r : (epbsSystem ep V).Run) (z : Time) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → l.target.root ≠ ep.genesisRoot → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
      RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        r.2.point.HonestAt (r.2.key a.signer) q.time →
      ∀ A, CastState r (r.2.key a.signer) j q a A →
      ∀ b ∈ q.frame.tree, b.root = P.root →
        let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
        let M := AC.views sp A q.frame q.time false
        ∃ S : Finset (Fin sp.n),
          (∀ k ∈ S, k ∈ M.participants ∧
            (1 < (M.held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
              ∃ c ∈ M.held, c.signer = k ∧ c ∈ M.support ∧
                Extends q.frame ⟨b.root, .pending⟩ c.target)) ∧
          (M.participants.filter fun k => k ∉ S ∨
            1 < (M.held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card

theorem majorityCastCover_iff {z : Time} {Q : Lock → Nat → Prop} : MajorityCastCover r z Q ↔
    ∀ l n, Q l n → l.target.root ≠ ep.genesisRoot → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
        (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
        (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
        RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
        RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
        ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
          r.2.point.HonestAt (r.2.key a.signer) q.time →
        ∀ A, CastState r (r.2.key a.signer) j q a A →
        ∀ b ∈ q.frame.tree, b.root = P.root →
          let sp := Family.params (Reads.atCut r (r.2.key a.signer) j)
          let M := AC.views sp A q.frame q.time false
          ∃ S : Finset (Fin sp.n),
            (∀ k ∈ S, k ∈ M.participants ∧
              (1 < (M.held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
                ∃ c ∈ M.held, c.signer = k ∧ c ∈ M.support ∧
                  Extends q.frame ⟨b.root, .pending⟩ c.target)) ∧
            (M.participants.filter fun k => k ∉ S ∨
              1 < (M.held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card :=
  Iff.rfl

/-- A node of a frame block's root extends the block's PENDING node. -/
private theorem extends_rootPending {n : Nat} {Φ : Frame n} {b : Beacon n} (hb : b ∈ Φ.tree)
    {y : Node} (hy : b.root = y.root) : Extends Φ ⟨b.root, .pending⟩ y := by
  by_cases hs : y.status = .pending
  · have : y = ⟨b.root, .pending⟩ := by cases y; simp_all
    rw [this]
  · exact Relation.ReflTransGen.single ⟨b, hb, rfl, Or.inl ⟨rfl, hy.symm, hs⟩⟩

/-- **Named input: the walk domain on the lock's line, from strictly earlier events**
(`ConfWalkDomain` under the joint induction's hypotheses at cut `j`: the locks of `Q` held by
`j` comparable with `P`, and every earlier honest ballot of a later slot above the lock). Its
supplier may use only these, never the current ballot's carry. -/
def ConfWalkDomainBefore (r : (epbsSystem ep V).Run) (z : Time) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        ∀ aq dq, q.walkDomain = some (aq, dq) → ∀ x,
          Extends q.frame ⟨q.frame.F.root, .pending⟩ x → Extends q.frame x l.target → dq x

theorem confWalkDomainBefore_iff {z : Time} {Q : Lock → Nat → Prop} :
    ConfWalkDomainBefore r z Q ↔ ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
        (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
        (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
        ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
          ∀ aq dq, q.walkDomain = some (aq, dq) → ∀ x,
            Extends q.frame ⟨q.frame.F.root, .pending⟩ x → Extends q.frame x l.target → dq x :=
  Iff.rfl

/-- **Named input: the walk anchor comparable with the lock, from strictly earlier events**
(`ConfAnchor` under the joint induction's hypotheses at cut `j`, as `ConfWalkDomainBefore`), for
a lock whose output is in the cast frame above its floor (the case the carry step consumes; when
the beacon is at or below the floor the step closes without the anchor). -/
def ConfAnchorBefore (r : (epbsSystem ep V).Run) (z : Time) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
          Extends q.frame ⟨q.frame.F.root, .pending⟩ l.target →
          Extends q.frame aq l.target ∨ Extends q.frame l.target aq

theorem confAnchorBefore_iff {z : Time} {Q : Lock → Nat → Prop} :
    ConfAnchorBefore r z Q ↔ ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
        (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
        (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
        ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
          ∀ aq dq, q.walkDomain = some (aq, dq) →
            Extends q.frame ⟨q.frame.F.root, .pending⟩ l.target →
            Extends q.frame aq l.target ∨ Extends q.frame l.target aq := Iff.rfl

theorem ConfWalkDomain.before {z : Time} {Q : Lock → Nat → Prop}
    (h : ConfWalkDomain r z Q) : ConfWalkDomainBefore r z Q :=
  fun l n hl _ _ _ a j ha hjz hlt _ _ => confWalkDomain_iff.mp h l n hl a j ha hjz hlt

theorem ConfAnchor.before {z : Time} {Q : Lock → Nat → Prop}
    (h : ConfAnchor r z Q) : ConfAnchorBefore r z Q :=
  fun l n hl _ _ _ a j ha hjz hlt _ _ q hq hqa aq dq hqd _ =>
    confAnchor_iff.mp h l n hl a j ha hjz hlt q hq hqa aq dq hqd

/-- **Named input: the walk domain up to the lock's PENDING node, from strictly earlier
events** (`ConfWalkDomainBefore` only up to `⟨l.target.root, PENDING⟩`, which is all the carry
step reads). -/
def ConfWalkDomainPending (r : (epbsSystem ep V).Run) (z : Time) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        ∀ aq dq, q.walkDomain = some (aq, dq) → ∀ x,
          Extends q.frame ⟨q.frame.F.root, .pending⟩ x →
          Extends q.frame x ⟨l.target.root, .pending⟩ → dq x

theorem confWalkDomainPending_iff {z : Time} {Q : Lock → Nat → Prop} :
    ConfWalkDomainPending r z Q ↔ ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        ∀ aq dq, q.walkDomain = some (aq, dq) → ∀ x,
          Extends q.frame ⟨q.frame.F.root, .pending⟩ x →
          Extends q.frame x ⟨l.target.root, .pending⟩ → dq x := Iff.rfl

/-- **Named input: the walk anchor comparable with the lock's PENDING node, under the node-level
carry at earlier events** (`ConfAnchorBeforeNode` at `⟨l.target.root, PENDING⟩`). -/
def ConfAnchorPendingNode (r : (epbsSystem ep V).Run) (z : Time) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
          Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩ →
          Extends q.frame aq ⟨l.target.root, .pending⟩ ∨
            Extends q.frame ⟨l.target.root, .pending⟩ aq

theorem confAnchorPendingNode_iff {z : Time} {Q : Lock → Nat → Prop} :
    ConfAnchorPendingNode r z Q ↔ ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
          Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩ →
          Extends q.frame aq ⟨l.target.root, .pending⟩ ∨
            Extends q.frame ⟨l.target.root, .pending⟩ aq := Iff.rfl

/-- An extension from a frame node ends at a frame root. -/
private theorem extends_root_mem_of {n : Nat} {Φ : Frame n} {x y : Node} (h : Extends Φ x y)
    (hx : ∃ X ∈ Φ.tree, X.root = x.root) : ∃ Y ∈ Φ.tree, Y.root = y.root := by
  induction h with
  | refl => exact hx
  | tail _ e _ =>
    obtain ⟨B, hB, -, h | ⟨-, C, hC, hCr, -⟩⟩ := e
    · exact ⟨B, hB, h.2.1.symm⟩
    · exact ⟨C, hC, hCr⟩

/-- The lock's PENDING node of a root reached in the cast frame is below the lock's target. -/
private theorem rootPending_extends_target (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j) {a : HeadVote (Fintype.card V)}
    (hqa : q.emittedHead = some a) {x y : Node}
    (hFx : Extends q.frame ⟨q.frame.F.root, .pending⟩ x)
    (hxy : Extends q.frame x ⟨y.root, .pending⟩) : Extends q.frame ⟨y.root, .pending⟩ y := by
  obtain ⟨-, -, -, -, -, -, hF, -⟩ := castFrame_facts hv hq hqa
  obtain ⟨B, hB, hBr⟩ := extends_root_mem_of (hFx.trans hxy) ⟨q.frame.F, hF, rfl⟩
  have h := extends_rootPending hB (show B.root = y.root from hBr)
  rw [hBr] at h
  exact h

theorem ConfWalkDomainBefore.pending (hv : (epbsSystem ep V).Valid r) {z : Time}
    {Q : Lock → Nat → Prop} (h : ConfWalkDomainBefore r z Q) : ConfWalkDomainPending r z Q :=
  fun l n hl P hP hPr a j ha hjz hlt hlines hprior q hq hqa aq dq hqd x hFx hxb =>
    confWalkDomainBefore_iff.mp h l n hl P hP hPr a j ha hjz hlt hlines hprior q hq hqa aq dq hqd
      x hFx (hxb.trans (rootPending_extends_target hv hq hqa hFx hxb))

/-- An anchor comparable with the lock's target, given the floor below it, is comparable with
the lock's PENDING node, given the floor below that. -/
private theorem anchor_pending_of_target (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j) {a : HeadVote (Fintype.card V)}
    (hqa : q.emittedHead = some a) {aq y : Node}
    (hFb : Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨y.root, .pending⟩)
    (h : Extends q.frame ⟨q.frame.F.root, .pending⟩ y →
      Extends q.frame aq y ∨ Extends q.frame y aq) :
    Extends q.frame aq ⟨y.root, .pending⟩ ∨ Extends q.frame ⟨y.root, .pending⟩ aq := by
  obtain ⟨-, -, -, -, -, hRoot, -, -⟩ := castFrame_facts hv hq hqa
  have hbl := rootPending_extends_target hv hq hqa .refl hFb
  exact comparable_of_extends hRoot (h (hFb.trans hbl)) hbl

open Family FGProjection.RunCuts in
/-- The carry step from a majority cover, for an anchor input under an extra cut condition `E`
(`True` for `ConfAnchorBefore`, the node-level carry at earlier events for
`ConfAnchorBeforeNode`). -/
private theorem lockCarry_of_cover_gen (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {z : Time} {Q : Lock → Nat → Prop} (E : Nat → Prop)
    (hFG : FGAtCast r z Q) (hDom : ConfWalkDomainPending r z Q)
    (hAnc : ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      E j →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
          Extends q.frame ⟨q.frame.F.root, .pending⟩ ⟨l.target.root, .pending⟩ →
          Extends q.frame aq ⟨l.target.root, .pending⟩ ∨
            Extends q.frame ⟨l.target.root, .pending⟩ aq)
    (hC : MajorityCastCover r z Q) :
    ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      E j →
      RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
      RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
      (Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P →
        CastLineReady r P a (r.2.key a.signer) j) →
      BallotAbove r l.target.root a := by
  intro l n hl P hP hPr a j ha hjz hlt hlinesQ hprior hEj hRH hRR hLR
  by_cases hg0 : l.target.root = ep.genesisRoot
  · rw [hg0]; exact ballotAbove_genesis hv ha
  have hFGa := fgAtCast_iff.mp hFG l n hl P hP hPr a j ha hjz hlt hlinesQ hprior
  rw [← hPr]
  set v := r.2.key a.signer
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  obtain ⟨X, hX, hXr, hPX⟩ := hFGa q hq hqa hqh
  have hcoh := heldBlocks_coherent hv hnc
  have hjl := emittedAt_lt_length hv ha
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  have hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)) := hcut ▸ hqh
  have hsubH : (Reads.atCut r v (j + 1)).node.fg.tree ⊆ HonestBlocks r :=
    store_subset_honestBlocks hv hjl hvh
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  obtain ⟨st, hst, -, hfr, hlo, hhi, -⟩ := Family.castStore_of_cast hq hqa
  have hXs : st.F = X := hinj (hsubH (hhi (Goldilocks.Store.cache_invariants _ _ _ st hst).1)) hX
    (show st.F.root = X.root by rw [hXr, hfr]; rfl)
  subst hXs
  by_cases hnPF : Goldilocks.Anc (HonestBlocks r) P st.F
  · exact ballotAbove_of_le_castF hv hq hqa hqh hfr hhi hP hnPF
  have hFP' := hPX.resolve_left hnPF
  have hRj := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1
  obtain ⟨st₀, hfr₀, -, hF₀, -, -, -, -⟩ := castFrame_facts hv hq hqa
  have hFj := store_tree_mono_atCut r v hjl (Goldilocks.Store.cache_invariants _ _ _ _ hRj).1
  have hst₀F : st₀.F ∈ (Reads.atCut r v (j + 1)).node.fg.tree := by
    by_cases he : (Reads.atCut r v j).node.fg.F = st₀.F
    · exact he ▸ hFj
    · exact (Goldilocks.Anc.mem hF₀ he).2
  have h₀ : st₀.F = st.F := hinj (hsubH hst₀F)
    (hsubH (hhi (Goldilocks.Store.cache_invariants _ _ _ st hst).1))
    (show st₀.F.root = st.F.root by
      have h1 : q.frame.F.root = st₀.F.root := by rw [hfr₀]; rfl
      have h2 : q.frame.F.root = st.F.root := by rw [hfr]; rfl
      exact h1.symm.trans h2)
  have hFP : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v j).node.fg.F P :=
    (h₀ ▸ hF₀.mono hsubH).trans hFP'
  obtain ⟨hPs, hPj, hready⟩ := castLineReady_iff.mp (hLR hFP)
  obtain ⟨A, hA'⟩ := castState_of_tally hv hq hqa
  obtain ⟨⟨-, -, hE, hO⟩, -, h2, -, -, -, hWI, -, -, -, -, ⟨self, e, he, hm⟩, -⟩ :=
    castState_iff.mp hA'
  have hPst := hlo hPj
  have hheldS : ∀ B ∈ st.tree, B ∈ HeldBlocks r :=
    fun _ h => FGProjection.RunCuts.mem_heldBlocks.mpr ⟨v, j + 1, hhi h⟩
  have hFPst : st.Anc st.F P :=
    storeAnc_of_held_anc hcoh hst hheldS (hFP'.mono honestBlocks_subset_held) hPst
  obtain ⟨-, -, -, -, hTree, hRoot, hF, hAnch⟩ := castFrame_facts hv hq hqa
  have hb : eraseBlock P ∈ q.frame.tree := by rw [hfr]; exact ⟨P, ⟨hPst, hFPst⟩, rfl⟩
  have hFb := hAnch ⟨(eraseBlock P).root, .pending⟩ ⟨_, hb, rfl⟩
  have hbl : Extends q.frame ⟨(eraseBlock P).root, .pending⟩ l.target :=
    extends_rootPending hb (show (eraseBlock P).root = l.target.root from hPr)
  -- the recorded walk domain and anchor
  obtain ⟨aq, dq, hqd⟩ : ∃ aq dq, q.walkDomain = some (aq, dq) := by
    have hw := congrArg (fun l : List (Tally _) => l.head?.bind Tally.walkDomain) hWI
    unfold AC.walk at hw
    simp only [List.head?_cons, Option.bind_some] at hw
    exact ⟨_, _, hw.symm⟩
  have hAq := walkInput_anchor hWI hqd
  have hPr' : (eraseBlock P).root = l.target.root := hPr
  have hAnchor : Extends q.frame aq ⟨(eraseBlock P).root, .pending⟩ ∨
      Extends q.frame ⟨(eraseBlock P).root, .pending⟩ aq := by
    rw [hPr']
    exact hAnc l n hl P hP hPr a j ha hjz hlt hlinesQ hprior hEj q hq hqa aq dq hqd (hPr' ▸ hFb)
  rw [hAq] at hAnchor
  have hWalk : ∀ a' d, (AC.walk (Family.params (Reads.atCut r v j)) A q.frame q.time
      false).1.tallies.head?.bind Tally.walkDomain = some (a', d) →
      ∀ x, Extends q.frame ⟨q.frame.F.root, .pending⟩ x →
        Extends q.frame x ⟨(eraseBlock P).root, .pending⟩ → d x := by
    intro a' d hd x hFx hxb
    rw [hWI] at hd
    simp only [List.head?_cons, Option.bind_some] at hd
    change q.walkDomain = some (a', d) at hd
    exact confWalkDomainPending_iff.mp hDom l n hl P hP hPr a j ha hjz hlt hlinesQ hprior q hq
      hqa a' d hd x hFx (hPr' ▸ hxb)
  have hbs : (eraseBlock P).slot < (Family.params (Reads.atCut r v j)).slot q.time :=
    h2 ▸ hPs
  obtain ⟨S, hS, hCount⟩ := majorityCastCover_iff.mp hC l n hl hg0 P hP hPr a j ha hjz hlt hlinesQ
    hprior hRH hRR q hq hqa hqh
    A hA' (eraseBlock P) hb rfl
  refine ballotAbove_of_cast hv hnc hq hqa hqh hP hb rfl ?_
  exact AC.tryHead_carry_of_anchor hTree hRoot hF hb hbs hFb S hS hCount
    (hAnchor.symm.imp id id) hWalk hAnch (hready q hq hqa A hE hO) self e he a hm

open Family FGProjection.RunCuts in
/-- **The carry step from a majority cover**, with its walk domain and anchor from strictly
earlier events (`ConfWalkDomainBefore`, `ConfAnchorBefore`; the skeleton of
`lockCarryCore_of_castCover`, with
`AC.tryHead_carry_of_anchor`: the walk anchor's comparability (`ConfAnchor`) replaces the
voter's lock lines, and the cover needs no half-committee bound). For any family: the cast
frame's finalized block comparable with the beacon (`FGAtCast`), the walk domain on the line
(`ConfWalkDomain`), the anchor (`ConfAnchor`) and the cover (`MajorityCastCover`). -/
theorem lockCarryCore_of_majorityCover_before (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {z : Time} {Q : Lock → Nat → Prop}
    (hFG : FGAtCast r z Q) (hDom : ConfWalkDomainBefore r z Q)
    (hAnc : ConfAnchorBefore r z Q)
    (hC : MajorityCastCover r z Q) : LockCarryCore r z Q := by
  refine lockCarryCore_iff.mpr fun l n hl P hP hPr a j ha hjz hlt hlinesQ hprior =>
    lockCarry_of_cover_gen hv hnc (fun _ => True) hFG (hDom.pending hv)
      (fun l n hl P hP hPr a j ha hjz hlt hlinesQ hprior _ q hq hqa aq dq hqd hFb =>
        anchor_pending_of_target hv hq hqa hFb
          (confAnchorBefore_iff.mp hAnc l n hl P hP hPr a j ha hjz hlt hlinesQ hprior q hq hqa
            aq dq hqd))
      hC l n hl P hP hPr a j ha hjz hlt hlinesQ hprior trivial

/-- **Named input: the walk anchor under the node-level carry at earlier events**
(`ConfAnchorBefore` with the joint induction's node-level hypothesis at cut `j`: every lock of
`Q` held by `j` is run-below every honest ballot of a later slot emitted before `j`). The combined
beacon and status induction supplies that hypothesis from strictly earlier events. -/
def ConfAnchorBeforeNode (r : (epbsSystem ep V).Run) (z : Time) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
          Extends q.frame ⟨q.frame.F.root, .pending⟩ l.target →
          Extends q.frame aq l.target ∨ Extends q.frame l.target aq

theorem confAnchorBeforeNode_iff {z : Time} {Q : Lock → Nat → Prop} :
    ConfAnchorBeforeNode r z Q ↔ ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        ∀ aq dq, q.walkDomain = some (aq, dq) →
          Extends q.frame ⟨q.frame.F.root, .pending⟩ l.target →
          Extends q.frame aq l.target ∨ Extends q.frame l.target aq := Iff.rfl

theorem ConfAnchorBefore.node {z : Time} {Q : Lock → Nat → Prop}
    (h : ConfAnchorBefore r z Q) : ConfAnchorBeforeNode r z Q :=
  fun l n hl P hP hPr a j ha hjz hlt hlines hprior _ =>
    confAnchorBefore_iff.mp h l n hl P hP hPr a j ha hjz hlt hlines hprior

theorem ConfAnchorBeforeNode.pending (hv : (epbsSystem ep V).Valid r) {z : Time}
    {Q : Lock → Nat → Prop} (h : ConfAnchorBeforeNode r z Q) : ConfAnchorPendingNode r z Q :=
  fun l n hl P hP hPr a j ha hjz hlt hlines hprior hnode q hq hqa aq dq hqd hFb =>
    anchor_pending_of_target hv hq hqa hFb (confAnchorBeforeNode_iff.mp h l n hl P hP hPr a j ha
      hjz hlt hlines hprior hnode q hq hqa aq dq hqd)

/-- **The carry step under the node-level hypothesis** (`LockCarryCore` whose step also receives
the node-level carry of `Q` at earlier events, for the combined beacon and status induction). -/
def LockCarryCoreNode (r : (epbsSystem ep V).Run) (z : Time) (Q : Lock → Nat → Prop) : Prop :=
  ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
      (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
      (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
        RunExtends r l'.target b.target) →
      RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
      RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
      (Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P →
        CastLineReady r P a (r.2.key a.signer) j) →
      BallotAbove r l.target.root a

theorem lockCarryCoreNode_iff {z : Time} {Q : Lock → Nat → Prop} :
    LockCarryCoreNode r z Q ↔
    ∀ l n, Q l n → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
        (∀ l' n', n' ≤ j → Q l' n' → RootsComparable r l'.target.root P.root) →
        (∀ b j', j' < j → EmittedAt r b j' → l.slot < b.slot → BallotAbove r l.target.root b) →
        (∀ l' n', n' ≤ j → Q l' n' → ∀ b j', j' < j → EmittedAt r b j' → l'.slot < b.slot →
          RunExtends r l'.target b.target) →
        RelayedHeads r (a.slot - 1) (r.2.key a.signer) j →
        RelayedResolved r (a.slot - 1) (r.2.key a.signer) j →
        (Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key a.signer) j).node.fg.F P →
          CastLineReady r P a (r.2.key a.signer) j) →
        BallotAbove r l.target.root a := Iff.rfl

/-- **The node-level carry step from a majority cover** (`lockCarryCore_of_majorityCover_before`
with the anchor from `ConfAnchorBeforeNode`). -/
theorem lockCarryCoreNode_of_majorityCover_before (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {z : Time} {Q : Lock → Nat → Prop}
    (hFG : FGAtCast r z Q) (hDom : ConfWalkDomainBefore r z Q)
    (hAnc : ConfAnchorBeforeNode r z Q)
    (hC : MajorityCastCover r z Q) : LockCarryCoreNode r z Q :=
  lockCarry_of_cover_gen hv hnc _ hFG (hDom.pending hv)
    (confAnchorPendingNode_iff.mp (hAnc.pending hv)) hC

/-- **The node-level carry step from a majority cover, with the PENDING-line inputs**: the walk
domain up to `⟨l.target.root, PENDING⟩` (`ConfWalkDomainPending`) and the anchor compared with
that node (`ConfAnchorPendingNode`). -/
theorem lockCarryCoreNode_of_majorityCover_pending (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {z : Time} {Q : Lock → Nat → Prop}
    (hFG : FGAtCast r z Q) (hDom : ConfWalkDomainPending r z Q)
    (hAnc : ConfAnchorPendingNode r z Q)
    (hC : MajorityCastCover r z Q) : LockCarryCoreNode r z Q :=
  lockCarry_of_cover_gen hv hnc _ hFG hDom (confAnchorPendingNode_iff.mp hAnc) hC

/-- **The carry step from a majority cover** (`lockCarryCore_of_majorityCover_before` with the
walk domain and anchor unconditional). For any family: the cast
frame's finalized block comparable with the beacon (`FGAtCast`), the walk domain on the line
(`ConfWalkDomain`), the anchor (`ConfAnchor`) and the cover (`MajorityCastCover`). -/
theorem lockCarryCore_of_majorityCover (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {z : Time} {Q : Lock → Nat → Prop}
    (hFG : FGAtCast r z Q) (hDom : ConfWalkDomain r z Q) (hAnc : ConfAnchor r z Q)
    (hC : MajorityCastCover r z Q) : LockCarryCore r z Q :=
  lockCarryCore_of_majorityCover_before hv hnc hFG hDom.before hAnc.before hC

/-- The participants of an honest cast's views are seats of the previous slot's committee. -/
private theorem views_participants_seats (hv : (epbsSystem ep V).Valid r)
    {a : HeadVote (Fintype.card V)} {j : Nat} {q : Tally (Fintype.card V)}
    {A : State (Fintype.card V)} (hA : CastState r (r.2.key a.signer) j q a A) :
    (AC.views (Family.params (Reads.atCut r (r.2.key a.signer) j)) A q.frame q.time
      false).participants ⊆ r.2.sel (.c1 (a.slot - 1)) := by
  intro k hk
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨-, -, has, -, -, -, -, hAH, -⟩ := castState_iff.mp hA
  obtain ⟨hs, hsrc⟩ := views_held_slot hc
  have seat := fun x u (hu : (x, u) ∈ A.heads) =>
    (Compat.seated_iff.mp (Compat.seated_atCut hv (r.2.key a.signer) (j + 1))).2 _ (hAH hu)
  rw [← has] at hs
  rcases hsrc with ⟨u, hu⟩ | hcnt | ⟨x, hx, y, hy, -, hxs, -, hxk, -⟩
  · rw [← hs]; exact seat c u hu
  · obtain ⟨⟨c', u⟩, hu, rfl⟩ := List.mem_map.mp hcnt
    rw [← hs]; exact seat _ u hu
  · obtain ⟨⟨x', ux⟩, hux, rfl⟩ := List.mem_map.mp hx
    rw [← hs, ← hxs, ← hxk]; exact seat x' ux hux

/-- **The majority cover for the confirmation pseudo-locks**, from the shared no-drain covers in
CastVoterCover: at the first successor, a regular confirming read's score set
relayed into the cast's views (`regular_score_cover_at`) or an optimistic read's quorum
(`first_transfer_cover_of_service`, the output being its own fast lock's target); at later
successors the previous slot's honest seats (`laterSlot_voterCover_of_service`). -/
theorem majorityCastCover_confLock (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z b : Time} {P : Node → Nat → Prop} {σ : Nat}
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hF : CommitteeHonestHalf r σ) (hσ : ∀ l n, ConfLock r b z P l n → σ ≤ l.slot)
    (hQg : ∀ l n, ConfLock r b z P l n → g ≤ 4 * r.1.ΔAC * l.slot) :
    MajorityCastCover r z (ConfLock r b z P) := by
  have hΔ := r.1.ΔAC_pos
  refine majorityCastCover_iff.mpr ?_
  intro l n hl hg0 P hP hPr a j ha hjz hlt hlinesQ hprior hRH hRR q hq hqa hqh A hA b hb hbr sp M
  have hgl := hQg l n hl
  have hFl : CommitteeHonestHalf r l.slot := hF.mono (hσ l n hl)
  rcases Nat.lt_or_ge (l.slot + 1) a.slot with hnext | hfirst
  · -- later successors: the previous slot's honest seats
    obtain ⟨S, -, hS, hCount⟩ := laterSlot_voterCover_of_service hv hnc hH hzH hFl hgl le_rfl hP
      ha hjz hnext (fun c j' hj' hc hcs => hPr ▸ hprior c j' hj' hc hcs) hRH hRR hq hqa hqh hA hb
      hbr
    exact ⟨S, hS, hCount⟩
  -- the first successor: the confirming read
  have hbs : a.slot = l.slot + 1 := by omega
  obtain ⟨v₀, e, p, rfl, hx, -, hez, hon, -⟩ := hl
  obtain ⟨hi, q', hq', hqm, hc'⟩ := hx.read hv
  have hbx : Extends q.frame ⟨b.root, .pending⟩ l.target :=
    extends_rootPending hb (hbr.trans hPr)
  have hxx : RunExtends r l.target l.target := ⟨P, hP, .refl⟩
  rcases Compat.confirms_iff.mp hc' with ⟨hk, hgc⟩ | ⟨hk, -⟩
  · -- a regular read: its score set relayed into the cast's views
    have hRR' := regularRead_of_confirms hi hon hq' hk hqm hc'
    have hFB : ∃ B ∈ q'.frame.tree, B.root = l.target.root := by
      obtain ⟨B, hB, -, hBr, -⟩ := (Confirmation.deepest_spec hgc).1.1
      exact ⟨B, hB, hBr⟩
    obtain ⟨S, hPart, hSm⟩ : ∃ S : Finset (Fin sp.n), M.participants.card < 2 * S.card ∧
        ∀ k ∈ S, ∃ c ∈ M.held, c.signer = k ∧ c ∈ M.support ∧ Extends q.frame l.target c.target ∧
          ∀ d ∈ M.held, d.signer = k → d = c := by
      obtain ⟨S, h1, -, h3⟩ := regular_score_cover_at hv hnc hnet hRR' hez hgl
        (restarts_le_of_healthy hv hH hgl v₀ e) .refl hFB hg0 hxx hP hPr ha hjz hbs hq hqa hqh hA
        hb hbr
      exact ⟨S, h1, h3⟩
    have hSsub : S ⊆ M.participants := fun k hk =>
      let ⟨c, hc, hck, _⟩ := hSm k hk
      Finset.mem_image.mpr ⟨c, hc, hck⟩
    refine ⟨S, fun k hk => ?_, ?_⟩
    · obtain ⟨c, hc, hck, hsu, hext, -⟩ := hSm k hk
      exact ⟨hSsub hk, Or.inr ⟨c, hc, hck, hsu, hbx.trans hext⟩⟩
    · refine (Finset.card_le_card (t := M.participants \ S) fun k hk => ?_).trans_lt ?_
      · obtain ⟨hkp, hko⟩ := Finset.mem_filter.mp hk
        refine Finset.mem_sdiff.mpr ⟨hkp, fun hkS => ?_⟩
        rcases hko with h | h
        · exact h hkS
        · obtain ⟨c, -, -, -, -, huniq⟩ := hSm k hkS
          exact absurd h (not_lt.mpr (signer_filter_card_le_one _ k c huniq))
      · have := Finset.card_sdiff_of_subset hSsub
        omega
  · -- an optimistic read: its three-quarter quorum relayed into the cast's views
    have ha1 : 1 ≤ a.slot := by omega
    have hqs : q'.slot = a.slot - 1 := by omega
    have hga : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := by
      rw [show a.slot - 1 = l.slot by omega]; exact hgl
    have hT := optSupporters_in_cast_views hv hnc hnet ha hjz hq hqa hqh hA hP hb hbr ha1 hga hi hon
      hq' hk hqs hPr hxx hc'
    obtain ⟨hX, -⟩ := optimistic_quorum hk hc'
    let S : Finset (Fin sp.n) := (optimisticSupporters q' l.target).image Ballot.signer
    have hS : ∀ k ∈ S, k ∈ M.participants ∧
        (1 < (M.held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
          ∃ c ∈ M.held, c.signer = k ∧ c ∈ M.support ∧
            Extends q.frame ⟨b.root, .pending⟩ c.target) := by
      intro k hk
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hcp, h | h⟩ := hT c hc
      · exact ⟨hcp, Or.inr ⟨c, h.1, rfl, h.2.1, h.2.2⟩⟩
      · exact ⟨hcp, Or.inl h⟩
    refine ⟨S, hS, ?_⟩
    classical
    -- the views' participants are seats of slot `a.slot - 1`
    have hseat : M.participants ⊆ r.2.sel (.c1 (a.slot - 1)) := views_participants_seats hv hA
    have hcard : (r.2.sel (.c1 (a.slot - 1))).card = min (Fintype.card V) ep.headSeats := by
      have h := (show r.2.ExecutionValid from hv).selValid (.c1 (a.slot - 1))
      change (r.2.sel (.c1 (a.slot - 1))).card = min ep.headSeats (Fintype.card V) at h
      rw [h, min_comm]
    have hP' : M.participants.card ≤ min (Fintype.card V) ep.headSeats :=
      hcard ▸ Finset.card_le_card hseat
    -- equivocating participants are seats faulty at the horizon
    let F : Finset (Fin sp.n) := (r.2.sel (.c1 (a.slot - 1))).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)
    have hEsub : (M.participants.filter fun k =>
        1 < (M.held.filter fun (w : HeadVote (Fintype.card V)) => w.signer = k).card) ⊆ F := by
      intro k hk
      obtain ⟨hp, hlt'⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨hseat hp, fun hh => ?_⟩
      obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp hlt'
      obtain ⟨hc₁, hk₁⟩ := Finset.mem_filter.mp hc₁
      obtain ⟨hc₂, hk₂⟩ := Finset.mem_filter.mp hc₂
      exact hne (views_honest_unique hv ha hA hc₁ hc₂ (hk₂.trans hk₁.symm) (hk₁ ▸ hh)).symm
    have hH' : 4 * r.1.ΔAC * (a.slot - 1 : Nat) ≤ r.2.horizon := by
      have h := (emittedAt_time hv ha).1
      have hzz := (emittedAt_time hv ha).2
      have : ((a.slot - 1 : Nat) : Int) ≤ (a.slot : Int) := by omega
      nlinarith [hjz.trans hzH]
    have hFc := committeeHonestHalf_iff.mp hFl (a.slot - 1) (by omega) hH'
    have hSP : S ⊆ M.participants := fun k hk => (hS k hk).1
    refine (Finset.card_le_card (t := (M.participants \ S) ∪ F) fun k hk => ?_).trans_lt ?_
    · obtain ⟨hp, h | h⟩ := Finset.mem_filter.mp hk
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (hEsub (Finset.mem_filter.mpr ⟨hp, h⟩))
    have h2 := Finset.card_union_le (M.participants \ S) F
    have h4 : (M.participants \ S).card = M.participants.card - S.card :=
      Finset.card_sdiff_of_subset hSP
    have h3 : S.card ≤ M.participants.card := Finset.card_le_card hSP
    have hP'' : M.participants.card ≤ min (Fintype.card V) ep.headSeats := hP'
    change 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card at hX
    have hFF : 2 * F.card < min (Fintype.card V) ep.headSeats := hFc
    omega

/-- **The carry step for the confirmation pseudo-locks** (`lockCarryCore_of_majorityCover` with
`majorityCastCover_confLock`). -/
theorem lockCarryCore_confLock (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z b : Time} {P : Node → Nat → Prop} {σ : Nat}
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hF : CommitteeHonestHalf r σ) (hσ : ∀ l n, ConfLock r b z P l n → σ ≤ l.slot)
    (hQg : ∀ l n, ConfLock r b z P l n → g ≤ 4 * r.1.ΔAC * l.slot)
    (hFG : FGAtCast r z (ConfLock r b z P))
    (hDom : ConfWalkDomain r z (ConfLock r b z P)) (hAnc : ConfAnchor r z (ConfLock r b z P)) :
    LockCarryCore r z (ConfLock r b z P) :=
  lockCarryCore_of_majorityCover hv hnc hFG hDom hAnc
    (majorityCastCover_confLock hv hnc hnet hzH hH hF hσ hQg)

/-- A node comparable with a FULL or EMPTY node `x` is not strictly between `⟨x, PENDING⟩` and
`x`. -/
private theorem anchor_good_of_comparable {n : Nat} {Φ : Frame n} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a x : Node}
    (hx : ∃ B ∈ Φ.tree, B.root = x.root) (h : Extends Φ a x ∨ Extends Φ x a) :
    ¬ Extends Φ ⟨x.root, .pending⟩ a ∨ a = ⟨x.root, .pending⟩ ∨ Extends Φ x a := by
  rcases h with h | h
  · by_cases hp : Extends Φ ⟨x.root, .pending⟩ a
    · by_cases hr : a.root = x.root
      · by_cases has : a.status = .pending
        · refine Or.inr (Or.inl ?_)
          rcases a with ⟨ra, sa⟩
          simp only at hr has ⊢
          rw [hr, has]
        · obtain ⟨B, hB, hBr⟩ := hx
          have ha : a = ⟨B.root, a.status⟩ := by
            rcases a with ⟨ra, sa⟩
            simp only at hr ⊢
            rw [hr, hBr]
          have hx' : x = ⟨B.root, x.status⟩ := by
            rcases x with ⟨rx, sx⟩
            simp only at hBr ⊢
            rw [hBr]
          have h' := h
          rw [ha, hx'] at h'
          have hs := status_eq_of_extends_same hRoot hB has h'
          have : a = x := by rw [ha, hx', hs]
          exact Or.inr (Or.inr (this ▸ .refl))
      · have h1 := extends_pending_of_root h hr
        exact absurd (congrArg Node.root (extends_antisymm hTree hRoot h1 hp)) hr
    · exact Or.inl hp
  · exact Or.inr (Or.inr h)

/-- A node above a node with a frame block has a frame block. -/
private theorem extends_root_mem {n : Nat} {Φ : Frame n} {x y : Node} (h : Extends Φ x y)
    (hx : ∃ X ∈ Φ.tree, X.root = x.root) : ∃ Y ∈ Φ.tree, Y.root = y.root := by
  induction h with
  | refl => exact hx
  | tail _ e _ =>
    obtain ⟨B, hB, -, h | ⟨-, C, hC, hCr, -⟩⟩ := e
    · exact ⟨B, hB, h.2.1.symm⟩
    · exact ⟨C, hC, hCr⟩

/-- The recorded walk domain of an emitted HEAD's tally exists, and its views are the cast's. -/
private theorem cast_walk_recorded (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j) {c : HeadVote (Fintype.card V)}
    (hqc : q.emittedHead = some c) :
    ∃ A, CastState r v j q c A ∧ ∃ aq dq, q.walkDomain = some (aq, dq) ∧
      q.heads = AC.views (Family.params (Reads.atCut r v j)) A q.frame q.time false := by
  obtain ⟨A, hA⟩ := castState_of_tally hv hq hqc
  obtain ⟨-, -, -, -, -, -, hWI, -⟩ := castState_iff.mp hA
  obtain ⟨aq, dq, hqd⟩ : ∃ aq dq, q.walkDomain = some (aq, dq) := by
    have hw := congrArg (fun l : List (Tally _) => l.head?.bind Tally.walkDomain) hWI
    unfold AC.walk at hw
    simp only [List.head?_cons, Option.bind_some] at hw
    exact ⟨_, _, hw.symm⟩
  exact ⟨A, hA, aq, dq, hqd, (walk_head_eq hWI hqd).1⟩

/-- `StatusAnchorGood` for any family, from `ConfAnchor`. -/
theorem statusAnchorGood_of_confAnchor (hv : (epbsSystem ep V).Valid r) {z : Time}
    {Q : Lock → Nat → Prop} (hAnc : ConfAnchor r z Q) : StatusAnchorGood r Q z := by
  refine statusAnchorGood_iff.mpr fun L n hL _ c j hc hjz hlt _ _ q hq hqe hBf a d had => ?_
  obtain ⟨-, -, -, -, hTree, hRoot, -, -⟩ := castFrame_facts hv hq hqe
  exact anchor_good_of_comparable hTree hRoot hBf
    (confAnchor_iff.mp hAnc L n hL c j hc hjz hlt q hq hqe a d had)

/-- `StatusDomainInput` for any family, from `ConfWalkDomain`. -/
theorem statusDomainInput_of_confWalkDomain (hv : (epbsSystem ep V).Valid r) {z : Time}
    {Q : Lock → Nat → Prop} (hDom : ConfWalkDomain r z Q) : StatusDomainInput r Q z := by
  rw [statusDomainInput_iff]
  intro L n hL _ c j hc hjz hlt _ _ q hq hqe hBf a d had
  obtain ⟨-, -, -, -, -, -, -, hAnch⟩ := castFrame_facts hv hq hqe
  exact confWalkDomain_iff.mp hDom L n hL c j hc hjz hlt q hq hqe a d had L.target
    (hAnch L.target hBf) .refl

set_option backward.isDefEq.respectTransparency false in
/-- **The first-successor status cover for the confirmation pseudo-locks.** A regular confirming
read's score set, relayed into the cast's views above the output itself (`regular_score_cover_at`);
an optimistic read's three-quarter quorum, each supporter above the output in the cast frame
(`optSupporters_in_cast_views`, `runExtends_in_cast`), against the committee with fewer than half
faulty. -/
theorem statusFirstCover_confLock (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z b : Time} {P : Node → Nat → Prop} {σ : Nat}
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hF : CommitteeHonestHalf r σ) (hσ : ∀ l n, ConfLock r b z P l n → σ ≤ l.slot)
    (hQg : ∀ l n, ConfLock r b z P l n → g ≤ 4 * r.1.ΔAC * l.slot) :
    StatusFirstCover r (ConfLock r b z P) z := by
  have hΔ := r.1.ΔAC_pos
  refine statusFirstCover_iff.mpr ?_
  intro L n hL hst c j hc hjz h1 hab q hq hqe hBf
  left
  have hgl := hQg L n hL
  have hFl : CommitteeHonestHalf r L.slot := hF.mono (hσ L n hL)
  obtain ⟨Pb, hPb, hPbr, -⟩ := ballotAbove_iff.mp hab
  obtain ⟨B, hB, hBr⟩ := hBf
  obtain ⟨A, hA, aq, dq, hqd, hM⟩ := cast_walk_recorded hv hq hqe
  obtain ⟨Q', hQ', hQ'e, hqh⟩ := emittedAt_iff.mp hc
  have hjl1 : j + 1 ≤ r.2.events.length := emittedAt_lt_length hv hc
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqe
    simp only [Model.Run.cutTime, hev]; exact het
  have hqh' : r.2.point.HonestAt (r.2.key c.signer) q.time := by
    rw [← hcut]
    obtain ⟨ev, hev, het⟩ := cast_event r hv hQ' hQ'e
    have : r.2.cutTime (j + 1) = Q'.time := by simp only [Model.Run.cutTime, hev]; exact het
    rw [this]; exact hqh
  have hvh : r.2.point.HonestAt (r.2.key c.signer) (r.2.cutTime (j + 1)) := hcut ▸ hqh'
  have hxx : RunExtends r L.target L.target := ⟨Pb, hPb, .refl⟩
  obtain ⟨v₀, e, p, rfl, hx, -, hez, hon, -⟩ := hL
  obtain ⟨hi, q', hq', hqm, hc'⟩ := hx.read hv
  rcases Compat.confirms_iff.mp hc' with ⟨hk, hgc⟩ | ⟨hk, -⟩
  · have hRR' := regularRead_of_confirms hi hon hq' hk hqm hc'
    have hFB : ∃ B ∈ q'.frame.tree, B.root = L.target.root := by
      obtain ⟨B, hB, -, hBr, -⟩ := (Confirmation.deepest_spec hgc).1.1
      exact ⟨B, hB, hBr⟩
    obtain ⟨S, hPart, -, hSm⟩ := regular_score_cover_at_any hv hnc hnet hRR' hez hgl
      (restarts_le_of_healthy hv hH hgl v₀ e) .refl hxx hPb hPbr hc hjz h1 hq hqe hqh' hA hB
      (hBr.trans hPbr.symm)
    rw [← hM] at hPart hSm
    refine ⟨S, q.heads.participants, fun k hk => ?_, fun _ h => h, fun k hk => ?_, ?_⟩
    · obtain ⟨a, ha, rfl, -⟩ := hSm k hk
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    · obtain ⟨a, ha, hak, has, hext, -⟩ := hSm k hk
      exact Or.inr ⟨a, ha, hak, has, hext⟩
    · have hE : (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card =
          0 := by
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k hk hlt => ?_)
        obtain ⟨a, -, -, -, -, hu⟩ := hSm k hk
        exact absurd hlt (not_lt.mpr (signer_filter_card_le_one _ k a hu))
      omega
  · -- an optimistic read: its quorum against the committee
    have ha1 : 1 ≤ c.slot := by omega
    have hqs : q'.slot = c.slot - 1 := by omega
    have hga : g ≤ 4 * r.1.ΔAC * (c.slot - 1 : Nat) := by
      rw [show c.slot - 1 = L.slot by omega]; exact hgl
    have hT := optSupporters_in_cast_views hv hnc hnet hc hjz hq hqe hqh' hA hPb hB
      (hBr.trans hPbr.symm) ha1 hga hi hon hq' hk hqs hPbr hxx hc'
    rw [← hM] at hT
    obtain ⟨hX, -⟩ := optimistic_quorum hk hc'
    have hseat := views_participants_seats hv hA
    rw [← hM] at hseat
    let S : Finset (Fin (Fintype.card V)) :=
      (optimisticSupporters q' L.target).image Ballot.signer
    let K := r.2.sel (.c1 (c.slot - 1))
    have hS : ∀ i ∈ S, i ∈ q.heads.participants ∧
        (1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
            Extends q.frame L.target v.target) := by
      intro i hi'
      obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hi'
      obtain ⟨hcp, h | h⟩ := hT c₀ hc₀
      · obtain ⟨-, hext, -⟩ := mem_optimisticSupporters.mp hc₀
        refine ⟨hcp, Or.inr ⟨c₀, h.1, rfl, h.2.1, ?_⟩⟩
        exact runExtends_in_cast hv hnc hq hqe hjl1 hvh
          (runExtends_of_tally hv hi hon hq' hext) ⟨B, hB, hBr⟩
          (extends_root_mem h.2.2 ⟨B, hB, rfl⟩)
      · exact ⟨hcp, Or.inl h⟩
    refine ⟨S, K, fun i hi' => hseat (hS i hi').1, hseat, fun i hi' => (hS i hi').2, ?_⟩
    classical
    let F : Finset (Fin (Fintype.card V)) :=
      K.filter (fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon)
    have hEF : (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card) ⊆ F := by
      intro k hk
      obtain ⟨hkS, hlt'⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨hseat (hS k hkS).1, fun hh => ?_⟩
      obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp hlt'
      obtain ⟨hc₁, hk₁⟩ := Finset.mem_filter.mp hc₁
      obtain ⟨hc₂, hk₂⟩ := Finset.mem_filter.mp hc₂
      rw [hM] at hc₁ hc₂
      exact hne (views_honest_unique hv hc hA hc₁ hc₂ (hk₂.trans hk₁.symm) (hk₁ ▸ hh)).symm
    have hH' : 4 * r.1.ΔAC * (c.slot - 1 : Nat) ≤ r.2.horizon := by
      have h := (emittedAt_time hv hc).1
      have : ((c.slot - 1 : Nat) : Int) ≤ (c.slot : Int) := by omega
      nlinarith [hjz.trans hzH]
    have hFc : 2 * F.card < min (Fintype.card V) ep.headSeats :=
      committeeHonestHalf_iff.mp hFl (c.slot - 1) (by omega) hH'
    have hKc : K.card = min (Fintype.card V) ep.headSeats := by
      have h := (show r.2.ExecutionValid from hv).selValid (.c1 (c.slot - 1))
      change K.card = min ep.headSeats (Fintype.card V) at h
      rw [h, min_comm]
    have hE := Finset.card_le_card hEF
    change 3 * min (Fintype.card V) ep.headSeats ≤ 4 * S.card at hX
    omega

/-- **The status step for the confirmation pseudo-locks** (`statusCarryStep_of_cast`): the walk
input from `ConfAnchor` and `ConfWalkDomain`, the first-successor cover from the confirming read
(`statusFirstCover_confLock`), and the family-generic inputs taken explicitly: the counted ballot,
the final case, the later cover, the line sampling and the FULL retention (in a drained run
`statusCoverLater_of_drained`, `statusLineSampled_of_drained_cast`,
`statusFullRetained_of_drained`). -/
theorem statusCarryStep_confLock (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z b : Time} {P : Node → Nat → Prop} {σ : Nat}
    (hnet : NetService r g z) (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hF : CommitteeHonestHalf r σ) (hσ : ∀ l n, ConfLock r b z P l n → σ ≤ l.slot)
    (hQg : ∀ l n, ConfLock r b z P l n → g ≤ 4 * r.1.ΔAC * l.slot)
    (hDom : ConfWalkDomain r z (ConfLock r b z P)) (hAnc : ConfAnchor r z (ConfLock r b z P))
    (hC : RefinedCountedBefore r (ConfLock r b z P))
    (hFin : StatusFinalCase r (ConfLock r b z P) z)
    (hLater : StatusCoverLater r (ConfLock r b z P) z)
    (hLS : StatusLineSampled r (ConfLock r b z P) z)
    (hRet : StatusFullRetained r (ConfLock r b z P) z) :
    StatusCarryStep r (ConfLock r b z P) z :=
  statusCarryStep_of_cast hv hnc (castFrameStore_of_run hv) hC (honestTargetSlot_of_run hv hnc)
    hFin
    (statusCast_of_parts
      (statusWalkInput_of_good (statusAnchorGood_of_confAnchor hv hAnc)
        (statusDomainInput_of_confWalkDomain hv hDom))
      (statusCoverInput_of_first_later
        (statusFirstCover_confLock hv hnc hnet hzH hH hF hσ hQg) hLater)
      (statusReadyInput_of_lineSampled hLS hRet))

/-! ### The drained suppliers for the healed path -/

/-- **The counted ballot of a confirmation pseudo-lock** in a drained run: clause 0's honest
supporter, cast by the event, above the output (`confirmation_honestSupporter`). -/
theorem refinedCountedBefore_confLock (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) (hb : max g 0 + 10 * r.1.ΔAC ≤ b) {P : Node → Nat → Prop} :
    RefinedCountedBefore r (ConfLock r b z P) := by
  refine refinedCountedBefore_iff.mpr fun l n hl => ?_
  obtain ⟨v, e, p, rfl, hx, hbe, hez, hon, -⟩ := hl
  obtain ⟨c, j, hje, hc, hcs, -, hxc⟩ := confirmation_honestSupporter hv hD hb hx hbe hez hon
  exact ⟨(ballotAbove_of_runExtends hv hnc hc hxc).1, c, j, by omega, hc, hcs, hxc⟩

/-- A confirmation pseudo-lock after the base is of a slot past the GST's: `slot(g) + 1 ≤ m`. -/
private theorem confLock_slot_floor (hv : (epbsSystem ep V).Valid r) {g z b : Time}
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) {P : Node → Nat → Prop} {l : Lock} {n : Nat}
    (hl : ConfLock r b z P l n) : (g / (4 * r.1.ΔAC)).toNat + 1 ≤ l.slot := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨v, e, p, -, hx, hbe, -⟩ := hl
  obtain ⟨hi, q, hq, hqm, hc⟩ := hx.read hv
  have T := tallyRead_timing hv hi hq
  rw [hqm] at T
  have hm : max g 0 + 4 * r.1.ΔAC < 4 * r.1.ΔAC * l.slot := by
    rcases Compat.confirms_iff.mp hc with ⟨hk, -⟩ | ⟨hk, -⟩
    · linarith [(T.1 hk).1]
    · linarith [(T.2 hk).2]
  have h4 : (0 : Time) < 4 * r.1.ΔAC := by positivity
  have hfl : 4 * r.1.ΔAC * (max g 0 / (4 * r.1.ΔAC)) ≤ max g 0 := Int.mul_ediv_self_le h4.ne'
  have hq0 : 0 ≤ max g 0 / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right _ _) h4.le
  have heq : ((g / (4 * r.1.ΔAC)).toNat : Int) = max g 0 / (4 * r.1.ΔAC) := by
    rw [← toNat_max_ediv g _ h4, Int.toNat_of_nonneg hq0]
  by_contra! hlt
  have hle : (l.slot : Int) ≤ ((g / (4 * r.1.ΔAC)).toNat : Int) := by exact_mod_cast (by omega)
  rw [heq] at hle
  nlinarith

/-- **Named input: FG at the cast for confirmation outputs below the reset height** (the low case
of `FGAtCast` for `ConfLock`, with the joint induction's facts at the cast). -/
def FGAtCastLow (r : (epbsSystem ep V).Run) (g z b : Time) : Prop :=
  ∀ l n, ConfLock r b z (fun _ _ => True) l n →
    ¬ HighAt r (resetHeight r g) l.target.root → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
    (∀ l' n', n' ≤ j → ConfLock r b z (fun _ _ => True) l' n' →
      RootsComparable r l'.target.root P.root) →
    (∀ b' j', j' < j → EmittedAt r b' j' → l.slot < b'.slot → BallotAbove r l.target.root b') →
    ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
      r.2.point.HonestAt (r.2.key a.signer) q.time →
      ∃ X ∈ HonestBlocks r, X.root = q.frame.F.root ∧
        (Goldilocks.Anc (HonestBlocks r) P X ∨ Goldilocks.Anc (HonestBlocks r) X P)

theorem fgAtCastLow_iff {g z b : Time} : FGAtCastLow r g z b ↔
    ∀ l n, ConfLock r b z (fun _ _ => True) l n →
      ¬ HighAt r (resetHeight r g) l.target.root → ∀ P ∈ HonestBlocks r, P.root = l.target.root →
      ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → l.slot < a.slot →
      (∀ l' n', n' ≤ j → ConfLock r b z (fun _ _ => True) l' n' →
        RootsComparable r l'.target.root P.root) →
      (∀ b' j', j' < j → EmittedAt r b' j' → l.slot < b'.slot → BallotAbove r l.target.root b') →
      ∀ q ∈ Reads.talliesAt r (r.2.key a.signer) j, q.emittedHead = some a →
        r.2.point.HonestAt (r.2.key a.signer) q.time →
        ∃ X ∈ HonestBlocks r, X.root = q.frame.F.root ∧
          (Goldilocks.Anc (HonestBlocks r) P X ∨ Goldilocks.Anc (HonestBlocks r) X P) := Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- **FG at the cast for the confirmation pseudo-locks in a drained run**, for an output of a beacon
above the reset height (`castFrameFinalized_comparable` with the high joint locks as attestation
sources): a high lock held by the cast is a reset source, comparable with the output by clause 2
when of a slot at most the output's, and otherwise sharing its counted ballot, emitted before the
cast, with the output's beacon (the induction's earlier ballots). An output below the reset
height is the named input `FGAtCastLow`. -/
theorem fgAtCast_confLock_of_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b)
    (hLow : FGAtCastLow r g z b) :
    FGAtCast r z (ConfLock r b z fun _ _ => True) := by
  refine fgAtCast_iff.mpr fun l n hl P hP hPr a j ha hjz hlt hlinesQ hprior q hq hqa hqh => ?_
  by_cases hhi : HighAt r (resetHeight r g) l.target.root
  swap
  · exact fgAtCastLow_iff.mp hLow l n hl hhi P hP hPr a j ha hjz hlt hlinesQ hprior q hq hqa hqh
  have hΔ := r.1.ΔAC_pos
  have hcoh := heldBlocks_coherent hv hnc
  have hF3 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g _ (by positivity))
  have hA := attSourcedByLock_high hv hnc (resetCut_le_horizon hD)
    (highSourceFloor_of hv hnc hD hF3)
  have hgσ : g ≤ 4 * r.1.ΔAC * ((g / (4 * r.1.ΔAC)).toNat + 2 : Nat) :=
    (g_lt_slot_start g _ (by positivity)).le.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ _) (by positivity))
  have hF2 := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ
  obtain ⟨x, i, hi, hx, X, hX, hXr, hXh⟩ := highAt_iff.mp (hPr ▸ hhi)
  have hXP : X = P := hcoh.1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, i, hX⟩)
    (honestBlocks_subset_held hP) hXr
  rw [hXP] at hX hXh
  have hjl := emittedAt_lt_length hv ha
  have hcut : r.2.cutTime (j + 1) = q.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hqa
    simp only [Model.Run.cutTime, hev]; exact het
  refine castFrameFinalized_comparable hv hnc hD.2.2.1.2.1.1 hA hi hx hX hXh hq hqa (hcut ▸ hqh) ?_
  intro l' n' hn' hl'
  have hRS := HighLock.resetSource hl' (by omega) ((cutTime_le hv (by omega) (by omega)).trans hjz)
  have hRS' := resetSources_iff.mp hRS
  obtain ⟨hR', c', jc, hjc, hc', hcs', hlc', -⟩ :=
    boundedHighSource_counted hv hnc hD hF2 hRS'.1 hRS'.2.1 hRS'.2.2
  rw [hPr]
  by_cases hsl : l'.slot ≤ l.slot
  · obtain ⟨v₀, e, p, rfl, hxe, hbe, hez, hon, -⟩ := hl
    exact rootsComparable_of_nodesComparable hv hnc hR' ⟨P, hP, hPr⟩
      (confirmation_resetSource_comparable hv hnc hD hAdm hb hxe hbe hez hon hRS hsl)
  · exact rootsComparable_of_common_ballot hcoh (ballotAbove_of_runExtends hv hnc hc' hlc').2
      (hprior c' jc (by omega) hc' (by omega))

/-- **`CarriedOn` from the base `b` in a drained run**, with the output premise trivial. The
remaining named inputs are the cast-frame finality for low outputs (`FGAtCastLow`), the walk
domain (P2, `ConfWalkDomain`), the walk anchor (P1, `ConfAnchor`) and the status final case. -/
theorem carriedOn_confLock_of_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b)
    (hFGLow : FGAtCastLow r g z b)
    (hDom : ConfWalkDomain r z (ConfLock r b z fun _ _ => True))
    (hAnc : ConfAnchor r z (ConfLock r b z fun _ _ => True))
    (hFin : StatusFinalCase r (ConfLock r b z fun _ _ => True) z) :
    CarriedOn r g z b z fun _ _ => True := by
  have hΔ := r.1.ΔAC_pos
  set σ := (g / (4 * r.1.ΔAC)).toNat + 1
  have hnet : NetService r g z := hD.2.2.2.1.1
  have hzH : z ≤ r.2.horizon := hD.2.2.2.2.2
  have hH := hD.2.2.1
  have hF := committeeHonestHalf_of_healthy_gst hv hH (g_le_ts_of_floor hΔ (le_refl σ))
  have hσ : ∀ l n, ConfLock r b z (fun _ _ => True) l n → σ ≤ l.slot :=
    fun l n hl => confLock_slot_floor hv hb hl
  obtain ⟨hC₀, hQg, hS⟩ := confLock_jointInputs hv hnc hD hb (fun _ _ => True)
  have hK := lockCarryCore_confLock hv hnc hnet hzH hH hF hσ hQg
    (fgAtCast_confLock_of_drained hv hnc hD hAdm hb hFGLow) hDom hAnc
  have hC := refinedCountedBefore_confLock hv hnc hD hb (P := fun _ _ => True)
  have hQz : ∀ l n, ConfLock r b z (fun _ _ => True) l n → r.2.cutTime n ≤ z := by
    intro l n hl
    obtain ⟨v, e, p, rfl, -, -, hez, -⟩ := hl
    exact hez
  have hBA := ballotAbove_of_joint_sources hv hnc (headRelay_of_drained hv hD) hC₀ hQg hS
    (resolvedRelay_of_drained hv hnc hD) (lockLineSampled_of_drained hv hD _) hK
  have hSt := statusCarryStep_confLock hv hnc hnet hzH hH hF hσ hQg hDom hAnc hC hFin
    (statusCoverLater_iff.mpr (statusCoverLater_of_drained hv hnc hD hQg hQz
      (fun l n hl _ => hBA l n hl)))
    (statusLineSampled_of_drained_cast hv hnc hD hC hQg)
    (statusFullRetained_of_drained hv hnc hD hAdm hC hQg)
  exact carriedOn_of_laterCarry hv hnc hD hAdm hb (laterCarry_of_steps hv hnc hD hb hK hSt)

/-- `CarriedOn` restricted to a smaller event window. -/
theorem CarriedOn.mono {g z lo hi lo' hi' : Time} {P : Node → Nat → Prop}
    (h : CarriedOn r g z lo hi P) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) : CarriedOn r g z lo' hi' P :=
  carriedOn_iff.mpr fun v e p x m hx h1 h2 hon hP =>
    carriedOn_iff.mp h v e p x m hx (lt_of_le_of_lt hlo h1) (h2.trans hhi) hon hP

/-- **The healed readers agree in a drained run** (`confirmedReads_compatible_of_healedQ` with
`carriedOn_confLock_of_drained` on both windows and `sameSlotConfirmationsComparable_of_drained`),
for a base `b ≤ d ≤ z` with `max g 0 + 10Δ ≤ b`. The named inputs are those of
`carriedOn_confLock_of_drained` and the pre-base tip coverage. -/
theorem healedReads_compatible_of_drained (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z b d : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop} (hAdm : Admissible ep r avail)
    (hb : max g 0 + 10 * r.1.ΔAC ≤ b) (hbd : b ≤ d) (hdz : d ≤ z)
    (hFGLow : FGAtCastLow r g z b)
    (hDom : ConfWalkDomain r z (ConfLock r b z fun _ _ => True))
    (hAnc : ConfAnchor r z (ConfLock r b z fun _ _ => True))
    (hFin : StatusFinalCase r (ConfLock r b z fun _ _ => True) z)
    {b' : Time} {P' : Node → Nat → Prop} (hb'b : b' ≤ b) (hE' : CarriedOn r g z b' b P')
    (hS' : PreSameSlotComparable r b' b z P' fun _ _ => True)
    (hPre : PreBaseTipCovered r g b z d (fun _ _ => True) b' P') {y w : V} {j k : Nat}
    (hyj : ReadyCut r y j) (hwk : ReadyCut r w k) (hj : d < r.2.cutTime j)
    (hk : d < r.2.cutTime k) (hjz : r.2.cutTime j ≤ z) (hkz : r.2.cutTime k ≤ z) :
    CompatibleNodes r (confirmedReadAtCut r y j) (confirmedReadAtCut r w k) := by
  have hCO := carriedOn_confLock_of_drained hv hnc hD hAdm hb hFGLow hDom hAnc hFin
  exact confirmedReads_compatible_of_healedQ hv hnc hD (effStatusCarried_of_drained hv hnc hD hAdm)
    (confirmationCarried_iff.mpr (hCO.mono hbd le_rfl))
    (hCO.mono le_rfl hdz)
    (sameSlotConfirmationsComparable_of_drained hv hnc hD
      (by linarith [le_max_left g 0, r.1.ΔAC_pos]) _)
    hb'b hbd hdz hE' hS' (fun _ _ _ _ _ _ _ _ _ => trivial) hPre hyj hwk hj hk hjz hkz


end Consensus.EpbsGoldilocks

end
