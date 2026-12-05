module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Lemmas.Model.Laws

/-! # Post-reset fast locks lie on `P`'s line, with same-slot comparability from the run

`postResetFastOnCarrier_of_joint` with `SameSlotComparable` discharged from `NetService` by the
same-slot comparison of joint locks (`jointLocks_sameSlot_of_netService`). The one remaining named
input is the AC carry step (`LockCarryStep`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Post-reset fast locks lie on `P`'s line** in a drained run, from the committee fault bound
at the floor, a vote for `P`, the persistence of `P`'s line and the AC carry step. -/
theorem postResetFastOnCarrier_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : LockCarryStep r (resetHeight r g) (JointLock r ((g / (4 * r.1.ΔAC)).toNat + 3)))
    (hVoted : CarriedBallot r P z) (hLine : BallotsOnLine r P) :
    PostResetFastOnCarrier r g P :=
  postResetFastOnCarrier_of_joint hv hnc hD hP hF
    (sameSlotComparable_iff.mpr (jointLocks_sameSlot_of_netService hv hnc hD.2.2.2.1.1 hF
      (g_le_floor g _ (by have := r.1.ΔAC_pos; linarith))))
    hK hVoted hLine

/-! ### The FG viability of a protected line, for H's G1/G3 persistence

The consumer form: under a drain to `z`, the line of a protected beacon `P` (G1: the revealed
block; G3: the carrier) is FG-viable at every honest cut no later than `z`, from a vote for `P` and
the persistence of `P`'s line among the honest ballots cast by `z`. Both inputs are bounded by
`z`, as stock bounds its votes (`tr.time i ≤ b`,
Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:43). -/

/-- **`P` is voted by `z`**: some honest ballot of a slot at least `P`'s, emitted by `z`, targets a
descendant of `P`. -/
def LineVotedBy (r : (epbsSystem ep V).Run) (P : Beacon (Fintype.card V)) (z : Time) : Prop :=
  ∃ a j, EmittedAt r a j ∧ r.2.cutTime (j + 1) ≤ z ∧ P.slot ≤ a.slot ∧ BallotAbove r P.root a

theorem lineVotedBy_iff {P : Beacon (Fintype.card V)} {z : Time} : LineVotedBy r P z ↔
    ∃ a j, EmittedAt r a j ∧ r.2.cutTime (j + 1) ≤ z ∧ P.slot ≤ a.slot ∧
      BallotAbove r P.root a := Iff.rfl

/-- **`P`'s line persists by `z`**: every honest ballot of a slot at least `P`'s, emitted by `z`,
targets a beacon comparable with `P`. -/
def LineKeptBy (r : (epbsSystem ep V).Run) (P : Beacon (Fintype.card V)) (z : Time) : Prop :=
  ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → P.slot ≤ a.slot →
    ∀ T ∈ HonestBlocks r, T.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) T P ∨ Goldilocks.Anc (HonestBlocks r) P T

theorem lineKeptBy_iff {P : Beacon (Fintype.card V)} {z : Time} : LineKeptBy r P z ↔
    ∀ a j, EmittedAt r a j → r.2.cutTime (j + 1) ≤ z → P.slot ≤ a.slot →
      ∀ T ∈ HonestBlocks r, T.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) T P ∨ Goldilocks.Anc (HonestBlocks r) P T := Iff.rfl

/-- **Honest attestations above the reset height name blocks on `P`'s line** before every cut no
later than `z`: each is sourced by a joint lock, held by then, whose counted ballot (emitted by `z`)
is on `P`'s line when the lock is not older than `P`, and which every later honest ballot, the vote
for `P` included, carries when it is (`ballotAbove_of_joint`). -/
theorem honestTargetsOnLine_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : LockCarryStep r (resetHeight r g) (JointLock r ((g / (4 * r.1.ΔAC)).toNat + 3)))
    (hVoted : LineVotedBy r P z) (hLine : LineKeptBy r P z) {k : Nat}
    (hk : k ≤ r.2.events.length) (hkz : r.2.cutTime k ≤ z) :
    HonestTargetsOnLineBefore r (resetHeight r g) P k := by
  have hcoh := heldBlocks_coherent hv hnc
  have hsub := honestBlocks_subset_held (r := r)
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  set σ := (g / (4 * r.1.ΔAC)).toNat + 3
  have hC := countedBefore_joint hv hF
  have hQg : ∀ l n, JointLock r σ l n → g ≤ 4 * r.1.ΔAC * l.slot := fun l n hl =>
    (g_le_floor g _ (by linarith)).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast jointLock_slot_ge hl) (by linarith))
  have hS : SameSlotComparable r (JointLock r σ) z :=
    sameSlotComparable_iff.mpr (jointLocks_sameSlot_of_netService hv hnc hD.2.2.2.1.1 hF
      (g_le_floor g _ (by linarith)))
  have hA := attSourcedByLock_joint hv (highSourceFloor_of hv hnc hD hF)
  have hcarry := ballotAbove_of_joint hv hnc hD hC hQg hS hA (resolvedRelay_of_drained hv hnc hD)
    (lockLineSampled_of_drained hv hD _) hK
  refine honestTargetsOnLineBefore_of_lines hcoh hA fun l n hn hl => ?_
  obtain ⟨c, jc, hjc, hc, hcs, hcl⟩ := countedBefore_iff.mp hC l n hl
  have hcz : r.2.cutTime (jc + 1) ≤ z :=
    (cutTime_le hv (by omega) (hn.trans hk)).trans ((cutTime_le hv hn hk).trans hkz)
  by_cases hs : P.slot ≤ l.slot
  · -- the counted ballot is on `P`'s line, and the lock's block below its target
    obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hcl
    have hcmp := comparable_of_anc_comparable (hcoh.1.mono hsub) hRT
      (hLine c jc hc hcz (hcs ▸ hs) T hT hTr)
    rw [rootsComparable_iff]
    intro X hX hXr Y hY hYr
    obtain rfl : R = X := hcoh.1 (hsub hR) hX (hRr.trans hXr.symm)
    obtain rfl : P = Y := hcoh.1 (hsub hP) hY hYr.symm
    exact hcmp.imp (fun h => h.mono hsub) (fun h => h.mono hsub)
  · -- the vote for `P` is later than the lock, so it carries it
    obtain ⟨a, ja, ha, haz, haP, haA⟩ := hVoted
    exact rootsComparable_of_common_ballot hcoh
      (hcarry l n hl a ja ha haz (by omega)) haA

/-- **`P`'s line is FG-viable at every honest cut no later than `z`** (`fg_line_viable_step` with
`honestTargetsOnLine_of_drained`): for H's G1/G3 persistence. -/
theorem lineViable_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : LockCarryStep r (resetHeight r g) (JointLock r ((g / (4 * r.1.ΔAC)).toNat + 3)))
    (hVoted : LineVotedBy r P z) (hLine : LineKeptBy r P z) (k : Nat)
    (hk : k ≤ r.2.events.length) (hkz : r.2.cutTime k ≤ z) :
    ∀ v, r.2.point.HonestAt v (r.2.cutTime k) →
      let st := (Reads.atCut r v k).node.fg
      ∀ W ∈ st.tree, st.Anc st.F W → st.Anc W P → resetHeight r g + 1 ≤ (st.σ W.root).h →
        W ∈ st.toFrame.viableTree st.tree :=
  fg_line_viable_step hv hD hP k hk
    (honestTargetsOnLine_of_drained hv hnc hD hP hF hK hVoted hLine hk hkz)

end Consensus.EpbsGoldilocks

end
