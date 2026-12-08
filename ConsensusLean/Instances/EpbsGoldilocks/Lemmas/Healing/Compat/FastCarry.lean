module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RegularSource
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SlotStartOwn
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The joint carry for high fast locks from any floor `σ ≤ slot(g) + 3`

The FAST branch of route (C) (adversarial checks §18): a high fast source lock of label at least
`slot(g) + 2` is carried by every later honest ballot cast by `z`
(`ballotAbove_of_high_fast_of_drained`).
The joint induction of `JointRun.highCarry_of_drained` (floor `slot(g) + 3`) runs unchanged from
any floor `σ` with `g ≤ ts σ` and `σ ≤ slot(g) + 3`: the attestation sources stay the high joint
locks of floor `slot(g) + 3` (`attSourcedByLock_high`), a subfamily of the carried family, and
the cast inputs (`castVoterCover_holds`, the attestation rows, the first transfer's locks) do not
depend on the floor beyond `g ≤ ts σ` and the committee bound from `σ`, which the drain's Healthy
regime gives (`committeeHonestHalf_of_healthy_gst`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A joint lock of a higher floor is a joint lock of a lower one. -/
theorem JointLock.mono {σ σ' : Nat} (hσ : σ ≤ σ') {l : Lock} {n : Nat} (h : JointLock r σ' l n) :
    JointLock r σ l n := by
  rcases jointLock_iff.mp h with h | ⟨v, j, t, pre, post, hn, he, hw, hds, hvH, hl, hf, hs⟩
  · obtain ⟨hn, v, hvn, hl, hf, hs⟩ := honestFastLock_iff.mp h
    exact jointLock_iff.mpr (Or.inl (honestFastLock_iff.mpr ⟨hn, v, hvn, hl, hf, hσ.trans hs⟩))
  · exact jointLock_iff.mpr (Or.inr ⟨v, j, t, pre, post, hn, he, hw, hds, hvH, hl, hf, hσ.trans hs⟩)

/-- A high joint lock of a higher floor is a high joint lock of a lower one. -/
theorem HighLock.mono {σ σ' H : Nat} (hσ : σ ≤ σ') {l : Lock} {n : Nat}
    (h : HighLock r σ' H l n) : HighLock r σ H l n :=
  highLock_iff.mpr ⟨(highLock_iff.mp h).1.mono hσ, (highLock_iff.mp h).2⟩

/-- The floor sits after `g`: `g ≤ ts σ` for `σ ≥ slot(g) + 1`. -/
theorem g_le_ts_of_floor {Δ g : Time} (hΔ : 0 < Δ) {σ : Nat}
    (hσ : (g / (4 * Δ)).toNat + 1 ≤ σ) : g ≤ 4 * Δ * σ := by
  have h := g_lt_slot_start g (4 * Δ) (by linarith)
  have hle : (((g / (4 * Δ)).toNat + 1 : Nat) : Int) ≤ (σ : Int) := by exact_mod_cast hσ
  have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : Int) ≤ 4 * Δ)
  linarith

/-- The high joint locks of floor `σ` held by `z`. -/
abbrev HighHeld (r : (epbsSystem ep V).Run) (σ H : Nat) (z : Time) : Lock → Nat → Prop :=
  fun l n => HighLock r σ H l n ∧ n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z

/-- **The attestation rows for the high joint locks of floor `σ`** (`castRowSources_of_drained`
from any floor after `g`). -/
theorem castRowSources_at (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hσ : (g / (4 * r.1.ΔAC)).toNat + 1 ≤ σ) :
    CastRowSources r g z (HighHeld r σ (resetHeight r g) z) := by
  apply castRowSources_iff.mpr
  intro l n hl P _ _ a j _ hjz hlt _ hSources _ q hq hqa hqh st hst hf hlo hhi hP hFP _
  obtain ⟨Q, hA, hCH, hLines⟩ := hSources
  have hσl := jointLock_slot_ge (highLock_iff.mp hl.1).1
  have hΔ := r.1.ΔAC_pos
  have hga : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) := by
    refine (g_le_ts_of_floor r.1.ΔAC_pos hσ).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact_mod_cast (show σ ≤ a.slot - 1 by omega)
  exact ⟨Q, hCH.countedBefore,
    cast_rows_of_slot_start_proposal hv hnc hD (slotStart_block_own hv)
      (countedHonest_iff.mp hCH) hA hq hqa hqh hjz
      (by omega) hga hst hf hlo hhi hP hFP hLines, hLines⟩

/-- **The first transfer's same-slot locks for the high joint locks of floor `σ`**
(`firstTransferLocks_high` from any floor after `g`). -/
theorem firstTransferLocks_at (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hF : CommitteeHonestHalf r σ)
    (hσ : (g / (4 * r.1.ΔAC)).toNat + 1 ≤ σ) :
    FirstTransferLocks r z (HighHeld r σ (resetHeight r g) z) := by
  refine firstTransferLocks_of_writers hv hnc hD hF (g_le_ts_of_floor r.1.ΔAC_pos hσ)
    (fun _ _ h => jointLock_slot_ge (highLock_iff.mp h.1).1) (fun _ _ h => h.2)
    (fun l n h => ?_)
  have hJ := (highLock_iff.mp h.1).1
  obtain ⟨v, j, q, x, hWr, -, hFW⟩ := jointLock_writer_fast hv hJ
  refine ⟨?_, v, j, q, x, hWr, hFW⟩
  rcases jointLock_iff.mp hJ with h | ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _⟩
  · obtain ⟨-, -, -, -, hf, -⟩ := honestFastLock_iff.mp h
    exact hf
  · exact hf

/-- **The cast cover for the high joint locks of floor `σ ≤ slot(g) + 3`**
(`castCover_of_voterCover` from any floor after `g`; the attestation sources stay the high joint
locks of floor `slot(g) + 3`, held by `z` inside the carried family). -/
theorem castCover_at (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hF : CommitteeHonestHalf r σ)
    (hσ : (g / (4 * r.1.ΔAC)).toNat + 1 ≤ σ) (hσ3 : σ ≤ (g / (4 * r.1.ΔAC)).toNat + 3) :
    CastCover r z (HighHeld r σ (resetHeight r g) z) := by
  refine castCover_iff.mpr ?_
  intro l n hl P hP hPr a j ha hjz hlt hlinesQ hprior hRH hRR q hq hqa hqh A hA st hst hf hlo
    hhi hPst hFP hnPF
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hg := g_le_ts_of_floor r.1.ΔAC_pos hσ
  have hJ := (highLock_iff.mp hl.1).1
  have hσl := jointLock_slot_ge hJ
  have hga : g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) :=
    hg.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show σ ≤ a.slot - 1 by omega))
      (by linarith))
  have hjl := emittedAt_lt_length hv ha
  have hF3 := hF.mono hσ3
  have hA₀ :=
    attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD hF3)
  have hlines : ∀ l' n', n' ≤ j →
      HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l' n' →
      RootsComparable r l'.target.root P.root :=
    fun l' n' hn' h => hlinesQ l' n' hn' ⟨h.mono hσ3, by omega,
      (cutTime_le hv (by omega) (by omega)).trans hjz⟩
  have hT := honestTargetsOnLineBefore_of_lines (heldBlocks_coherent hv hnc) hA₀ hlines
  have hPh : HighAt r (resetHeight r g) P.root := hPr ▸ (highLock_iff.mp hl.1).2
  obtain ⟨-, -, -, -, -, -, -, hAnch⟩ := castFrame_facts hv hq hqa
  have hb : eraseBlock P ∈ q.frame.tree := by rw [hf]; exact ⟨P, ⟨hPst, hFP⟩, rfl⟩
  have hFb := hAnch ⟨(eraseBlock P).root, .pending⟩ ⟨_, hb, rfl⟩
  refine ⟨castVoterCover_iff.mp (castVoterCover_holds hv hnc) aR u hD hF hg l n hJ hl.2.1
    hl.2.2 P hP hPr a j ha hjz hlt hprior hRH hRR q hq hqa hqh A hA (eraseBlock P) hb rfl hFb, ?_⟩
  exact castWalkDomain_iff.mp (castWalkDomain_of_drained hv hnc) aR u hD a j ha hjz hga q hq hqa
    hqh A hA st hst hf hlo hhi P hP hPst hFP hnPF
    ⟨l.slot, hlt, jointLock_held_early hv hnc hF hJ hP hPr⟩ hPh
    (castRowSources_iff.mp (castRowSources_at hv hnc hD hσ) l n hl P hP hPr a j ha hjz hlt hT
      ⟨_, hA₀, countedHonest_high hv hF3, hlines⟩ hPh q hq hqa hqh st hst hf hlo hhi hPst hFP
      hnPF)
    hT

/-- **The FG-free carry step for the high joint locks of floor `σ ≤ slot(g) + 3`**, in a drained
run with the committee bound from `σ` (`lockCarryCore_of_castCover`). -/
theorem lockCarryCore_at (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hF : CommitteeHonestHalf r σ)
    (hσ : (g / (4 * r.1.ΔAC)).toNat + 1 ≤ σ) (hσ3 : σ ≤ (g / (4 * r.1.ΔAC)).toNat + 3) :
    LockCarryCore r z (HighHeld r σ (resetHeight r g) z) :=
  lockCarryCore_of_castCover hv hnc
    (fgAtCast_of_sources hv hnc hD.2.2.1.2.1.1
      (attSourcedByLock_high hv hnc (resetCut_le_horizon hD)
        (highSourceFloor_of hv hnc hD (hF.mono hσ3)))
      (fun _ _ h hn hz => ⟨h.mono hσ3, hn, hz⟩) (fun _ _ hl => (highLock_iff.mp hl.1).2))
    (castCover_at hv hnc hD hF hσ hσ3)
    (castLockLine_of_firstTransfer hv hnc hF
      (fun _ _ h => jointLock_slot_ge (highLock_iff.mp h.1).1)
      (firstTransferLocks_at hv hnc hD hF hσ))

/-- **The joint carry from any floor `σ ≤ slot(g) + 3`**: every high joint lock of floor `σ`
held by `z` is carried by every later honest ballot cast by `z` (`highCarry_of_drained`'s
induction, `ballotAbove_of_joint_sources`, with `lockCarryCore_at`). -/
theorem highCarry_at (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hF : CommitteeHonestHalf r σ)
    (hσ : (g / (4 * r.1.ΔAC)).toNat + 1 ≤ σ) (hσ3 : σ ≤ (g / (4 * r.1.ΔAC)).toNat + 3) :
    ∀ l n, HighLock r σ (resetHeight r g) l n → n ≤ r.2.events.length → r.2.cutTime n ≤ z →
      ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → l.slot < b.slot →
        BallotAbove r l.target.root b := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hg := g_le_ts_of_floor r.1.ΔAC_pos hσ
  have hQg : ∀ l n, HighLock r σ (resetHeight r g) l n → g ≤ 4 * r.1.ΔAC * l.slot :=
    fun l n hl => hg.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast jointLock_slot_ge (highLock_iff.mp hl).1) (by linarith))
  have hS : SameSlotComparable r (HighLock r σ (resetHeight r g)) z :=
    sameSlotComparable_mono (fun l n hl => (highLock_iff.mp hl).1)
      (sameSlotComparable_iff.mpr (jointLocks_sameSlot_of_netService hv hnc hD.2.2.2.1.1 hF hg))
  intro l n hl hn hnz
  exact ballotAbove_of_joint_sources (Q := HighHeld r σ (resetHeight r g) z) hv hnc
    (headRelay_of_drained hv hD)
    (countedBefore_iff.mpr fun l n hl =>
      countedBefore_iff.mp (countedBefore_high hv hF) l n hl.1) (fun l n hl => hQg l n hl.1)
    (sameSlotComparable_mono (fun l n hl => hl.1) hS)
    (resolvedRelay_of_drained hv hnc hD) (lockLineSampled_of_drained hv hD _)
    (lockCarryCore_at hv hnc hD hF hσ hσ3) l n ⟨hl, hn, hnz⟩

/-- **A high fast source lock of label at least `slot(g) + 2` is carried by every later honest
ballot cast by `z`** (`highCarry_at` with floor `slot(g) + 2`; the committee bound from the
drain's Healthy regime, `committeeHonestHalf_of_healthy_gst`). -/
theorem ballotAbove_of_high_fast_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {L : Lock} {n : Nat}
    (hL : HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z) (hf : L.fast = true) :
    ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      BallotAbove r L.target.root b := by
  intro b j hb hbz hlt
  obtain ⟨hS, hH⟩ := highSourceLock_iff.mp hL
  have : Nonempty V := ⟨r.2.key b.signer⟩
  have hσ : (g / (4 * r.1.ΔAC)).toNat + 1 ≤ (g / (4 * r.1.ΔAC)).toNat + 2 := by omega
  exact highCarry_at hv hnc hD
    (committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_ts_of_floor r.1.ΔAC_pos hσ)) hσ
    (by omega)
    L n (highLock_iff.mpr ⟨hS.joint_of_fast hf, hH⟩) hn hnz b j hb hbz hlt

/-- **A high joint lock is comparable with `P`, from ballots of the slots after `P`'s only**
(`rootsComparable_high` without the ballots of `P`'s own slot). A lock of a slot after `P`'s is
above its counted ballot, of the lock's slot, which is kept on `P`'s line (`hkept`); a lock of
`P`'s slot or earlier is carried by a later ballot above `P` (`hVoted`, of a slot after `P`'s;
`highCarry_of_drained`), so it shares that ballot with `P`. For G4(b) conjunct 4, where the
honest ballots of `P`'s slot need not name `P`. -/
theorem rootsComparable_high_next (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    (hVoted : ∃ a j, EmittedAt r a j ∧ r.2.cutTime (j + 1) ≤ z ∧ P.slot + 1 ≤ a.slot ∧
      BallotAbove r P.root a)
    {l : Lock} {n : Nat}
    (hl : HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z)
    (hkept : ∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      jc < n → P.slot + 1 ≤ c.slot →
      ∀ T ∈ HonestBlocks r, T.root = c.target.root →
        Goldilocks.Anc (HonestBlocks r) T P ∨ Goldilocks.Anc (HonestBlocks r) P T) :
    RootsComparable r l.target.root P.root := by
  have hcoh := heldBlocks_coherent hv hnc
  have hsub := honestBlocks_subset_held (r := r)
  obtain ⟨c, jc, hjc, hc, hcs, hcl, hcH⟩ := countedBallot_joint hv hF (highLock_iff.mp hl).1
  by_cases hs : P.slot + 1 ≤ l.slot
  · obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hcl
    have hcmp := comparable_of_anc_comparable (hcoh.1.mono hsub) hRT
      (hkept c jc hc hcH hjc (hcs ▸ hs) T hT hTr)
    rw [rootsComparable_iff]
    intro X hX hXr Y hY hYr
    obtain rfl : R = X := hcoh.1 (hsub hR) hX (hRr.trans hXr.symm)
    obtain rfl : P = Y := hcoh.1 (hsub hP) hY hYr.symm
    exact hcmp.imp (fun h => h.mono hsub) (fun h => h.mono hsub)
  · obtain ⟨a, ja, ha, haz, haP, haA⟩ := hVoted
    exact rootsComparable_of_common_ballot hcoh
      (highCarry_of_drained hv hnc hD hF hK l n hl hn hnz a ja ha haz (by omega)) haA

end Consensus.EpbsGoldilocks

end
