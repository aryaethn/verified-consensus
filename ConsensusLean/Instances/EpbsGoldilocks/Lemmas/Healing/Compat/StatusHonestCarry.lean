module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusDrained
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastThroughRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HonestCarry
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The status input for `honestCarry_of_lock` or `lockCarry_of_statusCarry`: a bounded high
source belongs to the mixed family, regardless of how its lock was written. -/
theorem refinedCarry_of_boundedHighSource (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail)
    {L : Lock} {n : Nat}
    (hL : HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z) :
    ∃ (Q : Lock → Nat → Prop) (n : Nat), Q L n ∧
      ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
        r.2.cutTime (j + 1) ≤ z → L.slot < c.slot →
        BallotAbove r L.target.root c → RunExtends r L.target c.target :=
  ⟨_, n, ⟨hL, hn, hnz⟩, statusCarry_all (statusCarryStep_of_drained_resetHigh hv hnc hD hAdm)⟩

/-- The high-status input of `honestCarry_of_slow_drained`. The regular source remains a source
at the weaker reset floor; its beacon carry follows from the same bounded mixed family. -/
theorem slowHighCarry_of_drained_resetHigh (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail)
    (hσ : (g / (4 * r.1.ΔAC)).toNat + 2 ≤ σ)
    {L : Lock} {n : Nat} (hL : SourceLock r σ L n) (hnz : r.2.cutTime n ≤ z)
    (hf : L.fast = false) :
    L.target.status ≠ .pending → HighAt r (resetHeight r g) L.target.root →
      ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
        RunExtends r L.target b.target := by
  intro hst hH b j hb hjz hlt
  rcases sourceLock_iff.mp hL with hJ | ⟨hn, v, hvn, hHeld, hLs⟩
  · have hf' : L.fast = true := by
      rcases jointLock_iff.mp hJ with hFast | ⟨-, -, -, -, -, -, -, -, -, -, -, hf', -⟩
      · obtain ⟨-, -, -, -, hfast, -⟩ := honestFastLock_iff.mp hFast
        exact hfast
      · exact hf'
    simp [hf] at hf'
  have hQ : HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n ∧
      n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z :=
    ⟨highSourceLock_iff.mpr ⟨sourceLock_iff.mpr (Or.inr ⟨hn, v, hvn, hHeld, hσ.trans hLs⟩), hH⟩,
      hn, hnz⟩
  exact statusCarry_all (statusCarryStep_of_drained_resetHigh hv hnc hD hAdm)
    L n hQ hst b j hb hjz hlt (ballotAbove_of_boundedHighSource hv hnc hD L n hQ hnz b j hb hjz hlt)

/-- PSP's high fast-lock ballot carry, including its PENDING case. -/
theorem honestCarry_of_boundedHighSource (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail)
    {L : Lock} {n s : Nat}
    (hL : HighSourceLock r ((g / (4 * r.1.ΔAC)).toNat + 2) (resetHeight r g) L n)
    (hn : n ≤ r.2.events.length) (hnz : r.2.cutTime n ≤ z) (hLs : L.slot < s)
    (hjz : ∀ c j, EmittedAt r c j → c.slot = s → r.2.cutTime (j + 1) ≤ z) :
    ∀ c j, EmittedAt r c j → c.slot = s →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → RunExtends r L.target c.target :=
  honestCarry_of_lock hv hnc hLs (fun c j hc hs _ =>
    ballotAbove_of_boundedHighSource hv hnc hD L n ⟨hL, hn, hnz⟩ hnz c j hc
      (hjz c j hc hs) (hs ▸ hLs)) hjz
    (fun _ => refinedCarry_of_boundedHighSource hv hnc hD hAdm hL hn hnz)

/-- PSP's drained slow-source carry, with the mixed family supplying the high-status case. -/
theorem honestCarry_of_slow_drained_resetHigh (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ)
    {L : Lock} {n : Nat} (hL : SourceLock r σ L n) (hnz : r.2.cutTime n ≤ z)
    (hf : L.fast = false) {s : Nat} (hLs : L.slot < s)
    (hjz : ∀ c j, EmittedAt r c j → c.slot = s → r.2.cutTime (j + 1) ≤ z) :
    ∀ c j, EmittedAt r c j → c.slot = s →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → RunExtends r L.target c.target := by
  have ha := resetCut_lt_of_isReset hD.2.2.2.1.2.1
  have hΔ : 0 < 4 * r.1.ΔAC := by linarith [r.1.ΔAC_pos]
  have hfloor : (g / (4 * r.1.ΔAC)).toNat + 2 ≤ σ := by
    have hq := Int.toNat_le_toNat (Int.ediv_le_ediv hΔ (le_max_left g 0))
    change 4 * r.1.ΔAC * ((((max g 0) / (4 * r.1.ΔAC)).toNat + 3 : Nat) : Time) < aR at ha
    have hb := (Int.le_ediv_iff_mul_le hΔ).mpr ((mul_comm _ _).trans_le ha.le)
    have hd := Int.toNat_le_toNat hb
    rw [Int.toNat_natCast] at hd
    omega
  exact honestCarry_of_slow_drained hv hnc hD hσ hL hnz hf hLs hjz
    (slowHighCarry_of_drained_resetHigh hv hnc hD hAdm hfloor hL hnz hf)

end Consensus.EpbsGoldilocks

end
