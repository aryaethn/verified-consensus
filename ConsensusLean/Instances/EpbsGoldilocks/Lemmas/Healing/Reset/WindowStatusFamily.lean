module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.WindowStatusCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SlowCarryWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowConfDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The window status step for the written locks: family inputs

The status step's family-specific inputs over `WrittenAny r B.slot z` in the frame window with
the seed `B`, `z = ts N + 2Δ`: the finalized case (`olderFast_statusFinalCase_of_seed`, whose
counted ballot comes from `writtenAny_counted`), and step D with the slow targets in the
proposer's frame discharged (`slowTargetInProposerFrame_of_window`). -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The window floor facts from the seed**: `1 ≤ B.slot`, the GST before `ts(B.slot − 1)` and
`ts(B.slot)`, and the committee bound from `B.slot`. -/
theorem seedFloor_of_window {g : Time} {s₀ : Nat} (hh : HealthyRun r g)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) {B : Beacon (Fintype.card V)}
    (hBs₀ : s₀ ≤ B.slot) [Nonempty V] :
    1 ≤ B.slot ∧ g ≤ 4 * r.1.ΔAC * (B.slot - 1 : Nat) ∧ g ≤ 4 * r.1.ΔAC * B.slot ∧
      CommitteeHonestHalf r B.slot := by
  have hΔ := r.1.ΔAC_pos
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hg' : max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * s₀ := hg
  have h0 := le_max_right g 0
  have hgm := le_max_left g 0
  have hσ1 : 1 ≤ B.slot := by
    by_contra h
    have hs : s₀ = 0 := by omega
    rw [hs] at hg'
    simp only [Nat.cast_zero, mul_zero] at hg'
    linarith
  have h1 : 4 * r.1.ΔAC * (s₀ : Int) ≤ 4 * r.1.ΔAC * (B.slot : Int) := hmono hBs₀
  have hsub : ((B.slot - 1 : Nat) : Int) = (B.slot : Int) - 1 := by omega
  have hgσ : g ≤ 4 * r.1.ΔAC * (B.slot - 1 : Nat) := by
    rw [hsub]; linarith
  have hgσ' : g ≤ 4 * r.1.ΔAC * B.slot := by linarith
  exact ⟨hσ1, hgσ, hgσ', committeeHonestHalf_of_healthy_gst hh.1.1 hh.2.2 hgσ'⟩

/-- **The finalized case of the status step for the written locks** (`StatusFinalCase` over
`WrittenAny r B.slot z`, `z = ts N + 2Δ`): `olderFast_statusFinalCase_of_seed` with the counted
ballot of `writtenAny_counted`, of the lock's slot, at least `B.slot`, emitted by `z` hence of slot
at most `N`. -/
theorem statusFinalCase_writtenAny {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B) :
    StatusFinalCase r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC) := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  obtain ⟨hσ1, hgσ, -, hCH⟩ := seedFloor_of_window hh hg hBs₀
  refine olderFast_statusFinalCase_of_seed hh hnet hb hW hg le_rfl hB (by omega) hBs₀ hcasts
    le_rfl fun L n hL => ?_
  obtain ⟨-, a, j, hjn, ha, has, hla, -, hah⟩ :=
    writtenAny_counted hv hnc hnet hb hh.2.2 hCH hσ1 hgσ hL
  refine ⟨a, j, ha, has, has ▸ hL.2.1, ?_, hah, hla⟩
  -- emitted by `z = ts N + 2Δ`, so of slot at most `N`
  have hjz : r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC :=
    (cutTime_le hv (by omega) hL.2.2.1).trans hL.2.2.2
  have ht := (emittedAt_time hv ha).1
  by_contra hlt
  have hN : (N : Int) + 1 ≤ a.slot := by exact_mod_cast (show N + 1 ≤ a.slot by omega)
  have := mul_le_mul_of_nonneg_left hN (show (0 : Int) ≤ 4 * r.1.ΔAC by linarith)
  change r.2.cutTime (j + 1) ≤ 4 * r.1.ΔAC * (N : Int) + 2 * r.1.ΔAC at hjz
  linarith

/-- **The older slow-lock carry in a frame window** (`olderSlowCarry_of_window`) with the slow
targets in the proposer's frame from the seed (`slowTargetInProposerFrame_of_window`). -/
theorem olderSlowCarry_of_window_seed {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hb : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hmargin :
      ({v | r.2.point.HonestAt (r.2.key v) r.2.horizon} : Set (Fin (Fintype.card V)))ᶜ.ncard <
        2 * ((2 * Fintype.card V + 2) / 3) - Fintype.card V)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B) (hBs₀ : s₀ ≤ B.slot)
    (hcasts : HeadsTargetProposal r B)
    (hDom : ConfWalkDomainPending r (slotStart r N + 2 * r.1.ΔAC)
      (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC)))
    (hAnc : ConfAnchorPendingNode r (slotStart r N + 2 * r.1.ΔAC)
      (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC)))
    (hSt : StatusCarryStepIH r (WrittenAny r B.slot (slotStart r N + 2 * r.1.ΔAC))
      (slotStart r N + 2 * r.1.ΔAC))
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : HonestProposal r i C) (hCN : C.slot ≤ N)
    (hBC : B.slot + ep.k ≤ C.slot) :
    OlderSlowCarry r C :=
  olderSlowCarry_of_window hh hnet hb hW hg hmargin hB hBs₀ hcasts hDom hAnc hSt hC hCN hBC
    (slowTargetInProposerFrame_iff.mpr
      (slowTargetInProposerFrame_of_window hh hnet hb hW hg hB hBs₀ hcasts hC hCN hBC))

end Consensus.EpbsGoldilocks

end
