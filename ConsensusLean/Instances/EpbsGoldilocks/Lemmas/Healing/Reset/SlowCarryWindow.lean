module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SlowLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposalAboveVotes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The older slow-lock carry in a frame window (step D)

`OlderSlowCarry` at an honest proposal `C` of the warm window: a slow lock held at an honest cut
before `ts(C)`, of slot in `[C.slot − k, C.slot − 2]`, is run-below `⟨C, PENDING⟩`. The lock is a
written lock of the window family (`slowLock_regular_writer`), of slot at least the seed's
(`B.slot + k ≤ C.slot`). The combined induction (`runExtends_writtenAny`) puts it below every
honest HEAD of the previous slot emitted by `ts(C)`, and the proposal follows those HEADs
(`proposal_above_of_prevSlot_votes`, step C), given the lock's target in the proposer's read
frame. The stock analogue is the proposal half of the Carry/Later induction
(Goldilocks/Lemmas/AC/Steps/Compatible/Later.lean). -/

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: a window slow lock's target in the proposer's read frame.** At the honest
proposal `C` (event `i`), the target of every slow lock held at an honest cut before `ts(C)`, of
slot in `[C.slot − k, C.slot − 2]`, names a block of the proposer's read frame of slot before
`C.slot` (two before when the target is FULL or EMPTY), or already extends `⟨C, PENDING⟩` (a
target strictly below the proposer's finalized block, which the frame does not hold). -/
def SlowTargetInProposerFrame (r : (epbsSystem ep V).Run) (i : Nat)
    (C : Beacon (Fintype.card V)) : Prop :=
  ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
    r.2.cutTime n < slotStart r C.slot →
    ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = false →
      C.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ C.slot →
      let L := proposalRead ep r i (r.2.key C.proposer) (slotStart r C.slot)
      (∃ D ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree, D.root = l.target.root ∧
        D.slot < C.slot ∧ (l.target.status ≠ .pending → D.slot + 1 < C.slot)) ∨
      RunExtends r l.target ⟨C.root, .pending⟩

theorem slowTargetInProposerFrame_iff {i : Nat} {C : Beacon (Fintype.card V)} :
    SlowTargetInProposerFrame r i C ↔
    ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r C.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = false →
        C.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ C.slot →
        let L := proposalRead ep r i (r.2.key C.proposer) (slotStart r C.slot)
        (∃ D ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree, D.root = l.target.root ∧
          D.slot < C.slot ∧ (l.target.status ≠ .pending → D.slot + 1 < C.slot)) ∨
        RunExtends r l.target ⟨C.root, .pending⟩ := Iff.rfl

/-- **The older slow-lock carry in a frame window.** In the frame window from `ts s₀` to
`z = ts N + 2Δ` (HealthyRun, NetService to `z ≤ horizon`, the warm margin and the FG margin), with
the seed `B` (honest, every HEAD of its slot targeting it, `s₀ ≤ B.slot`), an honest proposal `C`
with `B.slot + k ≤ C.slot ≤ N` carries the older slow locks (`OlderSlowCarry r C`), given the
named inputs of the combined induction over the written locks of floor `B.slot` (the walk domain,
the anchor and the status step) and the slow targets in the proposer's frame. -/
theorem olderSlowCarry_of_window {g : Time} {s₀ N M : Nat} {top : Prop}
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
    (hBC : B.slot + ep.k ≤ C.slot) (hframe : SlowTargetInProposerFrame r i C) :
    OlderSlowCarry r C := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  set z := slotStart r N + 2 * r.1.ΔAC with hzdef
  have hmono {u w : Nat} (huw : u ≤ w) : slotStart r u ≤ slotStart r w :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huw) (by linarith only [hΔ])
  have hsucc (u : Nat) : slotStart r (u + 1) = slotStart r u + 4 * r.1.ΔAC := by
    unfold slotStart; push_cast; ring
  -- the floor `σ = B.slot`: after the GST, with a half-honest committee
  have hσ1 : 1 ≤ B.slot := by
    by_contra h0
    have hB0 : B.slot = 0 := by omega
    have h1 := hmono hBs₀
    rw [hB0] at h1
    simp only [slotStart, Nat.cast_zero, mul_zero] at h1
    have := le_max_right g 0
    have hg' : max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * s₀ := hg
    linarith
  have hgσ : g ≤ 4 * r.1.ΔAC * (B.slot - 1 : Nat) := by
    have h1 := hmono hBs₀
    have h2 := hsucc (B.slot - 1)
    rw [show B.slot - 1 + 1 = B.slot by omega] at h2
    have := le_max_left g 0
    change g ≤ slotStart r (B.slot - 1)
    linarith
  have hgσ' : g ≤ 4 * r.1.ΔAC * B.slot := by
    change g ≤ slotStart r B.slot
    have := hmono (show B.slot - 1 ≤ B.slot by omega)
    exact hgσ.trans this
  have : Nonempty V := ⟨r.2.key C.proposer⟩
  have hCH := committeeHonestHalf_of_healthy_gst hv hh.2.2 hgσ'
  have hzH : z ≤ r.2.horizon := hb
  have hFG := fgAtCast_writtenAny hv hnc hW hh.1 hmargin hnet hzH hh.2.2 hCH hσ1 hgσ (hmono hBs₀)
    le_rfl
  have hCz : slotStart r C.slot ≤ z := by
    have := hmono hCN; linarith only [this, hΔ]
  -- the older slow locks
  refine olderSlowCarry_iff.mpr ?_
  intro v n hn hvn hnt l hl hslow hkl hl2
  have hkp : (Family.params (Reads.atCut r v n)).k = ep.k := rfl
  rw [hkp] at hkl
  have hσl : B.slot ≤ l.slot := by omega
  obtain ⟨w, j, q, x, hW', hkind, -⟩ := slowLock_regular_writer hv hn hvn hl hslow
  have hWA : WrittenAny r B.slot z l n :=
    ⟨⟨w, j, q, x, hW', fun h => absurd (hkind.symm.trans h) (by decide),
      fastWriter_iff.mpr fun _ hf => absurd hf (by simp [hslow])⟩, hσl, hn, hnt.le.trans hCz⟩
  have habove : ∀ a ja, EmittedAt r a ja → C.slot - 1 ≤ a.slot →
      r.2.cutTime (ja + 1) ≤ slotStart r C.slot → RunExtends r l.target a.target :=
    fun a ja ha hsa hcut => (runExtends_writtenAnyIH hv hnc hnet hzH hh.2.2 hCH hσ1 hgσ hFG hDom
      hAnc hSt l n hWA a ja ha (hcut.trans hCz) (by omega)).2
  rcases hframe v n hn hvn hnt l hl hslow (hkp ▸ hkl) hl2 with hD | hext
  · exact proposal_above_of_prevSlot_votes hh hnet hb hW hg le_rfl hB hBs₀ hcasts hC
      (show C.slot = C.slot - 1 + 1 by omega) hCN (by omega) hD habove
  · exact hext

end Consensus.EpbsGoldilocks

end
