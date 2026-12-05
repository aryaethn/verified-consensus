module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastRows
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.FGLine
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
import Mathlib.Tactic.Ring

/-! # The opening's line at its six-delay read, from the unanimous opening heads

`highTargetsOnLine_of_heads`: at an honest opening `Q` after a drain, if every honest HEAD of slot
`Q.slot` targets `⟨Q, PENDING⟩` (FinalHeight's `FinalOpeningHeads`), the honest attestations above
the reset height released before a cut by `ts(Q) + 6Δ` name blocks on `Q`'s line. Every high joint
lock of such a cut is comparable with `Q` (`rootsComparable_high`): an older one is carried by a
vote for `Q` (a horizon-honest seat's unanimous cast, `final_anchor_seed_cast`); a newer one has
its counted ballot, of slot `Q.slot` or `Q.slot + 1` since it is cast before `ts(Q + 2)`, above
`⟨Q, PENDING⟩` (unanimity, and `nextSlotBallot_above_of_pending_casts` for the next slot). This is
the read in `Report/RegularRead.lean`, stated for the cuts of the opening's read. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

set_option backward.isDefEq.respectTransparency false in
/-- **The opening's line covers the high targets by its six-delay read** (the body of
FinalHeight's `FinalOpeningLine.supply`, from `FinalOpeningHeads.supply`'s conclusion `hun`). -/
theorem highTargetsOnLine_of_heads {g a z : Time} {j : Nat} {Q : Beacon (Fintype.card V)}
    (hh : HealthyRun r g) (hD : DrainedAt ep r g a Q.slot z) (hQ : HonestProposal r j Q)
    (hgQ : max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot)
    (hz6 : slotStart r Q.slot + 6 * r.1.ΔAC ≤ z)
    (hun : ∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
      e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
      v.slot = Q.slot → evtTime r k ≤ z → v.target = ⟨Q.root, .pending⟩) :
    ∀ K ≤ r.2.events.length, r.2.cutTime K ≤ slotStart r Q.slot + 6 * r.1.ΔAC →
      HighTargetsOnLine r (resetHeight r g) Q K := by
  intro K hK hKt
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hs : 0 < Q.slot := proposed_slot_pos hQ.1
  have hminus : slotStart r (Q.slot - 1) = slotStart r Q.slot - 4 * r.1.ΔAC := by
    have hcast : ((Q.slot - 1 : Nat) : Int) = (Q.slot : Int) - 1 := by omega
    simp only [slotStart, hcast, mul_sub, mul_one]
  have hg : g ≤ slotStart r (Q.slot - 1) := by
    linarith only [hminus, hgQ, le_max_left g 0]
  have hg₀ : max g 0 ≤ slotStart r Q.slot := by linarith only [hgQ, hΔ]
  have hf : slotStart r Q.slot + 3 * r.1.ΔAC ≤ z := by linarith only [hz6, hΔ]
  have h5 : slotStart r Q.slot + 5 * r.1.ΔAC ≤ z := by linarith only [hz6, hΔ]
  have hcasts : ∀ c k, EmittedAt r c k → c.slot = Q.slot → c.target = ⟨Q.root, .pending⟩ :=
    fun _ _ hc hcs => final_anchor_casts_of_logged_casts hv
      (by linarith only [hf, hΔ] : slotStart r Q.slot + r.1.ΔAC ≤ z) hun hc hcs
  have hQH : Q ∈ HonestBlocks r := honestProposal_mem_honestBlocks hv hnc hQ hs
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  have hF := committeeHonestHalf_of_healthy_gst hv hh.2.2
    (g_le_floor g _ (by linarith only [hΔ]))
  have hFs := committeeHonestHalf_of_healthy_gst hv hh.2.2 (σ := Q.slot)
    ((le_max_left g 0).trans hg₀)
  have hKs := jointCarryStep_of_rowSources hv hnc (g := g)
    (fun _ _ _ hdr _ => castRowSources_of_drained hv hnc hdr)
  obtain ⟨c, k, hk, hcs, hct, hkt, hvoted⟩ := final_anchor_seed_cast hh hD hQH hs hg hg₀ hf hcasts
  have hkz : evtTime r k ≤ z := by linarith only [hkt, hf, hΔ]
  have hcr := congrArg Node.root hct
  have hNext := nextSlotBallot_above_of_pending_casts hv hnc hD hF hKs
    (fun c k hc _ _ hcs => hcasts c k hc hcs) hQH hs hg hf hk hkz hcs.ge hcs hcr h5 hvoted hFs
  have hinj := (heldBlocks_coherent hv hnc).1.mono (honestBlocks_subset_held (r := r))
  have hKz : r.2.cutTime K ≤ z := hKt.trans (by linarith only [hz6, hΔ])
  have hTL : HonestTargetsOnLineBefore r (resetHeight r g) Q K := by
    refine honestTargetsOnLineBefore_of_lines (heldBlocks_coherent hv hnc)
      (attSourcedByLock_high hv hnc (resetCut_le_horizon hD) (highSourceFloor_of hv hnc hD hF))
      fun l n hn hl => ?_
    refine rootsComparable_high hv hnc hD hQH hF hKs hvoted hl (hn.trans hK)
      ((cutTime_le hv hn hK).trans hKz) fun c' jc hc hcH hjc hcs' T hT hTr => ?_
    have hbefore : evtTime r jc < 4 * r.1.ΔAC * (Q.slot + 1 + 1 : Nat) := by
      have h1 : r.2.cutTime (jc + 1) ≤ r.2.cutTime K :=
        cutTime_le hv (by omega) hK
      change r.2.cutTime (jc + 1) < _
      rw [show 4 * r.1.ΔAC * ((Q.slot + 1 + 1 : Nat) : Time) =
          slotStart r Q.slot + 8 * r.1.ΔAC by
        simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]; ring]
      linarith only [h1, hKt, hΔ]
    have hsl := emittedAt_slot_le hv hc hbefore
    obtain ⟨F, -, hext⟩ := runExtends_iff.mp
      (hNext c' jc hc hcH (emittedAt_seated hv hc) hcs' hsl)
    obtain ⟨C, hC, hCr, hQC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hinj hQH hext
    obtain rfl : C = T := hinj hC hT (hCr.trans hTr.symm)
    exact Or.inr hQC
  exact (highTargetsOnLine_iff r _ Q K).mpr (honestTargetsOnLineBefore_iff.mp hTL)

/-- **`FinalOpeningLine` from `FinalOpeningHeads`** (`highTargetsOnLine_of_heads`, with the
opening's honest heads from `FinalOpeningHeads.supply` at `ts(Q) ≤ z`). -/
theorem finalOpeningLine_of_heads {g a z : Time} (hH : FinalOpeningHeads (r := r) g a z) :
    FinalOpeningLine (r := r) g a z := by
  refine ⟨fun j Q hh hD hQ hgQ hz6 => ?_⟩
  have hΔ := r.1.ΔAC_pos
  exact highTargetsOnLine_of_heads hh hD hQ hgQ hz6
    (hH.supply j Q hh hD hQ hgQ (by linarith only [hz6, hΔ]))

end Consensus.EpbsGoldilocks

end
