module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.OpeningProtection
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.HealedCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusNoSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

private theorem preDrain_below_opening (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) (unanimous : OpeningHeadUnanimous r B z) :
    ∀ v j p m w, r.2.point.HonestAt v (evtTime r j) → resetCut r g < evtTime r j →
      evtTime r j ≤ slotStart r (drainTime ep r aR) → B.slot + 1 ≤ m + ep.k → m < B.slot →
      SlottedConfirmation r v j p m w → ∀ x,
      (x = w ∧ ¬ HighAt r (resetHeight r g) x.root ∨
        ∃ L : Lock, L.slot = m ∧ L ∈ (Reads.atCut r v (j + 1)).node.ac.locks ∧
          x = L.target ∧ RunExtends r L.target w) →
      RunExtends r x ⟨B.root, .pending⟩ := by
  intro v j p m w hon _ hpre hexp hm hw x horigin
  let _ : Nonempty V := ⟨v⟩
  have hv := hclean.1
  have hnc := hclean.2
  have hΔ := r.1.ΔAC_pos
  have h4 : (0 : Time) < 4 * r.1.ΔAC := by positivity
  have htime := proposed_evtTime hB.1
  have hs := proposed_slot_pos hB.1
  have hdr := hD.2.2.2.2.1
  have hz : evtTime r j ≤ z := by
    have ht := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hdr) h4.le
    change evtTime r j ≤ 4 * r.1.ΔAC * (drainTime ep r aR : Time) at hpre
    change evtTime r i = 4 * r.1.ΔAC * (B.slot : Time) at htime
    linarith only [ht, hpre, htime, deadline, hΔ]
  have hw' : ConfirmedEventAt r v j p w m := by
    obtain ⟨e, he, ℓ, hℓ, hreg | ⟨hslot, U, hU, hsel⟩⟩ := slottedConfirmation_iff.mp hw
    · exact confirmedEventAt_iff.mpr ⟨e, he, ℓ, hℓ, Or.inl hreg⟩
    · exact confirmedEventAt_iff.mpr ⟨e, he, ℓ, hℓ, Or.inr ⟨hslot.symm, U, hU, hsel⟩⟩
  obtain ⟨hj, q, hq, hqm, hconf⟩ := hw'.read hv
  have ht := tallyRead_timing hv hj hq
  rw [hqm] at ht
  obtain ⟨hml, W, hW, hWr⟩ : slotStart r m ≤ evtTime r j ∧
      ∃ W ∈ q.frame.tree, W.root = w.root := by
    rcases Compat.confirms_iff.mp hconf with ⟨hk, hres⟩ | ⟨hk, _, _, hres⟩
    · obtain ⟨W, hW, -, hWr, -⟩ := (Confirmation.deepest_spec hres).1.1
      exact ⟨by change 4 * r.1.ΔAC * (m : Time) ≤ _; linarith [(ht.1 hk).1], W, hW, hWr⟩
    · simp only [Confirmation.optimisticSelect] at hres
      split at hres
      · obtain ⟨W, hW, -, hWr, -⟩ := (Confirmation.deepest_spec hres).1.1
        exact ⟨(ht.2 hk).1, W, hW, hWr⟩
      · contradiction
  obtain ⟨W₀, hW₀, rfl⟩ := (tally_frame_retained r.2 hv v j hj q hq).2 hW
  have hpost : max g 0 + 10 * r.1.ΔAC < evtTime r j := by
    have hgk := gstSlot_add_le_of_drained hD
    have hgm : max g 0 ≤ slotStart r (m - 3) :=
      g_le_ts_of_floor hΔ (by omega : (max g 0 / (4 * r.1.ΔAC)).toNat + 1 ≤ m - 3)
    have hm3 : ((m - 3 : Nat) : Int) = (m : Int) - 3 := by omega
    simp only [slotStart, hm3, mul_sub] at hgm
    change 4 * r.1.ΔAC * (m : Int) ≤ evtTime r j at hml
    linarith only [hgm, hml, hΔ]
  obtain ⟨c, k, -, hc, hcs, hcz, hwc⟩ :=
    confirmation_honestSupporter hv hD le_rfl hw' hpost hz hon
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 (g_le_floor g _ h4)
  obtain ⟨L, n, hL, hn, hnz, hLs, -⟩ := highSeed_of_drained_held hv hnc hD hF
  have hLm : L.slot < m := by unfold drainTime at hdr; omega
  have source := hL.resetSource hn hnz
  have hLc := resetSource_below_ballot hv hnc hD hAdm source hc (hcz.trans hz) (hcs ▸ hLm)
  have hminus : slotStart r (B.slot - 1) = slotStart r B.slot - 4 * r.1.ΔAC := by
    have hcast : ((B.slot - 1 : Nat) : Int) = (B.slot : Int) - 1 := by omega
    simp only [slotStart, hcast, mul_sub, mul_one]
  have hg : g ≤ slotStart r (B.slot - 1) :=
    by linarith only [margin, htime, hminus, le_max_left g 0]
  have hg₀ : max g 0 ≤ slotStart r B.slot := by linarith only [margin, htime, hΔ]
  have hzf : slotStart r B.slot + 3 * r.1.ΔAC ≤ z := by linarith only [deadline, htime, hΔ]
  have hh : HealthyRun r g := ⟨hclean, ⟨avail, hAdm⟩, hD.2.2.1⟩
  obtain ⟨a, k', ha, has, hat, hak, -⟩ := final_anchor_seed_cast hh hD
    (honestProposal_mem_honestBlocks hv hnc hB hs) hs hg hg₀ hzf
    (fun a l ha has => final_anchor_casts_of_logged_casts hv (by linarith only [hzf, hΔ])
      ((openingHeadUnanimous_iff r B z).mp unanimous) ha has)
  have haz : r.2.cutTime (k' + 1) ≤ z := by
    change evtTime r k' ≤ z
    linarith only [hak, hzf, hΔ]
  have hLa := resetSource_below_ballot hv hnc hD hAdm source ha haz (has ▸ hLm.trans hm)
  have low {x : Node} (hxc : RunExtends r x c.target)
      (hX : ∃ X ∈ (Reads.atCut r v (j + 1)).node.fg.tree, X.root = x.root)
      (hlow : ¬ HighAt r (resetHeight r g) x.root) : RunExtends r x L.target := by
    rcases nodesComparable_iff.mp (nodesComparable_of_common hv hnc hxc hLc) with h | h
    · exact h
    · exact (hlow (highAt_of_runExtends hv hnc (highLock_iff.mp hL).2
        (s := L.target.status) (y := x) h (Nat.succ_le_of_lt hj) hon hX)).elim
  rcases horigin with ⟨rfl, hlow⟩ | ⟨K, hKm, hK, rfl, hKw⟩
  · exact hat ▸ runExtends_trans (low hwc ⟨W₀, hW₀, hWr⟩ hlow) hLa
  by_cases hhigh : HighAt r (resetHeight r g) K.target.root
  · have hgk := gstSlot_add_le_of_drained hD
    have hg : (g / (4 * r.1.ΔAC)).toNat ≤ (max g 0 / (4 * r.1.ΔAC)).toNat :=
      Int.toNat_le_toNat (Int.ediv_le_ediv h4 (le_max_left g 0))
    have hsrc : ResetSources r g z K (j + 1) := resetSources_iff.mpr
      ⟨highSourceLock_iff.mpr ⟨sourceLock_iff.mpr
        (Or.inr ⟨Nat.succ_le_of_lt hj, v, hon, hK, by omega⟩), hhigh⟩, Nat.succ_le_of_lt hj, hz⟩
    exact hat ▸ resetSource_below_ballot hv hnc hD hAdm hsrc ha haz (has ▸ hKm ▸ hm)
  · obtain ⟨X, hX, hXr⟩ :=
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (j + 1))).2.2.1 K hK
    exact hat ▸ runExtends_trans (low (runExtends_trans hKw hwc) ⟨X, hX, hXr⟩ hhigh) hLa

/-- A low pre-drain confirmation with a slot recent enough to leave a live lock is below the
opening. Its honest supporter extends both the confirmation and the high reset seed. -/
theorem preDrain_low (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) (unanimous : OpeningHeadUnanimous r B z) :
    ∀ v j p m w, r.2.point.HonestAt v (evtTime r j) → resetCut r g < evtTime r j →
      evtTime r j ≤ slotStart r (drainTime ep r aR) → B.slot + 1 ≤ m + ep.k → m < B.slot →
      SlottedConfirmation r v j p m w → ¬ HighAt r (resetHeight r g) w.root →
      CompatibleNodes r ⟨B.root, .pending⟩ w := by
  intro v j p m w hon hcut hpre hexp hm hw hlow
  exact Or.inr (preDrain_below_opening hclean hB margin deadline hD hAdm unanimous
    v j p m w hon hcut hpre hexp hm hw w (Or.inl ⟨rfl, hlow⟩))

/-- The target of a pre-drain lock is below the opening if the writer's end cut holds a lock
of its slot above it and below the logged result. A high written target is a reset source; a low
target is below the seed. The possibly vetoed suffix of the raw result is not carried. -/
theorem preDrain_lock_below_opening (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) (unanimous : OpeningHeadUnanimous r B z)
    {v : V} {j p : Nat} {w : Node} {l L : Lock}
    (hon : r.2.point.HonestAt v (evtTime r j)) (hcut : resetCut r g < evtTime r j)
    (hpre : evtTime r j ≤ slotStart r (drainTime ep r aR))
    (hexp : B.slot + 1 ≤ l.slot + ep.k) (hm : l.slot < B.slot)
    (hw : SlottedConfirmation r v j p l.slot w) (hLm : L.slot = l.slot)
    (hL : L ∈ (Reads.atCut r v (j + 1)).node.ac.locks)
    (hlL : RunExtends r l.target L.target) (hLw : RunExtends r L.target w) :
    RunExtends r l.target ⟨B.root, .pending⟩ :=
  runExtends_trans hlL (preDrain_below_opening hclean hB margin deadline hD hAdm unanimous
    v j p l.slot w hon hcut hpre hexp hm hw L.target (Or.inr ⟨L, hLm, hL, rfl, hLw⟩))

end Consensus.EpbsGoldilocks

end
