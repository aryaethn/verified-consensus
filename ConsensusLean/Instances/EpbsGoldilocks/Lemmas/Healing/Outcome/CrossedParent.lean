module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotDrained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotTick
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerStatusLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Viability
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.AcceptTime
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore

public section
namespace Consensus.EpbsGoldilocks

open Goldilocks FGProjection.RunCuts

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

private theorem lock_anc_proposal (hcoh : Coherent (HeldBlocks r))
    {L B : Beacon (Fintype.card V)} (hL : L ∈ HonestBlocks r) (hB : B ∈ HonestBlocks r)
    {l : Lock} (hLr : L.root = l.target.root) (h : RunExtends r l.target ⟨B.root, .pending⟩) :
    Anc (HonestBlocks r) L B := by
  have hinj := hcoh.1.mono (honestBlocks_subset_held (r := r))
  obtain ⟨F, -, hE⟩ := runExtends_iff.mp h
  have heq : l.target = ⟨L.root, l.target.status⟩ := by
    cases ht : l.target
    rw [ht] at hLr
    simp only [Node.mk.injEq, and_true]
    exact hLr.symm
  rw [heq] at hE
  obtain ⟨X, hX, hXr, hLX⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hinj hL hE
  exact hinj hX hB hXr ▸ hLX

/-- A drained report's low lock does not need to be recent relative to the proposal.
Its counted ballot is later than the reset seed and extends both lines. The lock
cannot be above the seed, which would place it above the reset height at its holder. -/
private theorem low_lock_anc_proposal [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u i j s k : Nat}
    {B L : Beacon (Fintype.card V)} {l : Lock} {x : V}
    (hd : DrainedAt ep r g aR u z) (hDB : DrainedAt ep r g aR B.slot z)
    {avail : PayloadId → Time → Prop} (hAdm : Relayed r avail)
    (hB : Proposed ep r i B) (hs : B.slot = s + 1) (hi : i = k + 1)
    (hBH : B ∈ HonestBlocks r) (hcut : HonestCut r (r.2.key B.proposer) i)
    (hy : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i)) (hz : evtTime r i ≤ z)
    (hj : j + 1 ≤ r.2.events.length) (hjz : evtTime r j ≤ z)
    (hx : r.2.point.HonestAt x (evtTime r j))
    (hl : JointLock r (u - 2) l (j + 1)) (hL : L ∈ (Reads.atCut r x (j + 1)).node.fg.tree)
    (hLr : L.root = l.target.root) (hlow : ¬ HighAt r (resetHeight r g) l.target.root) :
    Anc (HonestBlocks r) L B := by
  have hcoh := heldBlocks_coherent hv hnc
  have hhon := honestBlocks_subset_held (r := r)
  have hsub {v n} : (Reads.atCut r v n).node.fg.tree ⊆ HeldBlocks r :=
    fun _ h => mem_heldBlocks.mpr ⟨v, n, h⟩
  have hLH := store_subset_honestBlocks hv hj hx hL
  let σ := (g / (4 * r.1.ΔAC)).toNat + 3
  have hdpos : (0 : Time) < 4 * r.1.ΔAC := Int.mul_pos (by decide) r.1.ΔAC_pos
  have hF := committeeHonestHalf_of_healthy_gst hv hd.2.2.1 (g_le_floor g _ hdpos)
  have hg := gstSlot_add_le_of_drained hd
  rw [toNat_max_ediv g _ hdpos] at hg
  have hσ : σ ≤ u - 2 := by dsimp [σ]; omega
  obtain ⟨seed, n, hseed, hn, hnz, hns, -⟩ := highSeed_of_drained_held hv hnc hd hF
  obtain ⟨v, m, hm, hvm, S, hS, hSr, hSH⟩ := highAt_iff.mp (highLock_iff.mp hseed).2
  have hSHon := store_subset_honestBlocks hv hm hvm hS
  have hdr := hd.2.2.2.2.1
  have hdrB := hDB.2.2.2.2.1
  unfold drainTime at hdr hdrB
  have hk2 := ep.two_le_k
  have hseedB := runExtends_proposal_of_highLock hv hnc hDB hAdm hB hs hi hBH hcut hy hz
    (seatTarget_above_F hv hnc hDB hB hs hy hz) hseed hn hnz (by omega)
  obtain ⟨c, jc, hjc, hc, hcs, hAbove, -⟩ := countedBallot_joint hv (hF.mono hσ) hl
  have hls := jointLock_slot_ge hl
  have hjcz := (cutTime_le hv (a := jc + 1) (b := j + 1) (by omega) hj).trans hjz
  have hseedAbove := highCarry_at hv hnc hd hF (by omega) le_rfl seed n hseed hn hnz
    c jc hc hjcz (by omega)
  obtain ⟨L', hL', hL'r, T, hT, hTr, hLT⟩ := ballotAbove_iff.mp hAbove
  obtain ⟨S', hS', hS'r, T', hT', hT'r, hST⟩ := ballotAbove_iff.mp hseedAbove
  have hinj := hcoh.1.mono hhon
  rw [hinj hL' hLH (hL'r.trans hLr.symm)] at hLT
  rw [hinj hS' hSHon (hS'r.trans hSr.symm), hinj hT' hT (hT'r.trans hTr.symm)] at hST
  rcases Anc.total (hcoh.mono hhon) hLT hST with hLS | hSL
  · exact hLS.trans (lock_anc_proposal hcoh hSHon hBH hSr hseedB)
  · have hSL' := store_anc_of_held_anc hcoh (hSL.mono hhon) hL
    have hSx : S ∈ (Reads.atCut r x (j + 1)).node.fg.tree := by
      by_cases he : S = L
      · exact he ▸ hL
      · exact (hSL'.mem he).1
    have hrx := reachable_atCut (r := r) x (j + 1)
    have hσeq :=
      ProtocolBlocks.σ_eq_of_mem (reachable_atCut (r := r) v m) hrx hcoh.1 hsub hsub hS hSx
    rw [hσeq] at hSH
    exact (hlow (highAt_iff.mpr ⟨x, j + 1, hj, hx, L, hL, hLr,
      hSH.trans_le (Healing.h_le_of_store_anc hrx hSL')⟩)).elim

/-- A drained report crosses the signed parent of a later proposal once high fast
locks of its immediate predecessor slot are comparable, including the locks
in the exact attest-duty state. Neither low nor older high locks need that input. -/
theorem finalCrossedParent_of_nextSlotJoint {g aR z : Time}
    (next : ∀ i B, HealthyRun r g → DrainedAt ep r g aR B.slot z → HonestProposal r i B →
      0 < i → slotStart r B.slot ≤ z →
      ∀ l n, HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n →
        n ≤ r.2.events.length → r.2.cutTime n < slotStart r B.slot → l.slot + 1 = B.slot →
        NodesComparable r ⟨B.root, .pending⟩ l.target) : FinalCrossedParent r g aR z := by
  apply finalCrossedParent_of_strict_report_ancestry
  intro u x j q Φ E C _ i B run hd hx hrep hC hCE hheld hu _ hB hrelay hz
  let _ : Nonempty V := ⟨x⟩
  have hv := run.1.1
  have hnc := run.1.2
  obtain ⟨avail, hAdm⟩ := run.2.1
  have hj : j < r.2.events.length := by
    obtain ⟨e, he, -⟩ := hrep
    exact (isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1).1
  have hi := (List.getElem?_eq_some_iff.mp hB.1.1).1
  have hΔ := r.1.ΔAC_pos
  have htB := proposed_evtTime hB.1
  have hjB : evtTime r j < slotStart r B.slot := by linarith
  have hjz := hjB.le.trans hz
  have hus : u < B.slot := by
    by_contra! hle
    have h := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle)
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) hΔ.le)
    exact (not_lt.mpr h) (hu.trans_lt hjB)
  have hDB : DrainedAt ep r g aR B.slot z := by
    have hmono : slotStart r u ≤ slotStart r B.slot := hu.trans hjB.le
    obtain ⟨hfg, hg, hhealthy, hp, hdr, hhorizon⟩ := hd
    change g ≤ slotStart r u - r.1.ΔAC at hg
    refine ⟨hfg, ?_, hhealthy, hp, hdr.trans hus.le, hhorizon⟩
    change g ≤ slotStart r B.slot - r.1.ΔAC
    linarith
  have hBpos := proposed_slot_pos hB.1
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hBpos
  have hy : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := by
    rw [htB]
    exact fun hf => hB.2 (r.2.faultyAt_mono (le_add_of_nonneg_right hΔ.le) hf)
  have hi0 : 0 < i := by
    by_contra! hi0
    have hji : i + 1 ≤ j + 1 := by omega
    exact (not_le.mpr hjB) (htB ▸ cutTime_le hv hji hj)
  have hcut : HonestCut r (r.2.key B.proposer) i := ⟨hi.le, fun hf =>
    hy (r.2.faultyAt_mono (cutTime_le hv (Nat.le_succ i) hi) hf)⟩
  obtain ⟨l, hl, L, hL, hLr, hCL⟩ := report_jointLock hv hrep hx hC hCE
  have hLcut := (fgBeforeCall_tree_bounds (r := r) x j q).2 hL
  have hLH := store_subset_honestBlocks hv hj hx hLcut
  have hcoh := heldBlocks_coherent hv hnc
  have hhon := honestBlocks_subset_held (r := r)
  have hCtime := slotStart_le_of_held hv hj hheld
  have hCslot : C.slot < B.slot := by
    by_contra! hle
    have h := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle)
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) hΔ.le)
    exact (not_lt.mpr h) (hCtime.trans_lt hjB)
  refine ⟨hCslot, hCL.trans ?_⟩
  have hdpos : (0 : Time) < 4 * r.1.ΔAC := Int.mul_pos (by decide) hΔ
  have hslot : u ≤ (Family.params (Reads.atCut r x j)).slot (evtTime r j) := by
    have ht0 : 0 ≤ evtTime r j := (Int.mul_nonneg hdpos.le (Int.natCast_nonneg u)).trans hu
    have heq := ProtocolBlocks.slot_eq (Family.params (Reads.atCut r x j)) ht0
    change ((_ : Nat) : Int) = evtTime r j / (4 * r.1.ΔAC) at heq
    have hle : (u : Time) ≤ evtTime r j / (4 * r.1.ΔAC) :=
      (Int.le_ediv_iff_mul_le hdpos).mpr (by rw [mul_comm]; exact hu)
    exact_mod_cast heq.symm ▸ hle
  have hlu : JointLock r (u - 2) l (j + 1) := hl.mono (Nat.sub_le_sub_right hslot 2)
  have hBslot : B.slot = (B.slot - 1) + 1 := by omega
  have his : i = (i - 1) + 1 := by omega
  by_cases hhigh : HighAt r (resetHeight r g) l.target.root
  swap
  · exact low_lock_anc_proposal hv hnc hd hDB hAdm hB.1 hBslot his hBH hcut hy (htB.trans_le hz)
      hj hjz hx hlu hLcut hLr hhigh
  have hg := gstSlot_add_le_of_drained hd
  rw [toNat_max_ediv g _ hdpos] at hg
  have hσ : (g / (4 * r.1.ΔAC)).toNat + 3 ≤ u - 2 := by omega
  have hhl := highLock_iff.mpr ⟨hlu.mono hσ, hhigh⟩
  have hls : l.slot ≤ B.slot - 1 := jointLock_slot_le_of_cutTime hv hlu hj (by rwa [← hBslot])
  by_cases h2 : l.slot + 2 ≤ B.slot
  · exact lock_anc_proposal hcoh hLH hBH hLr (runExtends_proposal_of_highLock hv hnc hDB hAdm hB.1
      hBslot his hBH hcut hy (htB.trans_le hz)
      (seatTarget_above_F hv hnc hDB hB.1 hBslot hy (htB.trans_le hz)) hhl hj hjz h2)
  have hcmp := next i B run hDB hB hi0 hz l (j + 1) hhl hj hjB (by omega)
  rcases nodesComparable_iff.mp hcmp with h | h
  · have hinj := hcoh.1.mono hhon
    obtain ⟨F, -, hE⟩ := runExtends_iff.mp h
    obtain ⟨L', hL', hL'r, hBL⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, F, ∅⟩) hinj hBH hE
    rw [hinj hL' hLH (hL'r.trans hLr.symm)] at hBL
    have hLtime := slotStart_le_of_held hv hj hL
    have hle := (hBL.slot_le (hcoh.mono hhon)).1
    have h := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) hdpos.le
    exact ((not_lt.mpr h) (hLtime.trans_lt hjB)).elim
  · exact lock_anc_proposal hcoh hLH hBH hLr h

/-- A drained report crosses the actual signed parent of the later proposal. -/
theorem finalCrossedParent_of_run {g aR z : Time} : FinalCrossedParent r g aR z := by
  apply finalCrossedParent_of_nextSlotJoint
  intro i B run hd hB hi0 hz l n hhl hn hbefore hls
  have hv := run.1.1
  have hnc := run.1.2
  obtain ⟨avail, hAdm⟩ := run.2.1
  let _ : Nonempty V := ⟨r.2.key B.proposer⟩
  have htB := proposed_evtTime hB.1
  have hi := (List.getElem?_eq_some_iff.mp hB.1.1).1
  have hs : B.slot = l.slot + 1 := hls.symm
  have hpos : 0 < B.slot := by omega
  have hBH := honestProposal_mem_honestBlocks hv hnc hB hpos
  have hy : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := by
    rw [htB]
    exact fun hf => hB.2 (r.2.faultyAt_mono (le_add_of_nonneg_right r.1.ΔAC_pos.le) hf)
  have his : i = (i - 1) + 1 := by omega
  have hcut : HonestCut r (r.2.key B.proposer) i := ⟨hi.le, fun hf =>
    hy (r.2.faultyAt_mono (cutTime_le hv (Nat.le_succ i) hi) hf)⟩
  rcases jointLock_iff.mp (highLock_iff.mp hhl).1 with h |
    ⟨v, j, t, pre, post, rfl, he, hw, hds, hvt, hl, hf, _⟩
  · obtain ⟨-, v, hvn, hl, hf, -⟩ := honestFastLock_iff.mp h
    have hnext :=
      nextSlotFastCarry_of_drained hv hnc hd hAdm hB.1 hs his hBH hcut hy (htB.trans_le hz)
    exact nextSlotFastCarry_iff.mp hnext v n hn hvn hbefore l hl hf hls
  · have ht : r.2.cutTime (j + 1) = t := by simp only [Model.Run.cutTime, he]; rfl
    exact tickPreLock_comparable hv hnc hd hAdm hB.1 hs his hBH hcut hy (htB.trans_le hz)
      he hw hds hvt (ht ▸ hbefore) hl hf hls

end Consensus.EpbsGoldilocks
