module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HealedWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PreBaseTip
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Older inputs of the healed read coverage

Inputs of `HealedReadCovers` (Healing/HealedRead) for a drained honest opening `B` with HEAD
unanimity, at a reader's later ready cut `k` past `d = ts(B.slot) + 6Δ`:

* `prebaseLock_carrier_of_drained`: a stored lock live past the opening's slot has a held
  origin confirmation of the reader, and when that confirmation is at or before the base
  `ts(B.slot) - 1`, the lock's target is below a `HealedQ` carrier. The lock is compatible
  with the opening (`locks_comparable_opening`), so below it (`prebase_lock_below_opening`),
  and the opening is below a carrier (`opening_carrier_of_batch_protection` at the batch
  protection `healed_opening_batch_heads`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **A pre-base origin of a live stored lock is below a healed carrier.** -/
theorem prebaseLock_carrier_of_drained (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) (unanimous : OpeningHeadUnanimous r B z)
    {y : V} {k : Nat} (hk : ReadyCut r y k) (hdk : slotStart r B.slot + 6 * r.1.ΔAC < r.2.cutTime k)
    (hkz : r.2.cutTime k ≤ z)
    {l : Lock} (hl : l ∈ (Reads.atCut r y k).node.ac.locks) (hexp : B.slot + 1 ≤ l.expiry) :
    ∃ i' < k, ∃ p w, ConfirmedEventAt r y i' p w l.slot ∧ RunExtends r l.target w ∧
      (evtTime r i' ≤ slotStart r B.slot - 1 →
        ∃ q, HealedQ r g (slotStart r B.slot - 1) z (fun _ _ => True) q ∧
          RunExtends r l.target q) := by
  have hv := hclean.1
  have hnc := hclean.2
  have : Nonempty V := ⟨y⟩
  have htime := proposed_evtTime hB.1
  have deadline' : slotStart r B.slot + 6 * r.1.ΔAC ≤ z := htime ▸ deadline
  have hBH := honestProposal_mem_honestBlocks hv hnc hB (proposed_slot_pos hB.1)
  have hkc : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  obtain ⟨i', hi', p, w, hsc, L, hL, -, hlL, hLw⟩ := lockOrigin_slotted_held_atCut hv k hkc l hl
  have hil : i' < r.2.events.length := lt_of_lt_of_le hi' hk.1
  have hon : r.2.point.HonestAt y (evtTime r i') :=
    fun hf => hkc.2 (r.2.point.faultyAt_mono (cutTime_le hv (Nat.succ_le_of_lt hi') hk.1) hf)
  have hconf : ConfirmedEventAt r y i' p w l.slot := by
    obtain ⟨e, he, ℓ, hℓ, h⟩ := slottedConfirmation_iff.mp hsc
    refine confirmedEventAt_iff.mpr ⟨e, he, ℓ, hℓ, ?_⟩
    rcases h with ⟨q, hq, hk, hs, hx⟩ | ⟨hm, U, hU, hx⟩
    · exact Or.inl ⟨q, hq, hk, hs, hx⟩
    · exact Or.inr ⟨hm.symm, U, hU, hx⟩
  refine ⟨i', hi', p, w, hconf, hlL.trans hLw, fun hbase => ?_⟩
  have cmp := locks_comparable_opening hclean hB margin deadline hD hAdm unanimous hkc hkz hl hexp
  have below := prebase_lock_below_opening hclean hBH hil hon (by linarith) hL hlL cmp
  have ready := readyAtOpening_iff.mp (readyAtOpening_of_drained hD) y k hk hdk hkz
  have prot := healed_opening_batch_heads hclean hB margin deadline hD unanimous
    (fun _ ready => openingBatchInputHeads_of_drained hclean hB margin deadline hD hAdm unanimous
      ready (liveLockOrigins_of_drained hclean hB margin deadline hD hAdm unanimous ready))
    y ready
  obtain ⟨q, hq, hBq⟩ := opening_carrier_of_batch_protection hclean hD hBH deadline' ready prot
  exact ⟨q, hq, runExtends_trans below hBq⟩

end Consensus.EpbsGoldilocks

end
