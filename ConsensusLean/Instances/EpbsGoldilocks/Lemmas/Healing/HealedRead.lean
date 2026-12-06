module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.OpeningRead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PreBaseTip
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OpeningHeads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The healed read point's `healed` conclusions

The three conclusions of `HealthyReadPoint.healed` (Statements/Healing.lean) for a drained
honest opening `B`, from `healed_read_of_healedQ` with its inputs supplied: the opening's HEAD
unanimity (`openingHeadUnanimous_of_drained`, from `finalOpeningHeads_of_drained`), the batch
protection at `d = ts(B.slot) + 6Δ` (`healed_opening_batch_heads`), the pre-base tip coverage at
the base `ts(B.slot) - 1` (`preBaseTipCovered_of_drained`) and the opening read
(`healed_opening_read_heads`). The remaining named inputs are the two raw-head coverage
families: `HealedReadCovers` (an earlier confirmed read at a later ready cut) and
`HealedOpeningCovers` (the opening at a ready read). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The opening's HEAD unanimity in a drained run** (`finalOpeningHeads_of_drained`). -/
theorem openingHeadUnanimous_of_drained (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) : OpeningHeadUnanimous r B z := by
  have htime := proposed_evtTime hB.1
  have hΔ := r.1.ΔAC_pos
  refine (openingHeadUnanimous_iff r B z).mpr ?_
  exact (finalOpeningHeads_of_drained g aR z).supply i B ⟨hclean, ⟨avail, hAdm⟩, hD.2.2.1⟩ hD hB
    (htime ▸ margin) (by rw [htime] at deadline; linarith)

/-- **Named input: an earlier confirmed read is covered at a later ready cut.** For a drained
honest opening `B` with `d = ts(B.slot) + 6Δ`: for ready cuts `j ≤ k` of one reader in `(d, z]`
whose confirmed tip at `j` is not its floor, the raw head at `k` covers that tip
(`HealedHeadCovers`). -/
def HealedReadCovers (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) (z : Time) :
    Prop :=
  ∀ y j k, j ≤ k → slotStart r B.slot + 6 * r.1.ΔAC < r.2.cutTime j → r.2.cutTime k ≤ z →
    ReadyCut r y j → ReadyCut r y k →
    confirmedReadAtCut r y j ≠ ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ →
    HealedHeadCovers r y k (confirmedReadAtCut r y j)

theorem healedReadCovers_iff {B : Beacon (Fintype.card V)} {z : Time} :
    HealedReadCovers r B z ↔
    ∀ y j k, j ≤ k → slotStart r B.slot + 6 * r.1.ΔAC < r.2.cutTime j → r.2.cutTime k ≤ z →
      ReadyCut r y j → ReadyCut r y k →
      confirmedReadAtCut r y j ≠ ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ →
      HealedHeadCovers r y k (confirmedReadAtCut r y j) :=
  Iff.rfl

/-- **Named input: the opening is covered at every ready read.** For a drained honest opening
`B` with `d = ts(B.slot) + 6Δ`: a reader ready at `t ∈ [d, z]` has its raw head at the end cut of
`t` covering `⟨B, PENDING⟩` (`HealedHeadCovers`). -/
def HealedOpeningCovers (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) (z : Time) :
    Prop :=
  ∀ y t, slotStart r B.slot + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
    HealedHeadCovers r y (((epbsSystem ep V).trace r).endCut t) ⟨B.root, .pending⟩

theorem healedOpeningCovers_iff {B : Beacon (Fintype.card V)} {z : Time} :
    HealedOpeningCovers r B z ↔
    ∀ y t, slotStart r B.slot + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
      HealedHeadCovers r y (((epbsSystem ep V).trace r).endCut t) ⟨B.root, .pending⟩ :=
  Iff.rfl

/-- **The `healed` conclusions of the healed read point**, in the shape of
`HealthyReadPoint.healed`, given the two raw-head coverage families for every drained honest
opening (`HealedReadCovers`, `HealedOpeningCovers`). -/
theorem healthyReadPoint_healed
    (covers : ∀ (r : (epbsSystem ep V).Run) g a i B z, CleanRun r →
      (∃ avail, Admissible ep r avail) → HonestProposal r i B → DrainedAt ep r g a B.slot z →
      max g 0 + 4 * r.1.ΔAC ≤ evtTime r i → evtTime r i + 6 * r.1.ΔAC ≤ z →
      HealedReadCovers r B z ∧ HealedOpeningCovers r B z) :
    ∀ (r : (epbsSystem ep V).Run) g a i B z, CleanRun r → (∃ avail, Admissible ep r avail) →
      HonestProposal r i B → DrainedAt ep r g a B.slot z → HealedFrom r B.slot z →
      max g 0 + 4 * r.1.ΔAC ≤ evtTime r i → evtTime r i + 6 * r.1.ΔAC ≤ z →
      (∀ y w j k, evtTime r i + 6 * r.1.ΔAC < r.2.cutTime j →
        evtTime r i + 6 * r.1.ΔAC < r.2.cutTime k → r.2.cutTime j ≤ z → r.2.cutTime k ≤ z →
        ReadyCut r y j → ReadyCut r w k →
        CompatibleNodes r (confirmedReadAtCut r y j) (confirmedReadAtCut r w k)) ∧
      (∀ y j k, j ≤ k → evtTime r i + 6 * r.1.ΔAC < r.2.cutTime j → r.2.cutTime k ≤ z →
        ReadyCut r y j → ReadyCut r y k →
        RunExtends r (confirmedReadAtCut r y j) (confirmedReadAtCut r y k)) ∧
      ∀ y t, evtTime r i + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
        RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y t) := by
  intro r g a i B z hclean hadm hB hD _ margin deadline
  obtain ⟨avail, hAdm⟩ := hadm
  have : Nonempty V := ⟨r.2.key B.proposer⟩
  have htime := proposed_evtTime hB.1
  have unanimous := openingHeadUnanimous_of_drained hclean hB margin deadline hD hAdm
  have hBH := honestProposal_mem_honestBlocks hclean.1 hclean.2 hB (proposed_slot_pos hB.1)
  have batch := healed_opening_batch_heads hclean hB margin deadline hD unanimous fun _ ready =>
    openingBatchInputHeads_of_drained hclean hB margin deadline hD hAdm unanimous ready
      (liveLockOrigins_of_drained hclean hB margin deadline hD hAdm unanimous ready)
  have pre := preBaseTipCovered_of_drained hclean hD hBH batch (readyAtOpening_of_drained hD)
  obtain ⟨hRead, hOpen⟩ := covers r g a i B z hclean ⟨avail, hAdm⟩ hB hD margin deadline
  exact healed_read_of_healedQ hclean hB margin deadline hD hAdm pre
    ⟨healedReadCovers_iff.mp hRead, healedOpeningCovers_iff.mp hOpen⟩
    fun y t hdt htz hy _ => healed_opening_read_heads hclean hB margin deadline hD hAdm unanimous
      (healedOpeningCovers_iff.mp hOpen) y t (htime ▸ hdt) htz hy

end Consensus.EpbsGoldilocks

end
