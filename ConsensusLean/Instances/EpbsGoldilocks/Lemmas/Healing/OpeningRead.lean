module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.OpeningBatch

/-! # The opening in every later confirmed read

The third conjunct of `healed_read_of_healedQ` (Outcome/ReadCoverage.lean): `healed_opening_read`
with the batch protection at `d = ts(B.slot) + 6Δ` from `healed_opening_batch_heads`, its input
supplied by `openingBatchInputHeads_of_drained` from the live-lock origins of each reader ready at
`d` (`liveLockOrigins_of_drained`, from the pre-drain origins `PreDrainOrigins`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The opening is in every later confirmed read**, from the pre-drain lock origins
(`PreDrainOrigins`) and the shared head-cover instance. -/
theorem healed_opening_read_heads (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedAt ep r g aR B.slot z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) (unanimous : OpeningHeadUnanimous r B z)
    (pre : PreDrainOrigins r g aR B)
    (head : ∀ y t, slotStart r B.slot + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
      HealedHeadCovers r y (((epbsSystem ep V).trace r).endCut t) ⟨B.root, .pending⟩) :
    ∀ y t, evtTime r i + 6 * r.1.ΔAC ≤ t → t ≤ z → ReadyRead ep r y t →
      RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y t) :=
  healed_opening_read hclean hB margin deadline hD hAdm unanimous
    (healed_opening_batch_heads hclean hB margin deadline hD unanimous fun _ ready =>
      openingBatchInputHeads_of_drained hclean hB margin deadline hD hAdm unanimous ready
        (liveLockOrigins_of_drained hclean hB margin deadline hD hAdm unanimous ready pre))
    head

end Consensus.EpbsGoldilocks

end
