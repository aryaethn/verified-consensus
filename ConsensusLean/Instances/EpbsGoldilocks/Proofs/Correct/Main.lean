module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Adequate
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Final
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealedSafe
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.HealthyLive
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Laws
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Nested
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.NonFraming
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Realizable
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepyLive
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.SleepySafe
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalParent
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Round
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Liveness
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety

public section

namespace Consensus.EpbsGoldilocks.Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Assemble the restricted-system theorem once its remaining behaviour rows hold. -/
theorem correct_of_rows (nonFraming : NonFraming ep V) (finalMonotone : FinalMonotone ep V)
    (finalAccountable : FinalAccountable ep V) (healthyLive : HealthyLive ep V)
    (sleepySafe : SleepySafe ep V) (sleepyLive : SleepyLive ep V) (healedSafe : HealedSafe ep V)
    (persists : Persists ep V) : EpbsGoldilocksCorrect (V := V) ep := by
  intro hfg htimeout
  exact ⟨⟨laws, contractAdmissible hfg htimeout, serves, nonFraming, nested, finalMonotone,
    finalAccountable, healthyLive, sleepySafe, sleepyLive, healedSafe, persists⟩,
    adequate, realizable hfg htimeout⟩

/-- Assemble the five AC rows, building the finalized liveness read from the
four fixed anchors and their proof-side suppliers. -/
theorem correct_of_readPoints (nonFraming : NonFraming ep V) (finalMonotone : FinalMonotone ep V)
    (finalAccountable : FinalAccountable ep V) (service : RegimeService ep V)
    (localRead : LocalReadPoint ep V) (sleepy : SleepyLayer1 ep V)
    (sleepyRead : SleepyReadInputs ep V)
    (healthy : HealthyReadPoint ep V) (outage : OutageReadPoint ep V)
    (proposalHeight : ∀ (r : (epbsSystem ep V).Run), CleanRun r → ∀ lo hi M top J,
      FrameWindow r lo hi M top J → ∀ i B, Proposed ep r i B →
      lo ≤ evtTime r i → evtTime r i ≤ hi →
      let y := r.2.key B.proposer
      r.2.point.HonestAt y (evtTime r i) →
      (r.2.point.faultyAt (evtTime r i)).card <
        2 * (Family.params (Reads.atCut r y i)).toParams.fg.q - Fintype.card V →
      ∃ p e o, (eventLog r y i)[p]? = some e ∧
        e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) ∧
        let pre := fgBeforeCall r y i p
        let post := fgBeforeCall r y i (p + 1)
        pre.hmax - 1 ≤ (post.σ B.root).h ∧ pre.hj < (post.σ B.root).h)
    (reportFollow : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
        Goldilocks.Anc (HonestBlocks r) B R ∧
        ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
        ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
          e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
        slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
        ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
          Goldilocks.Anc (HonestBlocks r) R D)
    (healAfterReset : ∀ (r : (epbsSystem ep V).Run) g a u z,
      CleanRun r → (∃ avail, Admissible ep r avail) → DrainedAt ep r g a u z → HealedFrom r u z)
    (healthyService : ∀ (r : (epbsSystem ep V).Run) g z, HealthyRun r g → z ≤ r.2.horizon →
      NetService r g z ∧ CatchRun r g (2 * r.1.ΔAC) ∧
        ∀ y i, r.2.point.HonestAt y (evtTime r i) → RestartAt r y i → evtTime r i ≤ z →
          evtTime r i ≤ max g 0)
    (own : ∀ (r : (epbsSystem ep V).Run) g a z, FinalAnchorOwnAccept r g a z)
    (cover : ∀ (r : (epbsSystem ep V).Run) g a z, FinalAnchorReportCover r g a z)
    (cross : ∀ (r : (epbsSystem ep V).Run) g a z, FinalCrossedParent r g a z)
    (unan : ∀ (r : (epbsSystem ep V).Run) g a z, FinalOpeningHeads r g a z)
    (origin : ∀ (r : (epbsSystem ep V).Run) g a z, FinalOpeningOrigin r g a z)
    (line : ∀ (r : (epbsSystem ep V).Run) g a z, FinalOpeningLine r g a z)
    (gapTwo : ∀ (r : (epbsSystem ep V).Run) g a z, FinalGapTwoInputs r g a z)
    (parentLine : ∀ (r : (epbsSystem ep V).Run) g a z, FinalParentLine r g a z) :
    EpbsGoldilocksCorrect (V := V) ep := by
  intro hfg htimeout
  have reset := resetHealBudgetSupply_of_rise proposalHeight reportFollow healthyService
  have seed (r : (epbsSystem ep V).Run) g a z : FinalAnchorSeed r g a z := by
    rw [finalAnchorSeed_iff]
    intro j Q i B run
    have hs := finalAnchorSeed_of_suppliers (cover r g a z) (cross r g a z)
      (unan r g a z).supply (origin r g a z).supply
      (fun u dr => healAfterReset r g a u z run.1 run.2.1 dr) (line r g a z).supply
    exact (finalAnchorSeed_iff r g a z).mp hs j Q i B run
  exact correct_of_rows nonFraming finalMonotone finalAccountable
    (healthyLive_of_anchor_steps htimeout reset healAfterReset healthy localRead own seed
      (fun r g a z => finalParentTransfer_of_line r (gapTwo r g a z) (parentLine r g a z))
      finalProposalRows (fun r g a z =>
        finalCloseRows_of_report_cover r (cover r g a z) (cross r g a z)
          (unan r g a z) (line r g a z)))
    (sleepySafe_of (SleepyRowInputs.of_layer1 sleepy service))
    (sleepyLive_of (SleepyRowInputs.of_layer1 sleepy service) sleepyRead)
    (healedSafe_of_readPoint htimeout reset healAfterReset healthy localRead)
    (persists_of_outageReadPoint service outage)
    hfg htimeout

/-- The early optimistic beacon read is independent of the five correctness rows. -/
theorem optimisticBeacon
    (hs0 : ∀ (r : (epbsSystem ep V).Run) avail i b, OptCtx ep r avail i b → 0 < b.slot)
    (hFLC : ∀ (r : (epbsSystem ep V).Run) avail i b, OptCtx ep r avail i b →
      CommitteeHonestHalf r (b.slot - ep.k) ∧ NextSlotFastCarry r b ∧
      ∃ H, SeedCarry r H (b.slot - ep.k) b ∧
        ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
          r.2.cutTime n < slotStart r b.slot →
          ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = true →
            b.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ b.slot →
            HighAt r H l.target.root → RunExtends r l.target ⟨b.root, .pending⟩)
    (hslow : ∀ (r : (epbsSystem ep V).Run) avail i b, OptCtx ep r avail i b → ∀ v,
      ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
      Batch.AwakeJoined ep r v (4 * r.1.ΔAC * b.slot) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
      ∀ l ∈ (Reads.atCut r v (((epbsSystem ep V).trace r).endCut
        (4 * r.1.ΔAC * b.slot - 1))).node.ac.locks, l.fast = false → b.slot ≤ l.expiry →
        NodesComparable r ⟨b.root, .pending⟩ l.target)
    (hline : ∀ (r : (epbsSystem ep V).Run) avail i b, OptCtx ep r avail i b → ∀ v,
      ReadyRead ep r v (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
      Batch.AwakeJoined ep r v (4 * r.1.ΔAC * b.slot) (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
      ∀ g a, DrainedAt ep r g a b.slot (4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC) →
      ∀ u, 4 * r.1.ΔAC * b.slot ≤ u → u < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC →
      HonestTargetsOnLineBefore r (resetHeight r g) b (((epbsSystem ep V).trace r).endCut u) ∧
      (b ∈ (localAt ep r v u).node.fg.tree →
        resetHeight r g + 1 ≤ ((localAt ep r v u).node.fg.σ b.root).h) ∧
      (b ∈ (localAt ep r v u).node.fg.tree →
        (localAt ep r v u).node.fg.Anc (localAt ep r v u).node.fg.F b)) :
    Batch.OptimisticBeacon (V := V) ep :=
  optimisticBeacon_of_inputs ep hs0 hFLC hslow hline

end Consensus.EpbsGoldilocks.Correct

end
