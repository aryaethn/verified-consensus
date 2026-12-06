module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Adjacent
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadsAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalParent
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ParentHighRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.FinalParentLineRun
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Healing after the reset in a drained run

`ACHealing.heal_after_reset` (Milestones/Statements/Healing.lean:97) from one named input,
`AdjacentViews`: the adjacent proposal's own engine view (its accepting floor above the earlier
proposal, or that proposal viable in its proposal frame and comparable with its walk domain).
Honest HEADs of a post-drain proposal's slot target it (`heads_target_proposal_of_drained`,
lane A); the gap-two and later parent transfer follows from that (`finalParentTransfer_of_line`,
`finalGapTwoInputs_of_heads`, `finalParentLine_of_heads`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: the adjacent proposal's engine view.** For honest proposals `B` and `C` of
adjacent slots from the drained slot `u` on, with `ts(C.slot) + 6Δ ≤ z`, at `C`'s own accepting
call `p`: `B` is below the call store's finalized block, or `B` is in the viable tree of `C`'s
proposal frame at `ts(C.slot)` and every walk-domain node of that proposal walk is comparable with
`⟨B, PENDING⟩`. -/
def AdjacentViews (r : (epbsSystem ep V).Run) (u : Nat) (z : Time) : Prop :=
  ∀ i j B C, HonestProposal r i B → HonestProposal r j C → u ≤ B.slot →
    C.slot = B.slot + 1 → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
    ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r (r.2.key C.proposer) j))),
      (eventLog r (r.2.key C.proposer) j)[p]? = some e → e.cut = .fg (.block C true) →
      let y := r.2.key C.proposer
      let L := proposalRead ep r j y (slotStart r C.slot)
      let raw := Goldilocks.Node.frame L.node
      let Φ := eraseFrame raw
      let A := eraseState L.node.ac
      Goldilocks.Anc (HonestBlocks r) B (fgBeforeCall r y j p).F ∨
        B ∈ raw.viableTree raw.tree ∧
          (∀ x d, (AC.walk (Family.params L) A Φ (slotStart r C.slot) true).1.tallies.head?.bind
            Tally.walkDomain = some (x, d) →
            Extends Φ ⟨B.root, .pending⟩ x ∨ Extends Φ x ⟨B.root, .pending⟩)

theorem adjacentViews_iff {u : Nat} {z : Time} : AdjacentViews r u z ↔
    ∀ i j B C, HonestProposal r i B → HonestProposal r j C → u ≤ B.slot →
      C.slot = B.slot + 1 → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
      ∀ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r (r.2.key C.proposer) j))),
        (eventLog r (r.2.key C.proposer) j)[p]? = some e → e.cut = .fg (.block C true) →
        let y := r.2.key C.proposer
        let L := proposalRead ep r j y (slotStart r C.slot)
        let raw := Goldilocks.Node.frame L.node
        let Φ := eraseFrame raw
        let A := eraseState L.node.ac
        Goldilocks.Anc (HonestBlocks r) B (fgBeforeCall r y j p).F ∨
          B ∈ raw.viableTree raw.tree ∧
            (∀ x d, (AC.walk (Family.params L) A Φ (slotStart r C.slot) true).1.tallies.head?.bind
              Tally.walkDomain = some (x, d) →
              Extends Φ ⟨B.root, .pending⟩ x ∨ Extends Φ x ⟨B.root, .pending⟩) :=
  Iff.rfl

/-- **`heal_after_reset_of_proposal_views` with the HEAD targets given directly**: the honest
HEADs of a post-drain proposal's slot target it, in place of the deadline casts. -/
theorem heal_after_reset_of_heads_views {g a z : Time} {u : Nat}
    (hd : DrainedAt ep r g a u z) (hclean : CleanRun r) (hadm : ∃ avail, Admissible ep r avail)
    (transfer : ShortHorizonParentTransfer r g a z)
    (heads : ∀ i B, HonestProposal r i B → u ≤ B.slot →
      slotStart r B.slot + 6 * r.1.ΔAC ≤ z → HeadsTargetProposal r B)
    (adjacentViews : AdjacentViews r u z) : HealedFrom r u z := by
  apply heal_after_reset_of_short_horizon hd hclean hadm transfer
  intro i j B C hB hC hu hslot hz p e he hc
  have hΔ := r.1.ΔAC_pos
  have hmono : slotStart r B.slot ≤ slotStart r C.slot :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega)) (by linarith)
  have hheads := headsTargetProposal_iff.mp (heads i B hB hu (by linarith))
  obtain ⟨P, hP, hpar, hBP, _⟩ := adjacent_parent_of_heads_target hclean hd hC hslot hu
    (by linarith) (fun b k hb hs _ => hheads b k hb hs) he hc
    (adjacentViews i j B C hB hC hu hslot hz p e he hc)
  exact ⟨P, hP, hpar, hBP⟩

/-- **Healing after the reset in a drained run** (`ACHealing.heal_after_reset`), from the adjacent
proposal views alone: HEAD targets from `heads_target_proposal_of_drained`, and the short-horizon
parent transfer from them (`finalParentTransfer_of_line`). -/
theorem heal_after_reset_of_drained (r : (epbsSystem ep V).Run) (g a : Time) (u : Nat) (z : Time)
    (hclean : CleanRun r) (hadm : ∃ avail, Admissible ep r avail) (hd : DrainedAt ep r g a u z)
    (adjacentViews : AdjacentViews r u z) : HealedFrom r u z := by
  have hΔ := r.1.ΔAC_pos
  have heads : ∀ u i (C : Beacon (Fintype.card V)), HealthyRun r g → DrainedAt ep r g a u z →
      HonestProposal r i C → u ≤ C.slot → slotStart r C.slot + 6 * r.1.ΔAC ≤ z →
      HeadsTargetProposal r C := by
    intro u i C run hd' hC hu hz
    have : Nonempty V := ⟨r.2.key C.proposer⟩
    obtain ⟨⟨hv, hnc⟩, ⟨avail, hA⟩, -⟩ := run
    exact heads_target_proposal_of_drained hv hnc hd' hA hC hu (by linarith)
  have run : HealthyRun r g := ⟨hclean, hadm, hd.2.2.1⟩
  exact heal_after_reset_of_heads_views hd hclean hadm
    (finalParentTransfer_of_line r (finalGapTwoInputs_of_heads heads)
      (finalParentLine_of_heads heads))
    (fun i B hB hu hz => heads u i B run hd hB hu hz) adjacentViews

end Consensus.EpbsGoldilocks

end
