module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.FinalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.AfterReset
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  (r : (epbsSystem ep V).Run)

open Goldilocks in
/-- At gaps of at least three, finality already covers the source, or the exact
proposal walk extends a carrier above it. -/
structure FinalParentLine (g a z : Time) : Prop where
  supply : ∀ u i j (C D : Beacon (Fintype.card V)), HealthyRun r g → DrainedAt ep r g a u z →
    HonestProposal r i C → HonestProposal r j D → u ≤ C.slot → C.slot + 3 ≤ D.slot →
    slotStart r C.slot + 6 * r.1.ΔAC ≤ z → slotStart r D.slot ≤ z →
    ∀ p e, (eventLog r (r.2.key D.proposer) j)[p]? = some e → e.cut = .fg (.block D true) →
    Anc (HonestBlocks r) C (fgBeforeCall r (r.2.key D.proposer) j p).F ∨
    (let L := proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)
     let Φ := Node.frame L.node
     let w := AC.walk (Family.params L) (eraseState L.node.ac) (eraseFrame Φ)
       (slotStart r D.slot) true
     ∃ B ∈ Φ.tree, Φ.tree ⊆ HonestBlocks r ∧ Anc (HonestBlocks r) C B ∧
       w.2.2.head ∈ (eraseFrame Φ).tree ∧ Extends (eraseFrame Φ) ⟨B.root, .pending⟩
         ⟨w.2.2.head.root, w.2.1.status⟩)

open Goldilocks in
/-- At gap two, the carrier and its predecessor-seat casts must already be
usable at the proposal read; the later close is outside the required window. -/
structure FinalGapTwoInputs (g a z : Time) : Prop where
  supply : ∀ u i j (C D : Beacon (Fintype.card V)), HealthyRun r g → DrainedAt ep r g a u z →
    HonestProposal r i C → HonestProposal r j D → u ≤ C.slot → D.slot = C.slot + 2 →
    slotStart r C.slot + 6 * r.1.ΔAC ≤ z → slotStart r D.slot ≤ z →
    ∀ p e, (eventLog r (r.2.key D.proposer) j)[p]? = some e → e.cut = .fg (.block D true) →
    let s := C.slot + 1
    let y := r.2.key D.proposer
    let U := Reads.atCut r y j
    let L := proposalRead ep r j y (slotStart r D.slot)
    let raw := Node.frame L.node
    let Φ := eraseFrame raw
    let A := eraseState L.node.ac
    Anc (HonestBlocks r) C (fgBeforeCall r y j p).F ∨
      (L.node.fg = U.node.fg ∧
        ∃ B ∈ raw.viableTree raw.tree, Anc (HonestBlocks r) C B ∧ B.slot < D.slot ∧
          (∀ x d, (AC.walk (Family.params L) A Φ (slotStart r D.slot) true).1.tallies.head?.bind
            Tally.walkDomain = some (x, d) →
            Extends Φ ⟨B.root, .pending⟩ x ∨ Extends Φ x ⟨B.root, .pending⟩) ∧
          CommitteeHonestHalf r s ∧ B.slot ≤ s ∧ s ≤ B.slot + 1 ∧
          (∀ k ∈ r.2.sel (.c1 s), r.2.point.HonestAt (r.2.key k) r.2.horizon →
            ∃ b i, EmittedAt r b i ∧ b.signer = k ∧ b.slot = s) ∧
          (∀ b i, EmittedAt r b i → r.2.point.HonestAt (r.2.key b.signer) r.2.horizon →
            b.signer ∈ r.2.sel (.c1 b.slot) → B.slot ≤ b.slot → b.slot ≤ B.slot + 1 →
            RunExtends r ⟨B.root, .pending⟩ b.target))

/-- The gap-two branch supplies the held parent at the actual accepting call. -/
structure FinalGapTwoParent (g a z : Time) : Prop where
  supply : ∀ u i j (C D : Beacon (Fintype.card V)), HealthyRun r g → DrainedAt ep r g a u z →
    HonestProposal r i C → HonestProposal r j D → u ≤ C.slot → D.slot = C.slot + 2 →
    slotStart r C.slot + 6 * r.1.ΔAC ≤ z → slotStart r D.slot ≤ z →
    ∀ p e, (eventLog r (r.2.key D.proposer) j)[p]? = some e → e.cut = .fg (.block D true) →
    ∃ P ∈ HonestBlocks r, D.parent = some P.root ∧ Goldilocks.Anc (HonestBlocks r) C P ∧
      P ∈ (fgBeforeCall r (r.2.key D.proposer) j p).tree

open Goldilocks in
/-- Directional predecessor ballots suffice once the earlier anchor is viable at
the proposal read or is covered by the accepting floor. -/
theorem finalGapTwoParent_of_nextBallots {g a z : Time}
    (supply : ∀ u i j (C D : Beacon (Fintype.card V)),
      HealthyRun r g → DrainedAt ep r g a u z → HonestProposal r i C → HonestProposal r j D →
      u ≤ C.slot → D.slot = C.slot + 2 →
      slotStart r C.slot + 6 * r.1.ΔAC ≤ z → slotStart r D.slot ≤ z →
      ∀ p e, (eventLog r (r.2.key D.proposer) j)[p]? = some e → e.cut = .fg (.block D true) →
      (∀ b i, EmittedAt r b i → r.2.point.HonestAt (r.2.key b.signer) r.2.horizon →
        b.signer ∈ r.2.sel (.c1 (C.slot + 1)) → b.slot = C.slot + 1 →
        RunExtends r ⟨C.root, .pending⟩ b.target) ∧
        (Anc (HonestBlocks r) C (fgBeforeCall r (r.2.key D.proposer) j p).F ∨
          let raw := Node.frame (proposalRead ep r j (r.2.key D.proposer) (slotStart r D.slot)).node
          C ∈ raw.viableTree raw.tree)) : FinalGapTwoParent r g a z := by
  constructor
  intro u i j C D run dr hC hD hu htwo hclose hz p e he hcut
  obtain ⟨next, source⟩ := supply u i j C D run dr hC hD hu htwo hclose hz p e he hcut
  exact final_gap_two_parent_of_next_ballots run dr hD hu htwo hz next he hcut source

/-- Use the exact parent at gap two and the proposal line at longer gaps. -/
theorem finalParentTransfer_of_gapTwoParent {g a z : Time} (two : FinalGapTwoParent r g a z)
    (line : FinalParentLine r g a z) : ShortHorizonParentTransfer r g a z := by
  rw [shortHorizonParentTransfer_iff]
  intro u i j C D run dr hC hD hu hgap hclose hz p e he hcut
  by_cases htwo : D.slot = C.slot + 2
  · exact two.supply u i j C D run dr hC hD hu htwo hclose hz p e he hcut
  let x := r.2.key D.proposer
  have hr := reachable_fgBeforeCall (r := r) x j p
  have step := fgBeforeCall_of_accepted_block he hcut
  have sub (q : Nat) := (fgBeforeCall_tree_bounds (r := r) x j q).2
  rcases line.supply u i j C D run dr hC hD hu (by omega) hclose hz p e he hcut with hF | hw
  · exact held_parent_of_finalized_at_accept run.1 hD step hr (sub p) (sub (p+1)) hF
  · exact held_parent_of_proposer_line run.1 hD step hr (sub p) hw

/-- Use the predecessor-seat transfer at gap two and the proposal line at longer gaps. -/
theorem finalParentTransfer_of_line {g a z : Time} (two : FinalGapTwoInputs r g a z)
    (line : FinalParentLine r g a z) : ShortHorizonParentTransfer r g a z := by
  apply finalParentTransfer_of_gapTwoParent r _ line
  constructor
  intro u i j C D run dr hC hD hu htwo hclose hz p e he hcut
  have hs : slotStart r (C.slot + 1) ≤ r.2.horizon := by
    have hle : slotStart r (C.slot + 1) ≤ slotStart r D.slot :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega))
        (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)
    exact hle.trans (hz.trans dr.2.2.2.2.2)
  have hg : g ≤ slotStart r (C.slot + 1) :=
    dr.2.1.trans ((sub_le_self _ r.1.ΔAC_pos.le).trans
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by omega))
        (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le)))
  refine held_parent_of_drained_accept_of_slotStart run.1 dr hD (s := C.slot + 1) htwo hg hz he
    hcut ?_
  rcases two.supply u i j C D run dr hC hD hu htwo hclose hz p e he hcut with hF | hcarrier
  · exact Or.inl hF
  obtain ⟨hfg, B, hB, hCB, hBD, hcmp, hhalf, hlo, hhi, hemit, habove⟩ := hcarrier
  obtain ⟨H, hH, hsize, hcasts⟩ :=
    directional_cast_majority run.1.1 hhalf le_rfl hs hemit habove hlo hhi
  exact Or.inr ⟨hfg, B, hB, hCB, hBD, hcmp, H, hH, hsize, hcasts⟩

end Consensus.EpbsGoldilocks

end
