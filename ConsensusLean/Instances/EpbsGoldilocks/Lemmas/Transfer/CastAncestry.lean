module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

/-! # Ordering a protected ballot source and lifting its path to the cast -/

public section

namespace Consensus.EpbsGoldilocks

/-- The slot bound rules out a protected PENDING source strictly below the skipped child,
provided both are ancestors of the same refined tip. -/
theorem skipped_child_extends_to_source {n : Nat} {Φ : Frame n}
    (hΦ : Goldilocks.Coherent Φ.tree) {C S : Beacon n} (hC : C ∈ Φ.tree) (hS : S ∈ Φ.tree)
    (hSlot : C.slot ≤ S.slot) {tip : Node}
    (hCtip : Extends Φ ⟨C.root, .pending⟩ tip) (hStip : Extends Φ ⟨S.root, .pending⟩ tip) :
    Extends Φ ⟨C.root, .pending⟩ ⟨S.root, .pending⟩ := by
  rcases extends_total hΦ.1 hCtip hStip with h | h
  · exact h
  · obtain ⟨D, hD, hDr, hSD⟩ := anc_of_extends hΦ.1 hS h
    obtain rfl : D = C := hΦ.1 hD hC hDr
    rcases hSD.cases_tail with rfl | ⟨P, hSP, hPC⟩
    · exact .refl
    have slot_le {Z : Beacon n} (hSZ : Φ.Anc S Z) : S.slot ≤ Z.slot := by
      induction hSZ with
      | refl => exact le_rfl
      | tail _ he ih => exact ih.trans (hΦ.2 _ he.1 _ he.2.1 he.2.2).le
    exact (not_lt_of_ge hSlot ((slot_le hSP).trans_lt (hΦ.2 _ hPC.1 _ hPC.2.1 hPC.2.2))).elim

/-- A refined path in a coherent universe lifts to the exact pre-call FG frame if its
start and target root are held there above finality. The endpoint checks locate the whole
intervening beacon path; the refined statuses and child bindings are unchanged. -/
theorem extends_in_cast_frame {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {y : V} {i p : Nat}
    {U : Set (Beacon (Fintype.card V))} (hU : Goldilocks.Coherent U)
    (hSub : (fgBeforeCall r y i p).tree ⊆ U) {F : Beacon (Fintype.card V)}
    {C T : Beacon (Fintype.card V)} (hC : C ∈ (fgBeforeCall r y i p).toFrame.tree)
    (hT : T ∈ (fgBeforeCall r y i p).toFrame.tree) {st : Status}
    (h : Extends ⟨U, F, ∅⟩ ⟨C.root, .pending⟩ ⟨T.root, st⟩) :
    Extends (fgBeforeCall r y i p).toFrame ⟨C.root, .pending⟩ ⟨T.root, st⟩ := by
  let Ψ := fgBeforeCall r y i p
  refine extends_transport_between (fun Z hZ j hCZ hZT => ?_) h
  obtain ⟨B, hB, hBr, hCB⟩ := anc_of_extends hU.1 (hSub hC.1) hCZ
  have : B = Z := hU.1 hB hZ hBr
  subst B
  obtain ⟨D, hD, hDr, hZD⟩ := anc_of_extends hU.1 hZ hZT
  have : D = T := hU.1 hD (hSub hT.1) hDr
  subst D
  have hreach := reachable_fgBeforeCall (r := r) y i p
  have hCB' := ProtocolBlocks.anc_of_anc_universe hreach hU hSub hCB
  have hZT' := ProtocolBlocks.anc_of_anc_universe hreach hU hSub hZD hT.1
  have hZm : Z ∈ Ψ.tree := by
    by_cases he : Z = T
    · exact he ▸ hT.1
    · exact (Goldilocks.Anc.mem hZT' he).1
  exact ⟨hZm, hC.2.trans (hCB' hZm)⟩

/-- A vote extending a protected source also supports the skipped child in the cast frame
when the source and child lie on the same refined line and the source is not older. -/
theorem skipped_child_support_in_cast_frame {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {y : V} {i p : Nat}
    {U : Set (Beacon (Fintype.card V))} (hU : Goldilocks.Coherent U)
    (hSub : (fgBeforeCall r y i p).tree ⊆ U) {F : Beacon (Fintype.card V)}
    {C S T : Beacon (Fintype.card V)} (hC : C ∈ (fgBeforeCall r y i p).toFrame.tree)
    (hS : S ∈ U) (hT : T ∈ (fgBeforeCall r y i p).toFrame.tree) (hSlot : C.slot ≤ S.slot)
    {tip : Node} {st : Status} (hCtip : Extends ⟨U, F, ∅⟩ ⟨C.root, .pending⟩ tip)
    (hStip : Extends ⟨U, F, ∅⟩ ⟨S.root, .pending⟩ tip)
    (hVote : Extends ⟨U, F, ∅⟩ ⟨S.root, .pending⟩ ⟨T.root, st⟩) :
    Extends (fgBeforeCall r y i p).toFrame ⟨C.root, .pending⟩ ⟨T.root, st⟩ :=
  extends_in_cast_frame hU hSub hC hT
    ((skipped_child_extends_to_source hU (hSub hC.1) hS hSlot hCtip hStip).trans hVote)

end Consensus.EpbsGoldilocks

end
