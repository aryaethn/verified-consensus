module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing

/-! # Suppliers for the fixed-anchor final height advance

These are proof-side interfaces, not additional correctness premises. The fixed anchor is
always an input, never a proposal reselected by a supplier.
-/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  (r : (epbsSystem ep V).Run)

/-- At an actual zero-gap close, the anchor's pending node remains eligible on a
live fast path and the actual report extends the anchor, or a preceding actual
reset-honest report already advanced its height. An origin HEAD names PENDING,
not an agreement on either same-root status child. Eligibility in `AC.domain`
and the live path are tested with the close's own AC state, not inferred from
equality of beacon roots. -/
def FinalAnchorReportCover (g a z : Time) : Prop :=
  ∀ i B, HealthyRun r g → HonestProposal r i B → 0 < B.slot → B.root ≠ ep.genesisRoot →
    B ∈ HonestBlocks r → DrainedAt ep r g a B.slot z →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot →
    (∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
      e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
      v.slot = B.slot → evtTime r k ≤ z → v.target = ⟨B.root, .pending⟩) →
    ∀ y j q e ℓ,
      j < r.2.events.length → evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC →
      evtTime r j ≤ z → r.2.point.HonestAt y (evtTime r j) →
      (eventLog r y j)[q]? = some e → e.origin = .duty .attest → e.cut = .ac ℓ →
      ℓ.call = .toFG →
      (let sp := Family.params (Reads.atCut r y j)
       let Φ := eraseFrame ℓ.frame
       let A := eraseState e.acPre
       let t := evtTime r j
       let p : Node := ⟨B.root, .pending⟩
       AC.domain sp A Φ Φ.tree p ∧
       (∃ l ∈ AC.live sp A Φ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Φ p l.target) ∧
       ∃ E R, ReportEntry r y j q ℓ.frame E ∧ R ∈ ℓ.frame.tree ∧ eraseBlock R = E ∧
         Goldilocks.Anc (HonestBlocks r) B R) ∨
      ∃ x k p Φ E C,
        (k < j ∨ (x = y ∧ Earlier k p j q)) ∧
        r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) ∧
        ReportEntry r x k p Φ E ∧ C ∈ Φ.tree ∧ eraseBlock C = E ∧
        B ∈ (fgBeforeCall r x k p).tree ∧ C ∈ (fgBeforeCall r x k p).tree ∧
        Goldilocks.Anc (HonestBlocks r) B C ∧
        ((fgBeforeCall r x k p).σ B.root).h < ((fgBeforeCall r x k p).σ C.root).h

theorem finalAnchorReportCover_iff (g a z : Time) : FinalAnchorReportCover r g a z ↔
  ∀ i B, HealthyRun r g → HonestProposal r i B → 0 < B.slot → B.root ≠ ep.genesisRoot →
    B ∈ HonestBlocks r → DrainedAt ep r g a B.slot z →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r B.slot →
    (∀ x k e ℓ em v, r.2.point.HonestAt x (evtTime r k) →
      e ∈ eventLog r x k → e.cut = .ac ℓ → em ∈ ℓ.emits → em.msg = .head v →
      v.slot = B.slot → evtTime r k ≤ z → v.target = ⟨B.root, .pending⟩) →
    ∀ y j q e ℓ,
      j < r.2.events.length → evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC →
      evtTime r j ≤ z → r.2.point.HonestAt y (evtTime r j) →
      (eventLog r y j)[q]? = some e → e.origin = .duty .attest → e.cut = .ac ℓ →
      ℓ.call = .toFG →
      (let sp := Family.params (Reads.atCut r y j)
       let Φ := eraseFrame ℓ.frame
       let A := eraseState e.acPre
       let t := evtTime r j
       let p : Node := ⟨B.root, .pending⟩
       AC.domain sp A Φ Φ.tree p ∧
       (∃ l ∈ AC.live sp A Φ t, l.fast ∧ sp.slot t ≤ l.slot + 2 ∧ Extends Φ p l.target) ∧
       ∃ E R, ReportEntry r y j q ℓ.frame E ∧ R ∈ ℓ.frame.tree ∧ eraseBlock R = E ∧
         Goldilocks.Anc (HonestBlocks r) B R) ∨
      ∃ x k p Φ E C,
        (k < j ∨ (x = y ∧ Earlier k p j q)) ∧
        r.2.point.HonestAt x (max (resetCut r g) (evtTime r k)) ∧
        ReportEntry r x k p Φ E ∧ C ∈ Φ.tree ∧ eraseBlock C = E ∧
        B ∈ (fgBeforeCall r x k p).tree ∧ C ∈ (fgBeforeCall r x k p).tree ∧
        Goldilocks.Anc (HonestBlocks r) B C ∧
        ((fgBeforeCall r x k p).σ B.root).h < ((fgBeforeCall r x k p).σ C.root).h := by
  exact Iff.rfl

/-- Own acceptance at the proposal event, not acceptance by a later relay or
retry. For FULL, the parent and its binding envelope and sample must be present
at this acceptance call. EMPTY does not add a sample condition. -/
def FinalAnchorOwnAccept (g a z : Time) : Prop :=
  ∀ i B, HealthyRun r g → HonestProposal r i B → 0 < B.slot →
    ReadyRead ep r (r.2.key B.proposer) (slotStart r B.slot) →
    DrainedAt ep r g a B.slot z → slotStart r B.slot ≤ z →
    let y := r.2.key B.proposer
    AcceptAt r y i B ∧ ∃ p e o, (eventLog r y i)[p]? = some e ∧
      e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) ∧
      (B.acPayload.parentPayload ≠ none → ∃ P ∈ (fgBeforeCall r y i p).tree,
        ChildBinds P B .full ∧
        ReadyPayload P e.acPre.holds e.acPre.sampled id)

theorem finalAnchorOwnAccept_iff (g a z : Time) : FinalAnchorOwnAccept r g a z ↔
  ∀ i B, HealthyRun r g → HonestProposal r i B → 0 < B.slot →
    ReadyRead ep r (r.2.key B.proposer) (slotStart r B.slot) →
    DrainedAt ep r g a B.slot z → slotStart r B.slot ≤ z →
    let y := r.2.key B.proposer
    AcceptAt r y i B ∧ ∃ p e o, (eventLog r y i)[p]? = some e ∧
      e.origin = .own (some (.propose B.slot)) o true ∧ e.cut = .fg (.block B true) ∧
      (B.acPayload.parentPayload ≠ none → ∃ P ∈ (fgBeforeCall r y i p).tree,
        ChildBinds P B .full ∧
        ReadyPayload P e.acPre.holds e.acPre.sampled id) := by
  exact Iff.rfl

/-- The post-drain opening seeds the fixed first anchor at the reset height plus
two; the height is read after that anchor's own proposal event. -/
def FinalAnchorSeed (g a z : Time) : Prop :=
  ∀ j Q i B, HealthyRun r g → DrainedAt ep r g a Q.slot z →
    HonestProposal r j Q → 0 < Q.slot → max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot →
    HonestProposal r i B → Q.slot + ep.fgSlots ≤ B.slot → slotStart r B.slot ≤ z →
    let y := r.2.key B.proposer
    AcceptAt r y i B → resetHeight r g + 2 ≤ ((Reads.atCut r y (i + 1)).node.fg.σ B.root).h

theorem finalAnchorSeed_iff (g a z : Time) : FinalAnchorSeed r g a z ↔
  ∀ j Q i B, HealthyRun r g → DrainedAt ep r g a Q.slot z →
    HonestProposal r j Q → 0 < Q.slot → max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot →
    HonestProposal r i B → Q.slot + ep.fgSlots ≤ B.slot → slotStart r B.slot ≤ z →
    let y := r.2.key B.proposer
    AcceptAt r y i B → resetHeight r g + 2 ≤ ((Reads.atCut r y (i + 1)).node.fg.σ B.root).h := by
  exact Iff.rfl

/-- A post-drain report above `h` crosses the actual parent of the later
proposal. Height transfers to every honest holder of that parent. -/
def FinalCrossedParent (g a z : Time) : Prop :=
  ∀ u x j q Φ E C h i B, HealthyRun r g → DrainedAt ep r g a u z →
    r.2.point.HonestAt x (evtTime r j) → ReportEntry r x j q Φ E →
    C ∈ Φ.tree → eraseBlock C = E → C ∈ (fgBeforeCall r x j q).tree →
    slotStart r u ≤ evtTime r j → h < ((fgBeforeCall r x j q).σ C.root).h →
    HonestProposal r i B → evtTime r j + r.1.ΔAC ≤ slotStart r B.slot →
    slotStart r B.slot ≤ z →
    ∃ P ∈ HonestBlocks r, B.parent = some P.root ∧ Goldilocks.Anc (HonestBlocks r) C P ∧
      ∀ y k t, k ≤ r.2.events.length → 0 ≤ t → (∀ n < k, evtTime r n ≤ t) →
        r.2.point.HonestAt y t → P ∈ (Reads.atCut r y k).node.fg.tree →
        h < ((Reads.atCut r y k).node.fg.σ P.root).h

theorem finalCrossedParent_iff (g a z : Time) : FinalCrossedParent r g a z ↔
  ∀ u x j q Φ E C h i B, HealthyRun r g → DrainedAt ep r g a u z →
    r.2.point.HonestAt x (evtTime r j) → ReportEntry r x j q Φ E →
    C ∈ Φ.tree → eraseBlock C = E → C ∈ (fgBeforeCall r x j q).tree →
    slotStart r u ≤ evtTime r j → h < ((fgBeforeCall r x j q).σ C.root).h →
    HonestProposal r i B → evtTime r j + r.1.ΔAC ≤ slotStart r B.slot →
    slotStart r B.slot ≤ z →
    ∃ P ∈ HonestBlocks r, B.parent = some P.root ∧ Goldilocks.Anc (HonestBlocks r) C P ∧
      ∀ y k t, k ≤ r.2.events.length → 0 ≤ t → (∀ n < k, evtTime r n ≤ t) →
        r.2.point.HonestAt y t → P ∈ (Reads.atCut r y k).node.fg.tree →
        h < ((Reads.atCut r y k).node.fg.σ P.root).h := by
  exact Iff.rfl

end Consensus.EpbsGoldilocks

end
