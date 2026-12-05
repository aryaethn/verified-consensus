module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Laws

/-! # Raw ancestry for healed proposals

The outcome is measured in raw beacons. A refined status step contributes no
raw edge; a binding child contributes exactly one, independent of its binding. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks (Anc)

variable {n : Nat}

/-- Project a refined walk to raw ancestry, using raw representatives from the same frame. -/
theorem anc_of_erased_extends {Φ : Frame n} (hroot : Set.InjOn Goldilocks.Block.root Φ.tree)
    {B C : Beacon n} {a b : Node} (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree)
    (ha : B.root = a.root) (hb : C.root = b.root)
    (h : Extends (eraseFrame Φ) a b) : Φ.Anc B C := by
  revert C
  induction h with
  | refl =>
    intro C hC hc
    cases hroot hB hC (ha.trans hc.symm)
    exact .refl
  | @tail x y _ hed ih =>
    intro C hC hc
    obtain ⟨D', ⟨D, hD, rfl⟩, hd, he | he⟩ := hed
    · have hDC := hroot hD hC (he.2.1.symm.trans hc.symm)
      subst C
      exact ih hD hd
    · obtain ⟨_, E', ⟨E, hE, rfl⟩, he, hbind⟩ := he
      have hEC := hroot hE hC (he.trans hc.symm)
      subst C
      exact (ih hD hd).tail ⟨hD, hE, hbind.1⟩

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

/-- The node chosen by a successful report is below an actual stored fast lock
in that report's own frame. Keep the chosen status and the age of the lock:
neither a raw root comparison nor a new lock at the reporting event suffices. -/
theorem report_entry_source {y : V} {i p : Nat} {Φ : Frame (Fintype.card V)}
    {E : Beacon (Fintype.card V)} (hreport : ReportEntry r y i p Φ E) :
    let sp := Family.params (Reads.atCut r y i)
    let Ψ := eraseFrame Φ
    let t := evtTime r i
    ∃ e, (eventLog r y i)[p]? = some e ∧ ∃ ℓ, e.cut = .ac ℓ ∧ ℓ.call = .toFG ∧
      ℓ.frame = Φ ∧ ∃ x l, E = AC.beacon sp Ψ x ∧ AC.domain sp (eraseState e.acPre) Ψ Ψ.tree x ∧
      l ∈ e.acPre.locks ∧ l.fast = true ∧ sp.slot t ≤ l.slot + 2 ∧
      sp.slot t ≤ l.expiry ∧ (∃ B ∈ Ψ.tree, B.root = l.target.root) ∧ Extends Ψ x l.target := by
  classical
  intro sp Ψ t
  obtain ⟨e, he, ℓ, hcut, hcall, rfl, hsrc⟩ := hreport
  refine ⟨e, he, ℓ, hcut, hcall, rfl, ?_⟩
  simp only [epbsAC] at hsrc
  split at hsrc
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hsrc
    obtain ⟨hdom, l, hl, hf, hage, hxl⟩ := (Confirmation.deepest_spec hx).1
    obtain ⟨L, hL, hexp, hroot, hs, hfast, _, _, hlL⟩ := AC.mem_live hl
    exact ⟨x, L, rfl, hdom, hL, hfast ▸ hf, hs ▸ hage, hexp, hroot, hxl.trans hlL⟩
  · contradiction

/-- A successful report is a raw prefix of its own stored fast lock, in the report frame.
The lock can be ahead of the returned beacon because `live` clips the target. -/
theorem report_entry_ancestor_of_lock {y : V} {i p : Nat} {Φ : Frame (Fintype.card V)}
    {E : Beacon (Fintype.card V)} (hreport : ReportEntry r y i p Φ E)
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) :
    ∃ e, (eventLog r y i)[p]? = some e ∧ ∃ l ∈ e.acPre.locks, l.fast = true ∧
      ∃ R ∈ Φ.tree, eraseBlock R = E ∧ ∃ T ∈ Φ.tree, T.root = l.target.root ∧ Φ.Anc R T := by
  obtain ⟨e, he, -, -, -, -, x, l, rfl, hdom, hl, hf, -, -, ⟨D, hD, hDr⟩, hxl⟩ :=
    report_entry_source hreport
  obtain ⟨X, hX, hXr, _⟩ := hdom
  obtain ⟨hE, hEr⟩ := AC.beacon_spec (sp := Family.params (Reads.atCut r y i)) ⟨X, hX.1, hXr⟩
  obtain ⟨R, hR, hRE⟩ := hE
  obtain ⟨T, hT, hTD⟩ := hD
  have hRr : R.root = x.root := (congrArg Goldilocks.Block.root hRE).trans hEr
  have hTr : T.root = l.target.root := (congrArg Goldilocks.Block.root hTD).trans hDr
  exact ⟨e, he, l, hl, hf, R, hR, hRE, T, hT, hTr,
    anc_of_erased_extends hroot hR hT hRr hTr hxl⟩

/-- A released proposal has the slot clock at the event's post-cut. -/
theorem proposed_evtTime {i : Nat} {B : Beacon (Fintype.card V)}
    (h : Proposed ep r i B) : evtTime r i = slotStart r B.slot := by
  simp only [evtTime, Model.Run.cutTime, h.1]
  rfl

/-- Proposal duties never release an item at slot zero. -/
theorem proposed_slot_pos {i : Nat} {B : Beacon (Fintype.card V)}
    (h : Proposed ep r i B) : 0 < B.slot := by
  obtain ⟨htick, o, ho, item, hm, ha, _⟩ := h
  exact (released_proposer_item_tick ⟨i, Or.inl htick, ho⟩ hm ha).1

/-- Own acceptance at the proposal event witnesses membership in the honest
tree; honesty at the slot's first-delay cutoff suffices for the earlier cut. -/
theorem honestBlocks_of_proposal_held (hv : (epbsSystem ep V).Valid r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (hheld : B ∈ (Reads.atCut r (r.2.key B.proposer) (i + 1)).node.fg.tree) :
    B ∈ HonestBlocks r := by
  have hi := (List.getElem?_eq_some_iff.mp hB.1.1).1
  have ht := proposed_evtTime hB.1
  have hnonneg : 0 ≤ evtTime r i := ht.symm ▸ (hv.in_horizon _ (List.mem_of_getElem? hB.1.1)).1
  have htime : evtTime r i ≤ slotStart r B.slot + r.1.ΔAC :=
    ht.symm ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le
  refine ⟨r.2.key B.proposer, i + 1, evtTime r i, hi, hnonneg, ?_,
    fun hf => hB.2 (r.2.faultyAt_mono htime hf), hheld⟩
  intro k hk
  exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    (k + 1) (i + 1) (by omega) hi

/-- The unique new proposer tally identifies the parent edge of the signed child.
The raw representative need not be the erased head returned by the walk. -/
theorem proposed_parent_of_walk {i : Nat} {C P : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (q : Tally (Fintype.card V))
    (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i) (hk : q.kind = .proposer)
    (hhead : ∀ L : Family.Local ep (Model.pubOf r.1),
      let w := AC.walk (Family.params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) (slotStart r C.slot) true
      w.1.tallies = q :: (eraseState L.node.ac).tallies → P.root = w.2.2.head.root) :
    C.parent = some P.root := by
  obtain ⟨L, _, q', _, hw, _, huniq, hp, _⟩ := proposed_walk hC (proposed_slot_pos hC)
  have hq' := huniq q hq hk
  subst q'
  exact hp.trans (congrArg some (hhead L hw).symm)

/-- A transfer through an erased proposal walk proves ancestry of the raw signed
child, without having to decide whether it binds the FULL or EMPTY status. -/
theorem anc_proposal_of_erased_extends {Φ : Frame (Fintype.card V)}
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hsub : Φ.tree ⊆ HonestBlocks r)
    {B P C : Beacon (Fintype.card V)} {a b : Node} (hB : B ∈ Φ.tree) (hP : P ∈ Φ.tree)
    (ha : B.root = a.root) (hb : P.root = b.root) (h : Extends (eraseFrame Φ) a b)
    (hC : C ∈ HonestBlocks r) (hedge : C.parent = some P.root) : Anc (HonestBlocks r) B C :=
  ((anc_of_erased_extends hroot hB hP ha hb h).mono hsub).tail ⟨hsub hP, hC, hedge⟩

/-- Supply the parent witness for a chosen report. If the report's line is at or
below finality, the frame is enough. Otherwise a viable line needs a refined
walk transfer all the way to the node at the signed parent's root. -/
theorem proposal_parent_of_finalized_or_viable {Φ : Frame (Fintype.card V)}
    (hsub : Φ.tree ⊆ HonestBlocks r) (hroot : Set.InjOn Goldilocks.Block.root Φ.tree)
    {B P C : Beacon (Fintype.card V)} {tip : Node} (hP : P ∈ Φ.tree)
    (hFP : Φ.Anc Φ.F P) (hline : Anc (HonestBlocks r) B Φ.F ∨ B ∈ Φ.viableTree Φ.tree)
    (hwalk : B ∈ Φ.viableTree Φ.tree → Extends (eraseFrame Φ) ⟨B.root, .pending⟩ tip)
    (htip : P.root = tip.root) (hedge : C.parent = some P.root) :
    ∃ Q ∈ HonestBlocks r, C.parent = some Q.root ∧ Anc (HonestBlocks r) B Q := by
  refine ⟨P, hsub hP, hedge, ?_⟩
  rcases hline with hBF | hv
  · exact hBF.trans (hFP.mono hsub)
  · have hB : B ∈ Φ.tree := hv.1
    exact (anc_of_erased_extends hroot hB hP rfl htip (hwalk hv)).mono hsub

/-- Short-horizon parent transfer for a drained honest proposal. The earlier
anchor's close must fit, including at a gap of exactly two slots. The later
proposal and its own accepting call are needed, not the later close. -/
def ShortHorizonParentTransfer (r : (epbsSystem ep V).Run) (g a z : Time) : Prop :=
  ∀ u i j (C D : Beacon (Fintype.card V)), HealthyRun r g → DrainedAt ep r g a u z →
    HonestProposal r i C → HonestProposal r j D → u ≤ C.slot → C.slot + 2 ≤ D.slot →
    slotStart r C.slot + 6 * r.1.ΔAC ≤ z → slotStart r D.slot ≤ z →
    ∀ p e, (eventLog r (r.2.key D.proposer) j)[p]? = some e → e.cut = .fg (.block D true) →
    ∃ P ∈ HonestBlocks r, D.parent = some P.root ∧ Anc (HonestBlocks r) C P ∧
      P ∈ (fgBeforeCall r (r.2.key D.proposer) j p).tree

theorem shortHorizonParentTransfer_iff (r : (epbsSystem ep V).Run) (g a z : Time) :
    ShortHorizonParentTransfer r g a z ↔
      ∀ u i j (C D : Beacon (Fintype.card V)), HealthyRun r g → DrainedAt ep r g a u z →
        HonestProposal r i C → HonestProposal r j D → u ≤ C.slot → C.slot + 2 ≤ D.slot →
        slotStart r C.slot + 6 * r.1.ΔAC ≤ z → slotStart r D.slot ≤ z →
        ∀ p e, (eventLog r (r.2.key D.proposer) j)[p]? = some e → e.cut = .fg (.block D true) →
        ∃ P ∈ HonestBlocks r, D.parent = some P.root ∧ Anc (HonestBlocks r) C P ∧
          P ∈ (fgBeforeCall r (r.2.key D.proposer) j p).tree := Iff.rfl

end Consensus.EpbsGoldilocks

end
