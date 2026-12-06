module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadViable
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.VoterDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTargetLine

/-! # The recorded walk start on a selected line

The start premise `hstart` of `walk_beacon_viable_or_gate`, conditionally: the walk's anchor lies
on the line below a destination witness `W` all of whose line is in the recorded domain (supplied
by `voter_domain_below_early_head` for a pre-freeze viable head, or by
`voter_domain_below_current_head` for a current-slot viable head), or is EMPTY at a viable head
`W`. Membership of the anchor itself is not claimed unconditionally; transporting a prior call's
whole-frame clip to such a `W` and path is a separate premise. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Goldilocks.AC

/-- **The walk start on a selected line.** If every node below `⟨W, PENDING⟩` is in the recorded
domain and the anchor `aq` (rooted in the frame) is below `⟨W, PENDING⟩`, or is `⟨W, EMPTY⟩` at a
viable head `W`, then the anchor's PENDING split and the anchor itself (when not PENDING) are in
the recorded domain. -/
theorem walkStart_of_selected_line {sp : ACParams} {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) (hΦ : FrameOK q.frame) {aq : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq)) (haq : ∃ B ∈ q.frame.tree, B.root = aq.root)
    {W : Beacon sp.n} (hline : ∀ x, Extends q.frame x ⟨W.root, .pending⟩ → dq x)
    (hpath : Extends q.frame aq ⟨W.root, .pending⟩ ∨
      (W ∈ q.frame.viableHeads ∧ aq = ⟨W.root, .empty⟩)) :
    dq ⟨aq.root, .pending⟩ ∧ (aq.status = .pending ∨ dq aq) := by
  obtain ⟨B, hB, hBr⟩ := haq
  have hsplit : Extends q.frame ⟨aq.root, .pending⟩ aq := by
    have h := split_extends (Φ := q.frame) hB .pending aq.status (fun h => (h rfl).elim)
    rw [hBr] at h
    exact h
  rcases hpath with hp | ⟨hW, rfl⟩
  · exact ⟨hline _ (hsplit.trans hp), Or.inr (hline _ hp)⟩
  · have hE := voter_domain_below_viable_empty hA hΦ hd hW hline
    exact ⟨hE _ hsplit, Or.inr (hE _ .refl)⟩

/-- **A PENDING node of the selected viable tree is in the recorded domain.** -/
theorem dq_pending_of_selected {sp : ACParams} {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq)) {B : Beacon sp.n}
    (hB : B ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time)) :
    dq ⟨B.root, .pending⟩ := by
  refine (walkDomain_voter_iff hA hd _).mpr
    ⟨⟨B, hB, rfl, Or.inl rfl⟩, Or.inr (Or.inl (by simp)), ?_⟩
  intro _ _ _ h
  cases congrArg Node.status h

/-- **A PENDING start below a current-slot viable head is in the recorded domain**, without the
FULL readiness of the line (a fresh FULL split below need not be ready): the beacon and the head
are selected by the current-slot continuation. -/
theorem dq_pending_below_current_head {sp : ACParams} {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) (hΦ : FrameOK q.frame) {aq : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq)) {W : Beacon sp.n} (hW : W ∈ q.frame.viableHeads)
    (hWs : W.slot = sp.slot q.time) {B : Beacon sp.n} (hB : B ∈ q.frame.tree)
    (hBW : q.frame.Anc B W) : dq ⟨B.root, .pending⟩ := by
  classical
  have hWt := hΦ.viableHeads_subset hW
  have hSel : ∀ X ∈ q.frame.tree, q.frame.Anc X W → X ∈ voterDomainSet sp A q.frame q.time := by
    intro X hX hXW
    rw [voterDomainSet_eq (sp := sp) (A := A) (Φ := q.frame) (t := q.time)]
    split
    · exact hX
    · exact voterSet_iff.mpr ⟨hX, Or.inr ⟨W, hWt, hWs, hXW⟩⟩
  exact dq_pending_of_selected hA hd
    ⟨hSel B hB hBW, hΦ.rooted.2 B hB, W, hSel W hWt .refl, hW, hBW⟩

open Classical in
/-- **A selected viable witness selects the line below it.** A block below a viable head `W`
that is selected by the voter (its PENDING stamp is before the freeze, with every ancestor's
stamp then also before the freeze, or it has a current-slot descendant) is in the viable tree
of the recorded domain set. -/
theorem viableTree_selected_of_witness {sp : ACParams} {q : Tally sp.n} {A : State sp.n}
    (hΦ : FrameOK q.frame) {W : Beacon sp.n} (hW : W ∈ q.frame.viableHeads)
    (hWsel : (A.targetStamp ⟨W.root, .pending⟩ <
        ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∧
        ∀ C ∈ q.frame.tree, q.frame.Anc C W → A.targetStamp ⟨C.root, .pending⟩ <
          ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time))) ∨
      ∃ D ∈ q.frame.tree, D.slot = sp.slot q.time ∧ q.frame.Anc W D)
    {B : Beacon sp.n} (hB : B ∈ q.frame.tree) (hBW : q.frame.Anc B W) :
    B ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time) := by
  have hWt := hΦ.viableHeads_subset hW
  have hSel : ∀ X ∈ q.frame.tree, q.frame.Anc X W → X ∈ voterDomainSet sp A q.frame q.time := by
    intro X hX hXW
    rw [voterDomainSet_eq (sp := sp) (A := A) (Φ := q.frame) (t := q.time)]
    split
    · exact hX
    · rcases hWsel with ⟨-, hanc⟩ | ⟨D, hD, hDs, hWD⟩
      · exact voterSet_iff.mpr ⟨hX, Or.inl (hanc X hX hXW)⟩
      · exact voterSet_iff.mpr ⟨hX, Or.inr ⟨D, hD, hDs, hXW.trans hWD⟩⟩
  exact ⟨hSel B hB hBW, hΦ.rooted.2 B hB, W, hSel W hWt .refl, hW, hBW⟩

/-- **From whole-frame domain to the recorded domain** (the inherited-clip obligations, exposed).
A node in the whole-frame domain (`AC.domain … Φ.tree`, the domain of a live clip) is in the
recorded domain when its beacon and, at a non-viable FULL or EMPTY beacon, its binding child are
in the viable tree of the recorded domain set (`viableTree_selected_of_witness`), and for FULL the
voter's fresh gate and `freshFullReady` hold: a FULL stamp before the freeze or a current-slot
continuation (or an empty restricted tree), and at a fresh split `fullBound` or pre-freeze block,
envelope and observation receipts. -/
theorem dq_of_domain_selected {sp : ACParams} {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hd : q.walkDomain = some (aq, dq)) {x : Node}
    (hdom : AC.domain sp A q.frame q.frame.tree x)
    (hsel : ∀ B ∈ q.frame.tree, B.root = x.root →
      B ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time) ∧
        ∀ C ∈ q.frame.viableTree q.frame.tree, ChildBinds B C x.status →
          C ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time))
    (hgate : x.status = .full →
      q.frame.viableTree (voterSet sp A q.frame q.time) = ∅ ∨
        A.targetStamp x < ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
        ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ Extends q.frame x ⟨C.root, .pending⟩)
    (hfresh : AC.freshFullReady sp A q.frame (sp.slot q.time) x) : dq x := by
  obtain ⟨B, hB, hBr, hcase⟩ := hdom
  have hBt : B ∈ q.frame.tree := hB.1
  obtain ⟨hBS, hC⟩ := hsel B hBt hBr
  refine (walkDomain_voter_iff hA hd x).mpr ⟨⟨B, hBS, hBr, ?_⟩, ?_, hfresh⟩
  · rcases hcase with h | ⟨hready, h | ⟨C, hCv, hbind⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨hready, Or.inl h⟩
    · exact Or.inr ⟨hready, Or.inr ⟨C, hC C hCv hbind, hbind⟩⟩
  · by_cases hf : x.status = .full
    · rcases hgate hf with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl hf)

end Consensus.EpbsGoldilocks

end
