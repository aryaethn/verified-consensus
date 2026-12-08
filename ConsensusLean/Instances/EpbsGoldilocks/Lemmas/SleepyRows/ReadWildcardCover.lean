module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WildcardLead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical in
/-- A cover of the exact refined prefix `x` in the reader's score view. A covered seat
either supports `x` or equivocates. The strict margin charges covered equivocators to
the rival side as well. -/
def ReadWildcardCover (r : (epbsSystem ep V).Run) (y : V) (k : Nat) (x : Node) : Prop :=
  let L := Reads.atCut r y k
  let sp := Family.params L
  let Φ := Goldilocks.Node.frame L.node
  let s := sp.slot L.time
  let W := if sp.ts s + 2 * sp.Δ ≤ L.time then L.node.ac.headView Φ s ⊤
    else AC.views sp L.node.ac Φ L.time true
  ∃ S E : Finset (Fin sp.n), W.participants.card + E.card < 2 * S.card ∧
    (∀ v ∈ S, v ∈ W.participants ∧
      (1 < (W.held.filter fun c => c.signer = v).card ∨
        ∃ c ∈ W.held, c.signer = v ∧ c ∈ W.support ∧ Extends Φ x c.target)) ∧
    ∀ v ∈ S, 1 < (W.held.filter fun c => c.signer = v).card → v ∈ E

open Classical in
theorem readWildcardCover_iff {y : V} {k : Nat} {x : Node} : ReadWildcardCover r y k x ↔
    let L := Reads.atCut r y k
    let sp := Family.params L
    let Φ := Goldilocks.Node.frame L.node
    let s := sp.slot L.time
    let W := if sp.ts s + 2 * sp.Δ ≤ L.time then L.node.ac.headView Φ s ⊤
      else AC.views sp L.node.ac Φ L.time true
    ∃ S E : Finset (Fin sp.n), W.participants.card + E.card < 2 * S.card ∧
      (∀ v ∈ S, v ∈ W.participants ∧
        (1 < (W.held.filter fun c => c.signer = v).card ∨
          ∃ c ∈ W.held, c.signer = v ∧ c ∈ W.support ∧ Extends Φ x c.target)) ∧
      ∀ v ∈ S, 1 < (W.held.filter fun c => c.signer = v).card → v ∈ E := by rfl

open Classical in
/-- The wildcard margin forces every split and child on `x`'s line in the actual read
walk. A fresh FULL split still needs a held envelope, and the walk must admit the line. -/
theorem headReadAtCut_extends_of_wildcardCover {y : V} {k : Nat} {x : Node}
    (h : let L := Reads.atCut r y k
      let sp := Family.params L
      let Φ := Goldilocks.Node.frame L.node
      let s := sp.slot L.time
      let a := AC.anchor sp L.node.ac Φ L.time
      (Extends Φ x a ∨ Extends Φ a x) ∧
        (∀ u, Extends Φ a u → Extends Φ u x → AC.domain sp L.node.ac Φ Φ.tree u) ∧
        (∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ a ⟨C.root, st⟩ →
          Extends Φ ⟨C.root, st⟩ x → C.slot < s ∧
            (s = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C)) ∧
        ReadWildcardCover r y k x) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x (headReadAtCut r y k) := by
  let L := Reads.atCut r y k
  let sp := Family.params L
  let Φ := Goldilocks.Node.frame L.node
  let s := sp.slot L.time
  let W := if sp.ts s + 2 * sp.Δ ≤ L.time then L.node.ac.headView Φ s ⊤
    else AC.views sp L.node.ac Φ L.time true
  let a := AC.anchor sp L.node.ac Φ L.time
  let H := AC.views sp L.node.ac Φ L.time false
  let P := AC.splitCount sp L.node.ac Φ s false
  let dom := AC.domain sp L.node.ac Φ Φ.tree
  obtain ⟨hTree, hRoot, hF, -⟩ := rawFrame_wellFormed r y k
  obtain ⟨hCmp, hDom, hSplit, hW⟩ := h
  obtain ⟨S, E, hMargin, hCover, hEquiv⟩ := readWildcardCover_iff.mp hW
  change W.participants.card + E.card < 2 * S.card at hMargin
  rcases hCmp with hxa | hax
  · exact hxa.trans (outputHead_extends_anchor hF)
  have ha := AC.anchor_root (sp := sp) (A := L.node.ac) (t := L.time) hF
  obtain ⟨b, hb, hbx⟩ := root_of_extends ha hax
  obtain ⟨hA, hAr⟩ := AC.beacon_spec (sp := sp) Φ (x := a) ha
  have hAn : (⟨(AC.beacon sp Φ a).root, a.status⟩ : Node) = a := by rw [hAr]
  have hPart : S ⊆ W.participants := fun v hv => (hCover v hv).1
  have hBad : (W.participants.filter fun v => v ∉ S ∨
      1 < (W.held.filter fun c => c.signer = v).card).card < S.card := by
    have hsub : (W.participants.filter fun v => v ∉ S ∨
        1 < (W.held.filter fun c => c.signer = v).card) ⊆ (W.participants \ S) ∪ E := by
      intro v hv
      obtain ⟨hp, hn | he⟩ := Finset.mem_filter.mp hv
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hn⟩)
      by_cases hvS : v ∈ S
      · exact Finset.mem_union_right _ (hEquiv v hvS he)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hvS⟩)
    have := Finset.card_le_card hsub
    have := Finset.card_union_le (W.participants \ S) E
    have := Finset.card_sdiff_add_card_eq_card hPart
    omega
  have pick (C : Beacon sp.n) (hC : C ∈ Φ.tree) (st : Status) (hst : st ≠ .pending)
      (hac : Extends Φ a ⟨C.root, st⟩) (hcx : Extends Φ ⟨C.root, st⟩ x) :
      chooseStatus Φ a s C H (P C) dom L.node.ac.holds id W = st := by
    obtain ⟨hs, hHeld⟩ := hSplit C hC st hst hac hcx
    have hD := hDom _ hac hcx
    have own : S.card ≤ W.score (Extends Φ ⟨C.root, st⟩) true :=
      (AC.score_bounds_cover (sp := sp) hRoot S hCover).1 hcx
    have other (u : Status) (hu : u ≠ .pending) (hne : u ≠ st) :
        W.score (Extends Φ ⟨C.root, u⟩) true < S.card :=
      ((AC.score_bounds_cover (sp := sp) hRoot S hCover).2
        (fun h => hne (split_exclusive hRoot hC hu h hcx hst))
        (fun h => hne (split_exclusive hRoot hC hu .refl (hcx.trans h) hst))).trans_lt hBad
    unfold chooseStatus
    rw [ite_eq_right (not_le_of_gt hs)]
    cases st with
    | pending => exact (hst rfl).elim
    | full =>
      have hlt := (other .empty (by decide) (by decide)).trans_le own
      split
      · rename_i hFresh
        rw [ite_eq_left ⟨hD, hHeld hFresh rfl⟩, ite_eq_left (Or.inr (Or.inl hlt))]
      · unfold ForkChoice.olderStatus
        exact ite_eq_left ⟨⟨hD, Or.inr (by omega)⟩, Or.inr hlt.le⟩
    | empty =>
      have hlt := (other .full (by decide) (by decide)).trans_le own
      split
      · by_cases hf : dom ⟨C.root, .full⟩ ∧ FullHeld L.node.ac.holds id C
        · rw [ite_eq_left hf, ite_eq_right ?_]
          rintro (hn | hl | ⟨he, _⟩)
          · exact hn hD
          · exact hlt.asymm hl
          · exact hlt.ne he.symm
        · rw [ite_eq_right hf, ite_eq_left hD]
      · unfold ForkChoice.olderStatus
        rw [ite_eq_right ?_, ite_eq_left hD]
        rintro ⟨-, hn | he⟩
        · exact hn hD
        · exact hlt.not_ge he
  change Extends Φ x (headWalk Φ a s H P W dom L.node.ac.holds id Φ.tree.ncard
    (AC.beacon sp Φ a) a.status)
  refine headWalk_through_edges (Φ := Φ) hTree hRoot (a₀ := a) hb hbx.symm ?_ ?_ ?_ _ _ _ hA
    (by rw [hAn]) (by rwa [hAn]) ?_
  · intro C D st hC hD hCD hac hdx
    have hcd : Extends Φ ⟨C.root, st⟩ ⟨D.root, .pending⟩ :=
      .single ⟨C, hC, rfl, Or.inr ⟨rfl, D, hD, rfl, hCD⟩⟩
    have hst : st ≠ .pending := fun h => by rw [h] at hCD; exact hCD.2.2
    exact pick C hC st hst hac (hcd.trans hdx)
  · intro C D st hC hD hCD hac hdx
    have hcd : Extends Φ ⟨C.root, st⟩ ⟨D.root, .pending⟩ :=
      .single ⟨C, hC, rfl, Or.inr ⟨rfl, D, hD, rfl, hCD⟩⟩
    obtain ⟨hGate, hLead⟩ := AC.covered_child_leads hRoot S E hCover hEquiv hMargin hC hD hCD hdx
    exact ⟨⟨hDom _ (hac.trans hcd) hdx, Or.inr (Or.inr hGate)⟩, hLead⟩
  · intro hs
    have hx : (⟨b.root, x.status⟩ : Node) = x := by rw [hbx]
    exact pick b hb x.status hs (hx.symm ▸ hax) (hx.symm ▸ .refl)
  · exact (AC.rank_pending_le (sp := sp) (Φ := Φ) hTree b).trans (Nat.le_add_left _ _)

end Consensus.EpbsGoldilocks
