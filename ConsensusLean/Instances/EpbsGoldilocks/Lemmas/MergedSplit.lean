module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.ForkChoice

/-! # The merged status split

Participation comes from all held ballots, not just resolved positives for the chosen root. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat} {α : Type}

/-- Merging declarations preserves every held ballot, even off-root or unresolved ones. -/
theorem Declaration.held_subset_merge (base : Declaration n α) (s : Nat)
    (ds : List (Declaration n α)) (verified resolved : Ballot n α → Prop) :
    base.held ⊆ (base.merge s ds verified resolved).held := by
  classical
  induction ds generalizing base with
  | nil => exact Finset.Subset.rfl
  | cons d ds ih =>
    let backed := d.held.filter fun v => v.slot = s ∧ verified v
    let next : Declaration n α :=
      ⟨base.held ∪ backed, base.support ∪ ((backed ∩ d.support).filter resolved)⟩
    have h : base.held ⊆ next.held := Finset.subset_union_left
    exact h.trans (ih next)

/-- The denominator retains every frozen signer, and deduplicates by signer, not by root. -/
theorem Declaration.participants_subset_merge (base : Declaration n α) (s : Nat)
    (ds : List (Declaration n α)) (verified resolved : Ballot n α → Prop) :
    base.participants ⊆ (base.merge s ds verified resolved).participants := by
  classical
  exact Finset.image_subset_image (base.held_subset_merge s ds verified resolved)

/-- Undeclared local arrivals at or after the strict freeze leave the merged read unchanged.
The declaration inputs and the resolution stamps used by the read are held fixed. -/
theorem mergedRead_append_late (sp : Goldilocks.AC.ACParams) (s : Nat)
    (pool late : Pool n α) (ds : List (Declaration n α))
    (stamp : Ballot n α → Goldilocks.AC.ETime) (verified resolved : Ballot n α → Prop)
    (hLate : ∀ e ∈ late, Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1)) ≤
      Goldilocks.AC.ETime.of e.2) :
    mergedRead sp s (pool ++ late) ds stamp verified resolved =
      mergedRead sp s pool ds stamp verified resolved := by
  classical
  simp only [mergedRead, Pool.read, List.filter_append]
  have h : late.filter (fun (v, t) => decide (v.slot = s ∧ Goldilocks.AC.ETime.of t <
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1)))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simp [not_lt_of_ge (hLate e he)]
  rw [h, List.append_nil]

/-- The split observes the envelope store only through the presence of a signed exact
binding. For later splits it does not inspect the PTC declaration or the envelope store. -/
theorem chooseStatus_congr_held (Φ : Frame n) (anchor : Node) (s : Nat) (B : Beacon n)
    (heads votes : Declaration n Node) (ptc : PtcDeclaration n) (viable : Node → Prop)
    {signed signed' : Envelope n → Prop} {digest digest' : Nat → Nat}
    (h : FullHeld signed digest B ↔ FullHeld signed' digest' B) :
    chooseStatus Φ anchor s B heads ptc viable signed digest votes =
      chooseStatus Φ anchor s B heads ptc viable signed' digest' votes := by
  classical
  simp only [chooseStatus, h]

/-- A selected FULL child lies in the walk domain, regardless of which batch or tie decided it. -/
theorem chooseStatus_full_mem_domain {Φ : Frame n} {a s B heads ptc dom signed digest votes}
    (h : chooseStatus Φ a s B heads ptc dom signed digest votes = .full) : dom ⟨B.root, .full⟩ := by
  classical
  by_contra hn
  simp [chooseStatus, ForkChoice.selectsFull, hn] at h
  split_ifs at h

open Classical in
/-- Even with wildcard credit, every FULL scorer is faulty if honest signers neither
equivocate nor hold a vote extending FULL. A half-faulty view cannot supply a strict majority. -/
theorem full_score_le_half (Φ : Frame n) (B : Beacon n) (V : Declaration n Node)
    (faulty : Fin n → Prop)
    (hUnique : ∀ i, ¬faulty i → (V.held.filter fun v => v.signer = i).card ≤ 1)
    (hOppose : ∀ v ∈ V.held, ¬faulty v.signer → ¬Extends Φ ⟨B.root, .full⟩ v.target)
    (hHalf : 2 * (V.participants.filter faulty).card ≤ V.participants.card) :
    2 * V.score (Extends Φ ⟨B.root, .full⟩) true ≤ V.participants.card := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  have hScore : V.score (Extends Φ ⟨B.root, .full⟩) true ≤
      (V.participants.filter faulty).card := by
    unfold Declaration.score
    apply Finset.card_le_card
    intro i hi
    rw [@Finset.mem_filter _ _ _ _ _] at hi
    obtain ⟨hV, hScore⟩ := hi
    refine Finset.mem_filter.mpr ⟨hV, Classical.byContradiction fun hNot => ?_⟩
    simp only [ite_eq_right (Nat.not_lt.mpr (hUnique i hNot))] at hScore
    obtain ⟨v, hv, -, hExt⟩ := hScore
    have hvHeld : v ∈ V.held := (Finset.mem_filter.mp hv).1
    have hvSigner : v.signer = i := (Finset.mem_filter.mp hv).2
    exact hOppose v hvHeld (hvSigner ▸ hNot) hExt
  omega

/-- When both statuses are viable and the anchor has not crossed FULL, the minority
bound rules out FULL without needing any information about EMPTY's score. -/
theorem not_selectsFull_of_no_majority {Φ : Frame n} {B : Beacon n} {V : Declaration n Node}
    {anchor : Node} {viable : Node → Prop} (hEmpty : viable ⟨B.root, .empty⟩)
    (hAnchor : ¬Extends Φ ⟨B.root, .full⟩ anchor)
    (hParent : ForkChoice.parentViable Φ B)
    (hMinority : 2 * V.score (Extends Φ ⟨B.root, .full⟩) true ≤ V.participants.card) :
    ¬ForkChoice.selectsFull Φ anchor V B viable := by
  rintro ⟨-, h | h | ⟨h, -⟩ | ⟨h, -⟩⟩
  · exact h hEmpty
  · exact hAnchor h
  · exact (Nat.not_lt.mpr hMinority) h
  · exact h hParent

end Consensus.EpbsGoldilocks

end
