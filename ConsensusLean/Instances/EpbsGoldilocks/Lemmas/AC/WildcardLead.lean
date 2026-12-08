module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry

/-! # A covered node leads every edge toward it, counting equivocation wildcards

The edge input of `walk_through` for a node `b` covered by a signer set `S`: each signer of `S`
participates and either equivocates (a wildcard on every node) or holds a supported ballot at or
above `b`. With the participants plus the equivocators of `S` below twice `S`, every child on the
way to `b` passes the strict-majority gate and strictly leads its siblings. For an optimistic
quorum (`3c ≤ 4|S|`) relayed into the view, with at most `c` participants, this holds when fewer
than `c/2` signers of `S` equivocate; no honest majority above `b` is needed. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {Φ : Frame sp.n}

open Classical in
/-- **The covered child leads.** Let every signer of `S` participate in `V` and either equivocate
or hold a supported ballot at or above `b`, let `E` contain the equivocators of `S`, and let
`|participants| + |E| < 2|S|`. Then for every edge `B → C` (binding `st`) with `C`'s PENDING node
at or below `b`, `C` passes the strict-majority gate and strictly leads every other child of `B`
binding `st`. -/
theorem covered_child_leads (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {V : Declaration sp.n Node} {b : Node} (S E : Finset (Fin sp.n))
    (hS : ∀ k ∈ S, k ∈ V.participants ∧
      (1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
        ∃ a ∈ V.held, a.signer = k ∧ a ∈ V.support ∧ Extends Φ b a.target))
    (hE : ∀ k ∈ S, 1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card → k ∈ E)
    (hcount : V.participants.card + E.card < 2 * S.card)
    {B C : Beacon sp.n} {st : Status} (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree)
    (hBind : ChildBinds B C st) (hCb : Extends Φ ⟨C.root, .pending⟩ b) :
    V.participants.card < 2 * V.score (Extends Φ ⟨C.root, .pending⟩) true ∧
      ∀ D ∈ Φ.tree, ChildBinds B D st → D ≠ C →
        V.score (Extends Φ ⟨D.root, .pending⟩) true <
          V.score (Extends Φ ⟨C.root, .pending⟩) true := by
  have hSP : S ⊆ V.participants := fun k hk => (hS k hk).1
  have hlow := (score_bounds_cover (sp := sp) hRoot S hS (x := ⟨C.root, .pending⟩)).1 hCb
  refine ⟨by omega, fun D hD hBD hDC => ?_⟩
  have hoff : ¬ Extends Φ ⟨D.root, .pending⟩ b := fun h =>
    hDC (child_unique hRoot hB hD hC hBD hBind h hCb)
  have hoff' : ¬ Extends Φ b ⟨D.root, .pending⟩ := fun h =>
    hDC (child_unique hRoot hB hD hC hBD hBind .refl (hCb.trans h))
  have hup := (score_bounds_cover (sp := sp) hRoot S hS (x := ⟨D.root, .pending⟩)).2 hoff hoff'
  have hsub : (V.participants.filter fun k => k ∉ S ∨
      1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card) ⊆
      (V.participants \ S) ∪ E := by
    intro k hk
    obtain ⟨hp, hk⟩ := Finset.mem_filter.mp hk
    by_cases hkS : k ∈ S
    · exact Finset.mem_union_right _ (hE k hkS (hk.resolve_left (not_not.mpr hkS)))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hkS⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (V.participants \ S) E
  have h3 := Finset.card_sdiff_add_card_inter V.participants S
  rw [Finset.inter_eq_right.mpr hSP] at h3
  omega

open Classical in
/-- **An optimistic quorum leads.** `covered_child_leads` for a three-quarter cover of a committee
of size `c` holding all participants, with fewer than half of `c` equivocators in the cover. -/
theorem quorum_child_leads (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {V : Declaration sp.n Node} {b : Node} {c : Nat} (S E : Finset (Fin sp.n))
    (hS : ∀ k ∈ S, k ∈ V.participants ∧
      (1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
        ∃ a ∈ V.held, a.signer = k ∧ a ∈ V.support ∧ Extends Φ b a.target))
    (hE : ∀ k ∈ S, 1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card → k ∈ E)
    (hq : 3 * c ≤ 4 * S.card) (hP : V.participants.card ≤ c) (hE2 : 2 * E.card < c)
    {B C : Beacon sp.n} {st : Status} (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree)
    (hBind : ChildBinds B C st) (hCb : Extends Φ ⟨C.root, .pending⟩ b) :
    V.participants.card < 2 * V.score (Extends Φ ⟨C.root, .pending⟩) true ∧
      ∀ D ∈ Φ.tree, ChildBinds B D st → D ≠ C →
        V.score (Extends Φ ⟨D.root, .pending⟩) true <
          V.score (Extends Φ ⟨C.root, .pending⟩) true :=
  covered_child_leads hRoot S E hS hE (by omega) hB hC hBind hCb

end Consensus.EpbsGoldilocks.AC

end
