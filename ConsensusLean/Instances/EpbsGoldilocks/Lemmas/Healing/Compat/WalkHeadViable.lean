module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined

/-! # The head walk ends at a viable head, or at a parent of a viable current-slot child

Part (b) of `HonestHeadWalkHead` (adv6 §48 step 3, §49, §50), its walk-local core
(`headWalk_viable_or_gate`). For a walk domain `dom` over a selected set `S`:
* every block of `viableTree S` passes `dom` at PENDING (`hdomP`);
* a non-PENDING status in `dom` at a non-viable beacon has a binding child in `viableTree S`
  (`hdomBind`, the shape of `AC.domain`);
* at an older split of a non-viable beacon of `viableTree S`, FULL or EMPTY is in `dom`
  (`havail`).

Then a walk from a beacon of `viableTree S`, with a PENDING or in-domain initial status, ends at a
beacon that is a viable head or has a viable child of the walk's slot. The second case is the
fresh-FULL gate: at a fresh split with neither status in `dom` the walk stops at PENDING, and
the viable witness above the non-viable beacon is then a current-slot child (adv6 §50). A
current-slot beacon of the viable tree has no descendant, so it is itself viable. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {n : Nat}

open Classical in
/-- At an older split, a status in `dom` cannot lose to PENDING, and the chosen status is in
`dom`. -/
private theorem olderStatus_in_dom {Φ : Frame n} {B : Beacon n} {votes : Declaration n Node}
    {dom : Node → Prop} (havail : dom ⟨B.root, .full⟩ ∨ dom ⟨B.root, .empty⟩) :
    ForkChoice.olderStatus Φ votes B dom ≠ .pending ∧
      dom ⟨B.root, ForkChoice.olderStatus Φ votes B dom⟩ := by
  unfold ForkChoice.olderStatus
  dsimp only
  split
  · rename_i h
    exact ⟨by decide, h.1.1⟩
  · rename_i h
    split
    · rename_i he
      exact ⟨by decide, he⟩
    · rename_i he
      exact (h ⟨⟨havail.resolve_right he, Or.inl he⟩, Or.inl he⟩).elim

open Classical in
/-- **The head walk ends at a viable head, or at a parent of a viable current-slot child.** -/
theorem headWalk_viable_or_gate {Φ : Frame n} {a : Node} {s : Nat} {V : Declaration n Node}
    {P : Beacon n → PtcCount n} {dom : Node → Prop} {held : Envelope n → Prop}
    {S : Set (Beacon n)} (hTree : Φ.tree.Finite) (hco : Coherent Φ.tree)
    (hS : S ⊆ Φ.tree) (hslots : ∀ X ∈ Φ.tree, X.slot ≤ s)
    (hdomP : ∀ C ∈ Φ.viableTree S, dom ⟨C.root, .pending⟩)
    (hdomBind : ∀ B ∈ Φ.tree, ∀ st, st ≠ .pending → dom ⟨B.root, st⟩ → B ∉ Φ.viableHeads →
      ∃ C ∈ Φ.viableTree S, ChildBinds B C st)
    (havail : ∀ B ∈ Φ.viableTree S, B ∉ Φ.viableHeads → B.slot + 1 < s →
      dom ⟨B.root, .full⟩ ∨ dom ⟨B.root, .empty⟩)
    {B : Beacon n} {initial : Status} {fuel : Nat} (hB : B ∈ Φ.viableTree S)
    (hinit : initial = .pending ∨ dom ⟨B.root, initial⟩)
    (hf : {D ∈ Φ.tree | B.slot ≤ D.slot}.ncard ≤ fuel) :
    ∃ X ∈ Φ.tree, X.root = (headWalk Φ a s V P V dom held id fuel B initial).root ∧
      (X ∈ Φ.viableHeads ∨ ∃ C ∈ Φ.viableHeads, C.parent = some X.root ∧ C.slot = s) := by
  have hFin (b : Beacon n) : {D ∈ Φ.tree | b.slot ≤ D.slot}.Finite :=
    hTree.subset (fun _ h => h.1)
  induction fuel generalizing B initial with
  | zero =>
    have hpos := (Set.ncard_pos (hFin B)).2 ⟨B, hS hB.1, le_rfl⟩
    omega
  | succ k ih =>
    have hBt : B ∈ Φ.tree := hS hB.1
    let st := if initial = .pending then
      chooseStatus Φ a s B V (P B) dom held id V else initial
    let score (D : Beacon n) := V.score (Extends Φ ⟨D.root, .pending⟩) true
    let ok (D : Beacon n) := D ∈ Φ.tree ∧ dom ⟨D.root, .pending⟩ ∧ ChildBinds B D st ∧
      (B ∉ Φ.viableHeads ∨ D.slot = s ∨ V.participants.card < 2 * score D)
    let Best := ∃ D, ok D ∧ ∀ E, ok E → score E < score D ∨
      (score E = score D ∧ D.root ≤ E.root)
    by_cases h : Best
    · have hD := h.choose_spec.1
      have hDv : h.choose ∈ Φ.viableTree S := by
        sorry
      have hlt : {D ∈ Φ.tree | h.choose.slot ≤ D.slot}.ncard <
          {D ∈ Φ.tree | B.slot ≤ D.slot}.ncard := by
        apply Set.ncard_lt_ncard _ (hFin B)
        refine lt_of_le_not_ge (fun _ h' => ⟨h'.1, hD.2.2.1.2.1.le.trans h'.2⟩) ?_
        exact fun hsub => hD.2.2.1.2.1.not_ge (hsub ⟨hBt, le_rfl⟩).2
      change ∃ X ∈ Φ.tree, X.root = (if h' : Best then
        headWalk Φ a s V P V dom held id k h'.choose .pending
        else (⟨B.root, st⟩ : Node)).root ∧ _
      rw [dite_eq_left h]
      exact ih hDv (Or.inl rfl) (by omega)
    · have hwalk : headWalk Φ a s V P V dom held id (k + 1) B initial = ⟨B.root, st⟩ := by
        change (if h' : Best then
          headWalk Φ a s V P V dom held id k h'.choose .pending
          else (⟨B.root, st⟩ : Node)) = _
        exact dite_eq_right h
      refine ⟨B, hBt, by rw [hwalk], ?_⟩
      by_cases hv : B ∈ Φ.viableHeads
      · exact Or.inl hv
      right
      -- the viable witness above `B`
      obtain ⟨W, hWS, hWv, hBW⟩ := ProtocolBlocks.viableTree_witness hB
      -- a binding child in the viable tree would be eligible
      have noBind : ∀ C ∈ Φ.viableTree S, ¬ ChildBinds B C st := fun C hC hBC =>
        headWalk_tip_has_no_eligible_child hTree hco.1 hBt hf hBt (hS hC.1)
          (congrArg Node.root hwalk) (by rw [hwalk]; exact hBC) (hdomP C hC) (Or.inl hv)
      rcases Nat.lt_trichotomy (B.slot + 1) s with hold | hfresh | hcur
      · -- older split: a status in the domain binds a child of the viable tree
        exfalso
        have hst : st ≠ .pending ∧ dom ⟨B.root, st⟩ := by
          by_cases hp : initial = .pending
          · have hc : chooseStatus Φ a s B V (P B) dom held id V =
                ForkChoice.olderStatus Φ V B dom := by
              simp only [chooseStatus, show ¬ s ≤ B.slot by omega,
                show s ≠ B.slot + 1 by omega, ite_false]
            simp only [st, hp, ite_true, hc]
            exact olderStatus_in_dom (havail B hB hv hold)
          · simp only [st, hp, ite_false]
            exact ⟨hp, hinit.resolve_left hp⟩
        obtain ⟨C, hC, hBC⟩ := hdomBind B hBt st hst.1 hst.2 hv
        exact noBind C hC hBC
      · -- fresh split: the walk stops only at PENDING, below a current-slot viable child
        sorry
      · -- `B` is of the walk's slot: it is its own viable witness
        exfalso
        have hBs : s ≤ B.slot := by omega
        sorry

end Consensus.EpbsGoldilocks

end
