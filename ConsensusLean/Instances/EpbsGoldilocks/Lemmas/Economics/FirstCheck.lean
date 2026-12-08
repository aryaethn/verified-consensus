module
public import Mathlib.Data.Nat.Find
public import ConsensusLean.Init

/-! # The first qualifying release check

G1 picks, among all recorded release checks of the waiting builder, the first one in event and
position order whose root names an eligible block and which qualifies. This module isolates the
order argument: a nonempty set of check positions has a lexicographically first element. -/

public section

namespace Consensus.EpbsGoldilocks.Economics

/-- **A nonempty set of positions has a lexicographically first one.** -/
theorem exists_first_position (P : Nat → Nat → Prop) (h : ∃ i j, P i j) :
    ∃ i j, P i j ∧ ∀ i' j', (i' < i ∨ (i' = i ∧ j' < j)) → ¬ P i' j' := by
  classical
  let i := Nat.find (p := fun i => ∃ j, P i j) h
  have hi : ∃ j, P i j := Nat.find_spec (p := fun i => ∃ j, P i j) h
  let j := Nat.find hi
  refine ⟨i, j, Nat.find_spec hi, fun i' j' hlt hp => ?_⟩
  rcases hlt with hlt | ⟨rfl, hlt⟩
  · exact Nat.find_min (p := fun i => ∃ j, P i j) h hlt ⟨j', hp⟩
  · exact Nat.find_min hi hlt hp

/-- **G1's first-check reduction.** If some recorded check qualifies for an eligible block, then
the first such check in event and position order exists; whatever holds of every first
qualifying check (`Good`: it fired and its envelope left at that event) holds of it. -/
theorem first_check {C β : Type} (checks : Nat → List C) (root : C → Nat) (broot : β → Nat)
    (eligible : β → Prop) (qualifies : C → Prop) (Good : Nat → C → β → Prop)
    (hex : ∃ i, ∃ q ∈ checks i, ∃ B, eligible B ∧ root q = broot B ∧ qualifies q)
    (hfire : ∀ (i j : Nat) q B, (checks i)[j]? = some q → eligible B → root q = broot B →
      qualifies q → (∀ (i' j' : Nat) c, i' < i ∨ (i' = i ∧ j' < j) → (checks i')[j']? = some c →
        ∀ D, eligible D → root c = broot D → ¬ qualifies c) → Good i q B) :
    ∃ B, eligible B ∧ ∃ i j : Nat, ∃ q, (checks i)[j]? = some q ∧ root q = broot B ∧
      qualifies q ∧ (∀ i' j' : Nat, ∀ c, i' < i ∨ (i' = i ∧ j' < j) → (checks i')[j']? = some c →
        ∀ D, eligible D → root c = broot D → ¬ qualifies c) ∧ Good i q B := by
  let P := fun (i j : Nat) => ∃ q, (checks i)[j]? = some q ∧ ∃ B, eligible B ∧ root q = broot B ∧
    qualifies q
  have hP : ∃ i j, P i j := by
    obtain ⟨i, q, hq, B, hB⟩ := hex
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    exact ⟨i, j, _, List.getElem?_eq_getElem hj, B, hB⟩
  obtain ⟨i, j, ⟨q, hq, B, hB, hr, hqual⟩, hmin⟩ := exists_first_position P hP
  have hfirst : ∀ (i' j' : Nat) c, i' < i ∨ (i' = i ∧ j' < j) → (checks i')[j']? = some c →
      ∀ D, eligible D → root c = broot D → ¬ qualifies c :=
    fun i' j' c hlt hc D hD hr' hq' => hmin i' j' hlt ⟨c, hc, D, hD, hr', hq'⟩
  exact ⟨B, hB, i, j, q, hq, hr, hqual, hfirst, hfire i j q B hq hB hr hqual hfirst⟩

end Consensus.EpbsGoldilocks.Economics

end
