module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun

/-! # The optimistic beacon read: a HEAD vote stays in the reader's support

G4(b) conjunct 2 reads the candidate at the latest arrival of the honest votes of its batch. A
vote in a reader's slot-`s` support at cut `i` is still there at a later cut `k` of the same reader
with no restart in between, while the block its PENDING target names stays above the finalized
tip: the pool keeps the vote (`heads_persist`), the AC block entries keep the target's stamp
finite (`blocks_persist`), and the store keeps the block (`store_tree_mono_atCut`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A finite stamp comes from an entry satisfying the predicate. -/
private theorem exists_of_stamp_lt_top {α : Type} {entries : List (α × Time)} {ok : α → Prop} :
    State.stamp entries ok < ⊤ → ∃ e ∈ entries, ok e.1 := by
  classical
  unfold State.stamp
  suffices h : ∀ (l : List (α × Time)) (u : Goldilocks.AC.ETime),
      l.foldl (fun u e => if ok e.1 then min u (Goldilocks.AC.ETime.of e.2) else u) u < ⊤ →
      u < ⊤ ∨ ∃ e ∈ l, ok e.1 by
    intro hs
    rcases h entries ⊤ hs with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  intro l
  induction l with
  | nil => exact fun u h => Or.inl h
  | cons e l ih =>
    intro u h
    rcases ih _ h with h' | ⟨e', he', hok⟩
    · by_cases hok : ok e.1
      · exact Or.inr ⟨e, List.mem_cons_self, hok⟩
      · simp only [hok, ↓reduceIte] at h'
        exact Or.inl h'
    · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hok⟩

/-- An entry satisfying the predicate makes the stamp finite. -/
private theorem stamp_lt_top_of_mem {α : Type} {entries : List (α × Time)} {ok : α → Prop}
    {e : α × Time} (he : e ∈ entries) (hok : ok e.1) : State.stamp entries ok < ⊤ := by
  classical
  unfold State.stamp
  suffices h : ∀ (l : List (α × Time)) (u : Goldilocks.AC.ETime), (u < ⊤ ∨ e ∈ l) →
      l.foldl (fun u e => if ok e.1 then min u (Goldilocks.AC.ETime.of e.2) else u) u < ⊤ from
    h entries ⊤ (Or.inr he)
  intro l
  induction l with
  | nil =>
    intro u h
    rcases h with h | h
    · exact h
    · cases h
  | cons x l ih =>
    intro u h
    refine ih _ ?_
    rcases h with h | h
    · left
      dsimp only
      split
      · exact lt_of_le_of_lt (min_le_left _ _) h
      · exact h
    · rcases List.mem_cons.mp h with rfl | h
      · left
        simp only [hok, ↓reduceIte]
        exact lt_of_le_of_lt (min_le_right _ _) (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))
      · exact Or.inr h

/-- Support of the full slot view: a held vote of the slot whose stamp is finite. -/
theorem mem_headView_top_support {n : Nat} {A : State n} {Φ : Frame n} {s : Nat}
    {a : HeadVote n} : a ∈ (A.headView Φ s ⊤).support ↔
      (∃ u, (a, u) ∈ A.heads ∧ a.slot = s) ∧ A.headStamp Φ a < ⊤ := by
  classical
  unfold State.headView Pool.read
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, ⟨hx, hs, -⟩, rfl⟩, h⟩
    exact ⟨⟨x.2, hx, hs⟩, h⟩
  · rintro ⟨⟨u, hu, hs⟩, h⟩
    exact ⟨⟨(a, u), ⟨hu, hs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top u)⟩, rfl⟩, h⟩

/-- **A vote stays in the reader's support.** -/
theorem headSupport_persist (hv : (epbsSystem ep V).Valid r) (y : V) {i k : Nat} (hik : i ≤ k)
    (hk : k ≤ r.2.events.length)
    (hno : ∀ j, i ≤ j → j < k → ∀ w, r.2.events[j]? ≠ some (.restart y w)) {s : Nat}
    {a : HeadVote (Fintype.card V)}
    (ha : a ∈ ((Reads.atCut r y i).node.ac.headView
      (Goldilocks.Node.frame (Reads.atCut r y i).node) s ⊤).support)
    (hpend : a.target.status = .pending)
    (hFB : ∀ B ∈ (Reads.atCut r y k).node.fg.tree, B.root = a.target.root →
      (Reads.atCut r y k).node.fg.Anc (Reads.atCut r y k).node.fg.F B) :
    a ∈ ((Reads.atCut r y k).node.ac.headView
      (Goldilocks.Node.frame (Reads.atCut r y k).node) s ⊤).support := by
  classical
  have htree : (Reads.atCut r y i).node.fg.tree ⊆ (Reads.atCut r y k).node.fg.tree := by
    clear ha hFB hno
    induction k, hik using Nat.le_induction with
    | base => exact fun _ h => h
    | succ m _ ih => exact fun _ h => store_tree_mono_atCut r y (by omega) (ih (by omega) h)
  obtain ⟨⟨u, hu, hs⟩, hst⟩ := mem_headView_top_support.mp ha
  refine mem_headView_top_support.mpr ⟨⟨u, Family.heads_persist hv y hik hno _ hu, hs⟩, ?_⟩
  unfold State.headStamp at hst ⊢
  split at hst
  · rename_i hB
    obtain ⟨B, hB, hBr, hBs, hBp⟩ := hB
    have hBk := htree hB.1
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨B, ⟨hBk, hFB B hBk hBr⟩, hBr, hBs, hBp⟩)]
    unfold State.targetStamp at hst ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hpend]; decide))] at hst ⊢
    obtain ⟨e, he, hok⟩ := exists_of_stamp_lt_top hst
    exact stamp_lt_top_of_mem (Family.blocks_persist hv y hik he) hok
  · exact absurd hst (lt_irrefl _)

end Consensus.EpbsGoldilocks

end
