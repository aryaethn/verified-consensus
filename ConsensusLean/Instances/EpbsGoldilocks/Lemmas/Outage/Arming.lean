module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ETime)

open Classical in
/-- Only opponents can contribute to the unlock count if each holder's held votes are
unique and each supported holder vote is compatible with the protected node. Holders
need not be represented in the declaration for this upper bound. -/
theorem unlock_count_lt_of_holders {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n}
    {D : Declaration sp.n Node} {a : Node} {opponents : Finset (Fin sp.n)}
    (hcount : 2 * opponents.card < sp.committeeSize)
    (held_unique : ∀ i ∈ D.participants, i ∉ opponents →
      ∀ v ∈ D.held, ∀ w ∈ D.held, v.signer = i → w.signer = i → v = w)
    (support_compatible : ∀ i ∈ D.participants, i ∉ opponents →
      ∀ v ∈ D.support, v.signer = i → Extends Φ a v.target ∨ Extends Φ v.target a) :
    2 * (D.participants.filter fun i =>
      1 < (D.held.filter fun v => v.signer = i).card ∨ ∃ v ∈ D.support, v.signer = i ∧
        ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)) hcount
  intro i hi
  obtain ⟨hpart, hbad⟩ := Finset.mem_filter.mp hi
  by_contra hn
  rcases hbad with hdup | ⟨v, hv, hvi, hleft, hright⟩
  · rw [Finset.one_lt_card] at hdup
    obtain ⟨v, hv, w, hw, hne⟩ := hdup
    obtain ⟨hv, hvi⟩ := Finset.mem_filter.mp hv
    obtain ⟨hw, hwi⟩ := Finset.mem_filter.mp hw
    exact hne (held_unique i hpart hn v hv w hw hvi hwi)
  · exact (support_compatible i hpart hn v hv hvi).elim hleft hright

/-- A regular update arms a slow lock above `a` when its result and the preceding
saved confirmations extend `a`. Only `a` must pass the veto: the regular result
can be vetoed for the record without blocking the slow lock. -/
theorem regular_arms_slow_lock {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {s : Nat} {a x : Node}
    (extends_total : ∀ {u v w}, Extends Φ u w → Extends Φ v w → Extends Φ u v ∨ Extends Φ v u)
    (deepest_exists : ∀ {p : Node → Prop} {u}, p u →
      (∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root) → ∃ y, Confirmation.deepest Φ p = some y)
    (extends_deepest : ∀ {p : Node → Prop} {u y}, Confirmation.deepest Φ p = some y → p u →
      (Extends Φ u y ∨ Extends Φ y u) → Extends Φ u y)
    (hresult : Confirmation.getConfirmation Φ s
      {A.headView Φ s ⊤ with support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support} =
      some x)
    (hcan : Confirmation.Candidate Φ s a) (hgen : a.root ≠ sp.genesisRoot)
    (hax : Extends Φ a x) (hVeto : ¬ veto sp A Φ t a)
    (hSaved : ∀ j : Int, (s : Int) - sp.k < j → j < s →
      ∃ w, A.saved j = some w ∧ Extends Φ a w) :
    ∃ y, Extends Φ a y ∧ Extends Φ y x ∧
      (⟨y, s, false, s + sp.k⟩ : Lock) ∈ (regular sp A Φ t s).locks := by
  classical
  let slow := fun y => (Confirmation.Candidate Φ s y ∧ y.root ≠ sp.genesisRoot ∧
    Extends Φ y x ∧ ¬ veto sp A Φ t y) ∧ ∀ j : Int, (s : Int) - sp.k < j → j < s →
      ∃ w, Function.update A.saved (s : Int) (some x) j = some w ∧ Extends Φ y w
  have ha : slow a := by
    refine ⟨⟨hcan, hgen, hax, hVeto⟩, fun j h₁ h₂ => ?_⟩
    rw [Function.update_of_ne (ne_of_lt h₂)]
    exact hSaved j h₁ h₂
  obtain ⟨y, hy⟩ := deepest_exists ha (fun _ hz => by
    obtain ⟨B, hB, _, hroot, _⟩ := hz.1.1
    exact ⟨B, hB, hroot⟩)
  have hyx : Extends Φ y x := by
    simp only [Confirmation.deepest] at hy
    split at hy
    · rename_i h
      cases hy
      exact h.choose_spec.1.1.2.2.1
    · contradiction
  refine ⟨y, extends_deepest hy ha (extends_total hax hyx), hyx, ?_⟩
  unfold regular
  dsimp only
  rw [hresult]
  dsimp only
  change (⟨y, s, false, s + sp.k⟩ : Lock) ∈
    _ ++ ((Confirmation.deepest Φ slow).map _).toList ++ live sp A Φ t
  rw [hy]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

open Classical in
/-- A live lock stays above the protected node across unlock if the batch does not
have half a committee counted against that node. The same lock label and expiry
survive even when the target is moved to a shallower ancestor. -/
theorem unlock_keeps_armed_lock {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {batch : Nat} {D : Declaration sp.n Node} {a : Node} {l : Lock}
    (extends_total : ∀ {u v w}, Extends Φ u w → Extends Φ v w → Extends Φ u v ∨ Extends Φ v u)
    (deepest_exists : ∀ {p : Node → Prop} {u}, p u →
      (∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root) → ∃ y, Confirmation.deepest Φ p = some y)
    (extends_deepest : ∀ {p : Node → Prop} {u y}, Confirmation.deepest Φ p = some y → p u →
      (Extends Φ u y ∨ Extends Φ y u) → Extends Φ u y)
    (hl : l ∈ live sp A Φ t) (hFp : Extends Φ ⟨Φ.F.root, .pending⟩ a)
    (hap : Extends Φ a l.target)
    (root_of_between : ∀ y, Extends Φ ⟨Φ.F.root, .pending⟩ y → Extends Φ y l.target →
      ∃ B ∈ Φ.tree, B.root = y.root)
    (hcount : 2 * (D.participants.filter fun i =>
      1 < (D.held.filter fun v => v.signer = i).card ∨ ∃ v ∈ D.support, v.signer = i ∧
        ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a).card < sp.committeeSize) :
    ∃ y, Extends Φ a y ∧ {l with target := y} ∈ (unlock sp A Φ t D batch).locks := by
  let allowed := fun y => Extends Φ ⟨Φ.F.root,.pending⟩ y ∧ Extends Φ y l.target ∧
    2 * (D.participants.filter fun i =>
      1 < (D.held.filter fun v => v.signer = i).card ∨ ∃ v ∈ D.support, v.signer = i ∧
        ¬ Extends Φ y v.target ∧ ¬ Extends Φ v.target y).card < sp.committeeSize
  have ha : allowed a := ⟨hFp, hap, hcount⟩
  obtain ⟨y, hy⟩ := deepest_exists ha (fun y hy => root_of_between y hy.1 hy.2.1)
  have hyl : Extends Φ y l.target := by
    simp only [Confirmation.deepest] at hy
    split at hy
    · rename_i h
      cases hy
      exact h.choose_spec.1.2.1
    · contradiction
  unfold unlock
  dsimp only
  by_cases hbatch : l.slot < batch
  · refine ⟨y, extends_deepest hy ha (extends_total hap hyl), List.mem_map.mpr ⟨l, hl, ?_⟩⟩
    rw [ite_eq_left hbatch]
    change {l with target := (Confirmation.deepest Φ allowed).getD ⟨Φ.F.root, .pending⟩} = _
    rw [hy, Option.getD_some]
  · exact ⟨l.target, hap, List.mem_map.mpr ⟨l, hl, ite_eq_right hbatch⟩⟩

end Consensus.EpbsGoldilocks.AC

end
