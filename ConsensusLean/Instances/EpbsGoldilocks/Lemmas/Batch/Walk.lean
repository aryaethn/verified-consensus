module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks

/-! # A head walk that follows a supported candidate

The slot-`(s+1)` comparability step of G4(b): a walk started on the line of the candidate
`b` reaches `b` when every split on the way selects the status `b`'s ancestry binds and every
descent selects the child towards `b`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat} {Φ : Frame n}

/-- The refined rank of a PENDING node is even. -/
theorem rank_pending_even (x : Beacon n) :
    2 ∣ Confirmation.rank Φ ⟨x.root, .pending⟩ := by
  unfold Confirmation.rank
  simp

/-- The first beacon edge out of a node below a node of another root. -/
theorem extends_child (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {B : Beacon n}
    (hB : B ∈ Φ.tree) {i : Status} {y : Node} (h : Extends Φ ⟨B.root, i⟩ y)
    (hne : y.root ≠ B.root) :
    ∃ st C, C ∈ Φ.tree ∧ ChildBinds B C st ∧ (i = .pending ∨ i = st) ∧
      Extends Φ ⟨C.root, .pending⟩ y := by
  rcases h.cases_head with h | ⟨c, hc, hcy⟩
  · exact (hne (by rw [← h])).elim
  obtain ⟨A, hA, hAr, hc⟩ := hc
  obtain rfl := hRoot hA hB hAr
  rcases hc with ⟨hi, hcr, hcs⟩ | ⟨hcp, C, hC, hCr, hbind⟩
  · -- a status edge, then a child edge
    rcases hcy.cases_head with h | ⟨d, hd, hdy⟩
    · exact (hne (by rw [← h, hcr])).elim
    obtain ⟨A', hA', hA'r, hd⟩ := hd
    have : A' = A := hRoot hA' hA (hA'r.trans hcr)
    subst this
    rcases hd with ⟨hp, -, -⟩ | ⟨hdp, C, hC, hCr, hbind⟩
    · exact (hcs hp).elim
    refine ⟨c.status, C, hC, hbind, Or.inl hi, ?_⟩
    have hd' : d = ⟨C.root, .pending⟩ := by
      cases d; simp only [Node.mk.injEq]; exact ⟨hCr.symm, hdp⟩
    exact hd' ▸ hdy
  · refine ⟨i, C, hC, hbind, Or.inr rfl, ?_⟩
    have hc' : c = ⟨C.root, .pending⟩ := by
      cases c; simp only [Node.mk.injEq]; exact ⟨hCr.symm, hcp⟩
    exact hc' ▸ hcy

/-- **The walk reaches the supported candidate.** -/
theorem headWalk_reaches (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a : Node} {s : Nat}
    {H V : Declaration n Node} {P : PtcDeclaration n} {dom : Node → Prop}
    {held : Envelope n → Prop} {b : Beacon n} (hb : b ∈ Φ.tree)
    (hStatus : ∀ B C st, B ∈ Φ.tree → C ∈ Φ.tree → ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ ⟨b.root, .pending⟩ → chooseStatus Φ a s B H P dom held id V = st)
    (hChild : ∀ B C st, B ∈ Φ.tree → C ∈ Φ.tree → ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ ⟨b.root, .pending⟩ →
      (dom ⟨C.root, .pending⟩ ∧ (B ∉ Φ.viableHeads ∨ C.slot = s ∨
        V.participants.card < 2 * V.score (Extends Φ ⟨C.root, .pending⟩) true)) ∧
      ∀ D ∈ Φ.tree, ChildBinds B D st → D ≠ C →
        V.score (Extends Φ ⟨D.root, .pending⟩) true < V.score (Extends Φ ⟨C.root, .pending⟩) true)
    (fuel : Nat) (B : Beacon n) (i : Status) (hB : B ∈ Φ.tree)
    (hpath : Extends Φ ⟨B.root, i⟩ ⟨b.root, .pending⟩)
    (hfuel : Confirmation.rank Φ ⟨b.root, .pending⟩ ≤ Confirmation.rank Φ ⟨B.root, i⟩ + 2 * fuel) :
    Extends Φ ⟨b.root, .pending⟩ (headWalk Φ a s H P V dom held id fuel B i) := by
  classical
  induction fuel generalizing B i with
  | zero =>
    by_cases hr : b.root = B.root
    · have hi : i = .pending := by
        by_contra hi
        have he : Extends Φ ⟨b.root, .pending⟩ ⟨B.root, i⟩ :=
          .single ⟨b, hb, rfl, Or.inl ⟨rfl, hr.symm, hi⟩⟩
        have := extends_antisymm hTree hRoot hpath he
        simp only [Node.mk.injEq] at this
        exact hi this.2
      subst hi
      rw [hr]
      exact headWalk_extends a s H V P dom held 0 B .pending hB
    · have hne : (⟨B.root, i⟩ : Node) ≠ ⟨b.root, .pending⟩ := fun h => hr (by
        simp only [Node.mk.injEq] at h; exact h.1.symm)
      have := rank_lt_of_extends hTree hRoot hpath hne
      omega
  | succ k ih =>
    by_cases hr : b.root = B.root
    · have hi : i = .pending := by
        by_contra hi
        have he : Extends Φ ⟨b.root, .pending⟩ ⟨B.root, i⟩ :=
          .single ⟨b, hb, rfl, Or.inl ⟨rfl, hr.symm, hi⟩⟩
        have := extends_antisymm hTree hRoot hpath he
        simp only [Node.mk.injEq] at this
        exact hi this.2
      subst hi
      rw [hr]
      exact headWalk_extends a s H V P dom held (k + 1) B .pending hB
    obtain ⟨st, C, hC, hbind, hist, hCb⟩ := extends_child hRoot hB hpath hr
    let status := if i = .pending then chooseStatus Φ a s B H P dom held id V else i
    have hst : status = st := by
      rcases hist with hi | hi
      · simp only [status, hi, ↓reduceIte]
        exact hStatus B C st hB hC hbind hCb
      · have : i ≠ .pending := by
          intro hp
          rw [← hi, hp] at hbind
          exact hbind.2.2
        exact (ite_eq_right_of_eq_false _ _ (eq_false this)).trans hi
    obtain ⟨⟨hdom, hgate⟩, hmax⟩ := hChild B C st hB hC hbind hCb
    let score (C : Beacon n) := V.score (Extends Φ ⟨C.root, .pending⟩) true
    let eligible (C : Beacon n) := C ∈ Φ.tree ∧ dom ⟨C.root, .pending⟩ ∧
      ChildBinds B C status ∧ (B ∉ Φ.viableHeads ∨ C.slot = s ∨ V.participants.card < 2 * score C)
    have hCe : eligible C := ⟨hC, hdom, hst ▸ hbind, hgate⟩
    have hex : ∃ C, eligible C ∧ ∀ D, eligible D → score D < score C ∨
        (score D = score C ∧ C.root ≤ D.root) := by
      refine ⟨C, hCe, fun D hD => ?_⟩
      by_cases hDC : D = C
      · subst hDC; exact Or.inr ⟨rfl, le_rfl⟩
      · exact Or.inl (hmax D hD.1 (hst ▸ hD.2.2.1) hDC)
    rw [headWalk]
    change Extends Φ _ (if h : ∃ C, eligible C ∧ ∀ D, eligible D → score D < score C ∨
          (score D = score C ∧ C.root ≤ D.root) then
        headWalk Φ a s H P V dom held id k h.choose .pending else ⟨B.root, status⟩)
    split
    swap
    · rename_i hno; exact (hno hex).elim
    rename_i hex
    have hchoose : hex.choose = C := by
      by_contra hne
      have h1 := hmax _ hex.choose_spec.1.1 (hst ▸ hex.choose_spec.1.2.2.1) hne
      rcases hex.choose_spec.2 C hCe with h2 | ⟨h2, -⟩
      · exact (lt_asymm h1 h2)
      · exact (h1.ne h2.symm)
    rw [hchoose]
    apply ih C .pending hC hCb
    -- fuel: the child's PENDING node is at least one rank above the split, and ranks of
    -- PENDING nodes are even
    have hBi : Extends Φ ⟨B.root, i⟩ ⟨B.root, st⟩ := by
      rcases hist with hi | hi
      · exact split_extends hB i st (fun h => (h hi).elim)
      · rw [hi]
    have hBC : Extends Φ ⟨B.root, st⟩ ⟨C.root, .pending⟩ :=
      .single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩
    have hne : (⟨B.root, st⟩ : Node) ≠ ⟨C.root, .pending⟩ := by
      intro h
      simp only [Node.mk.injEq] at h
      rw [h.2] at hbind
      exact hbind.2.2
    have h1 := rank_lt_of_extends hTree hRoot hBC hne
    have h2 : Confirmation.rank Φ ⟨B.root, i⟩ ≤ Confirmation.rank Φ ⟨B.root, st⟩ := by
      by_cases h : (⟨B.root, i⟩ : Node) = ⟨B.root, st⟩
      · rw [h]
      · exact (rank_lt_of_extends hTree hRoot hBi h).le
    have e1 := rank_pending_even (Φ := Φ) b
    have e2 := rank_pending_even (Φ := Φ) C
    omega

end Consensus.EpbsGoldilocks

end
