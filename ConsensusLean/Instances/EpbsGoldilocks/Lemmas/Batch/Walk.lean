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
    {H V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {b : Beacon n} (hb : b ∈ Φ.tree)
    (hStatus : ∀ B C st, B ∈ Φ.tree → C ∈ Φ.tree → ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ ⟨b.root, .pending⟩ →
        chooseStatus Φ a s B H (P B) dom held id V = st)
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
    let status := if i = .pending then chooseStatus Φ a s B H (P B) dom held id V else i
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

/-- A path out of a split never returns to the same beacon. -/
theorem split_exclusive (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {B : Beacon n}
    (hB : B ∈ Φ.tree) {s₁ s₂ : Status} (h₁ : s₁ ≠ .pending) {y : Node}
    (hy₁ : Extends Φ ⟨B.root, s₁⟩ y) (hy₂ : Extends Φ ⟨B.root, s₂⟩ y) (h₂ : s₂ ≠ .pending) :
    s₁ = s₂ := by
  have key : ∀ {u v : Status}, u ≠ .pending → Extends Φ ⟨B.root, u⟩ ⟨B.root, v⟩ → u = v := by
    intro u v hu h
    rcases h.cases_head with h | ⟨c, hc, hcy⟩
    · simp only [Node.mk.injEq] at h; exact h.2
    obtain ⟨A, hA, hAr, hc⟩ := hc
    obtain rfl := hRoot hA hB hAr
    rcases hc with ⟨hp, -, -⟩ | ⟨hcp, C, hC, hCr, hbind⟩
    · exact (hu hp).elim
    obtain ⟨X, hX, hXr, hle⟩ := slot_le_of_extends hRoot hcy hC hCr
    obtain rfl := hRoot hX hA hXr
    exact (Nat.lt_irrefl _ (lt_of_lt_of_le hbind.2.1 hle)).elim
  rcases extends_total hRoot hy₁ hy₂ with h | h
  · exact key h₁ h
  · exact (key h₂ h).symm

/-- Two children of one split on the same line are equal. -/
theorem child_unique (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {B C D : Beacon n}
    (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree) (hD : D ∈ Φ.tree) {st₁ st₂ : Status}
    (hBC : ChildBinds B C st₁) (hBD : ChildBinds B D st₂) {y : Node}
    (hCy : Extends Φ ⟨C.root, .pending⟩ y) (hDy : Extends Φ ⟨D.root, .pending⟩ y) : C = D := by
  have key : ∀ {X Y : Beacon n} {u v : Status}, X ∈ Φ.tree → Y ∈ Φ.tree → ChildBinds B X u →
      ChildBinds B Y v → Extends Φ ⟨X.root, .pending⟩ ⟨Y.root, .pending⟩ → X = Y := by
    intro X Y u v hX hY hBX hBY h
    rcases h.cases_tail with h | ⟨c, hc, hcY⟩
    · simp only [Node.mk.injEq] at h; exact hRoot hX hY h.1.symm
    obtain ⟨A, hA, hAr, hcY⟩ := hcY
    rcases hcY with ⟨-, -, hne⟩ | ⟨-, Y', hY', hY'r, hbind⟩
    · exact (hne rfl).elim
    obtain rfl := hRoot hY' hY hY'r
    have hAB : A = B := hRoot hA hB (Option.some.inj (hbind.1.symm.trans hBY.1))
    subst hAB
    obtain ⟨Z, hZ, hZr, hle⟩ := slot_le_of_extends hRoot hc hX rfl
    obtain rfl := hRoot hZ hA (hZr.trans hAr.symm)
    exact (Nat.lt_irrefl _ (lt_of_lt_of_le hBX.2.1 hle)).elim
  rcases extends_total hRoot hCy hDy with h | h
  · exact key hC hD hBC hBD h
  · exact (key hD hC hBD hBC h).symm

/-- Relabelling a presented EMPTY node to its own PENDING split stays above every ancestor that
is not an EMPTY node: from another beacon a path into the EMPTY node passes its PENDING split. -/
theorem extends_relabel (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {u y : Node}
    (hu : ∃ B ∈ Φ.tree, B.root = u.root) {P : Prop} [Decidable P]
    (hue : P → u.root = y.root → u.status ≠ .empty) (h : Extends Φ u y)
    (hP : P → y.status = .empty) :
    Extends Φ u (if P then ⟨y.root, .pending⟩ else y) := by
  split
  · rename_i hp
    have hy : y = ⟨y.root, .empty⟩ := by rw [← hP hp]
    by_cases hr : u.root = y.root
    · obtain ⟨ur, us⟩ := u
      obtain ⟨B, hB, hBr⟩ := hu
      have hue' := hue hp hr
      simp only at hr hue' hBr
      subst hr
      by_cases hup : us = .pending
      · subst hup; exact .refl
      have hy' : Extends Φ ⟨B.root, us⟩ ⟨B.root, .empty⟩ := by rw [hBr, ← hy]; exact h
      exact (hue' (split_exclusive hRoot hB hup hy' .refl (by simp))).elim
    rcases h.cases_tail with he | ⟨z, hyz, hzx⟩
    · exact (hr (by rw [he])).elim
    obtain ⟨B, -, hBz, hsplit | ⟨hxp, -⟩⟩ := id hzx
    · obtain ⟨hzp, hxr, -⟩ := hsplit
      have hz : z = ⟨y.root, .pending⟩ := by
        obtain ⟨zr, zs⟩ := z
        simp only [Node.mk.injEq]
        exact ⟨hBz.symm.trans hxr.symm, hzp⟩
      exact hz ▸ hyz
    · rw [hP hp] at hxp; cases hxp
  · exact h

/-- A relabelled node that is FULL is the node itself. -/
theorem relabel_full {y : Node} {P : Prop} [Decidable P]
    (h : (if P then ⟨y.root, .pending⟩ else y).status = .full) :
    (if P then ⟨y.root, .pending⟩ else y) = y := by
  by_cases hP : P
  · rw [ite_eq_left hP] at h; cases h
  · exact ite_eq_right hP

theorem relabel_root {y : Node} {P : Prop} [Decidable P] :
    (if P then ⟨y.root, .pending⟩ else y).root = y.root := by
  split <;> rfl

theorem relabel_pending {y : Node} {P : Prop} [Decidable P] (h : y.status = .pending) :
    (if P then ⟨y.root, .pending⟩ else y).status = .pending := by
  split
  · rfl
  · exact h

/-- An ancestor of a relabelled EMPTY node is an ancestor of the node. -/
theorem extends_of_relabel {u y : Node} (hy : ∃ B ∈ Φ.tree, B.root = y.root) {P : Prop}
    [Decidable P] (hP : P → y.status = .empty)
    (h : Extends Φ u (if P then ⟨y.root, .pending⟩ else y)) :
    Extends Φ u y := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h
    obtain ⟨B, hB, hBr⟩ := hy
    exact h.tail ⟨B, hB, hBr, Or.inl ⟨rfl, hBr.symm, by rw [hP hp]; simp⟩⟩
  · rwa [ite_eq_right hp] at h

theorem relabel_eq_of_ne {y : Node} {P : Prop} [Decidable P]
    (h : (if P then ⟨y.root, .pending⟩ else y).status ≠ .pending) :
    (if P then ⟨y.root, .pending⟩ else y) = y := by
  by_cases hP : P
  · rw [ite_eq_left hP] at h; exact (h rfl).elim
  · exact ite_eq_right hP

theorem relabel_not_of_ne {y : Node} {P : Prop} [Decidable P]
    (h : (if P then ⟨y.root, .pending⟩ else y).status ≠ .pending) : ¬P := by
  intro hP
  rw [ite_eq_left hP] at h
  exact h rfl

theorem extends_relabel_of {u y : Node} {P : Prop} [Decidable P] (h₁ : Extends Φ u y)
    (h₂ : P → Extends Φ u ⟨y.root, .pending⟩) :
    Extends Φ u (if P then ⟨y.root, .pending⟩ else y) := by
  by_cases hP : P
  · rw [ite_eq_left hP]; exact h₂ hP
  · rw [ite_eq_right hP]; exact h₁

namespace AC

variable {sp : Goldilocks.AC.ACParams} {Φ : Frame sp.n}

open Classical in
/-- **A walk under a supermajority reaches its candidate.** More than two thirds of the seats
are signers whose only held vote is a resolved vote at `b`'s PENDING node, and every node on
`b`'s line is in the walk domain. -/
theorem headWalk_majority (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {a : Node} {s : Nat}
    {H V : Declaration sp.n Node} {P : Beacon sp.n → PtcCount sp.n} {dom : Node → Prop}
    {held : Envelope sp.n → Prop} {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot < s)
    (seats Hn : Finset (Fin sp.n)) (hHs : Hn ⊆ seats) (hFault : 2 * (seats \ Hn).card < seats.card)
    (hPart : V.participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ a ∈ V.held, a.signer = k ∧ a ∈ V.support ∧
      a.target = ⟨b.root, .pending⟩ ∧ ∀ a' ∈ V.held, a'.signer = k → a' = a)
    (hDom : ∀ x, Extends Φ x ⟨b.root, .pending⟩ → dom x)
    {B : Beacon sp.n} {i : Status} (hB : B ∈ Φ.tree)
    (hpath : Extends Φ ⟨B.root, i⟩ ⟨b.root, .pending⟩) :
    Extends Φ ⟨b.root, .pending⟩ (headWalk Φ a s H P V dom held id Φ.tree.ncard B i) := by
  have hsd := Finset.card_sdiff_add_card_inter seats Hn
  rw [Finset.inter_eq_right.mpr hHs] at hsd
  have hpS := Finset.card_le_card hPart
  have up {x : Node} (hx : Extends Φ x ⟨b.root, .pending⟩) :
      Hn.card ≤ V.score (Extends Φ x) true := (score_bounds seats Hn hPart hVotes true).1 hx
  have down {x : Node} (hx : ¬ Extends Φ x ⟨b.root, .pending⟩) :
      V.score (Extends Φ x) true ≤ (seats \ Hn).card :=
    (score_bounds seats Hn hPart hVotes true).2 hx
  refine headWalk_reaches hTree hRoot hb ?_ ?_ _ B i hB hpath ?_
  · intro B C st hB hC hbind hCb
    have hCslot : C.slot ≤ b.slot := by
      obtain ⟨X, hX, hXr, hle⟩ := slot_le_of_extends hRoot hCb hC rfl
      obtain rfl := hRoot hX hb hXr
      exact hle
    have hBs : B.slot + 1 < s := by have := hbind.2.1; omega
    have hst : st ≠ .pending := fun h => by rw [h] at hbind; exact hbind.2.2
    have hline : Extends Φ ⟨B.root, st⟩ ⟨b.root, .pending⟩ :=
      (Relation.ReflTransGen.single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩).trans hCb
    have hoff {u : Status} (hu : u ≠ .pending) (hne : u ≠ st) :
        ¬ Extends Φ ⟨B.root, u⟩ ⟨b.root, .pending⟩ :=
      fun h => hne (split_exclusive hRoot hB hu h hline hst)
    unfold chooseStatus
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    unfold ForkChoice.olderStatus
    dsimp only
    cases st with
    | pending => exact (hst rfl).elim
    | full =>
      have hf := up hline
      have he := down (hoff (u := .empty) (by decide) (by decide))
      rw [ite_eq_left_of_eq_true _ _
        (eq_true ⟨⟨hDom _ hline, Or.inr (by omega)⟩, Or.inr (by omega)⟩)]
    | empty =>
      have he := up hline
      have hf := down (hoff (u := .full) (by decide) (by decide))
      rw [ite_eq_right_of_eq_false _ _ (eq_false ?_),
        ite_eq_left_of_eq_true _ _ (eq_true (hDom _ hline))]
      rintro ⟨-, h | h⟩
      · exact h (hDom _ hline)
      · omega
  · intro B C st hB hC hbind hCb
    have hs := up hCb
    refine ⟨⟨hDom _ hCb, Or.inr (Or.inr (by omega))⟩, fun D hD hbD hDC => ?_⟩
    have hDoff : ¬ Extends Φ ⟨D.root, .pending⟩ ⟨b.root, .pending⟩ :=
      fun h => hDC (child_unique hRoot hB hD hC hbD hbind h hCb)
    have := down hDoff
    omega
  · have hsub : {D ∈ Φ.tree | Extends Φ ⟨D.root, .pending⟩ ⟨b.root, .pending⟩} ⊆ Φ.tree :=
      fun _ h => h.1
    have := Set.ncard_le_ncard hsub hTree
    unfold Confirmation.rank
    simp only [ite_true]
    omega

end AC

end Consensus.EpbsGoldilocks

end
