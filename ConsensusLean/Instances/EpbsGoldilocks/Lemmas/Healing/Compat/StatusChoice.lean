module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.ForkChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.StatusSelection

/-! # The walk's status choice at a split

At an older split (walk slot at least `B.slot + 2`) `chooseStatus` is `olderStatus`
(Spec/ForkChoice.lean:53-61, 67-80): a carried cover, a set of signers each with one resolved
ballot extending `⟨B, st⟩` and enough of them to outweigh the committee's remainder and the
cover's own equivocations, elects `st` (`chooseStatus_of_carried_cover`, the form of
`selectsFull_of_carried_cover`, StatusSelection.lean, in which an equivocating member need carry
no ballot: an equivocation counts for every status). A walk that reaches `B` undecided and elects
`st` there ends at or above `⟨B, st⟩` (`headWalk_status_at`), and a walk that starts below
`⟨B, PENDING⟩` and ends above it reaches `B` undecided (`headWalk_through`). The fresh split
(`s = B.slot + 1`, with the PTC tie-break) is not covered here. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat} {Φ : Frame n}

open Classical in
/-- The scores of a cover whose members carry `p` or equivocate (an equivocation counts for
every predicate in `Declaration.score`): `p` outscores an exclusive `q` and half the
participants. The form of `score_of_cover` (StatusSelection.lean) with equivocators allowed to
carry no ballot. -/
private theorem score_of_count_cover (V : Declaration n Node) (p q : Node → Prop)
    (S K : Finset (Fin n)) (hSK : S ⊆ K) (hVK : V.participants ⊆ K)
    (hCarry : ∀ i ∈ S, 1 < (V.held.filter fun v => v.signer = i).card ∨
      ∃ v ∈ V.held, v.signer = i ∧ v ∈ V.support ∧ p v.target)
    (hExclusive : ∀ x, p x → ¬ q x)
    (hMargin : K.card + (S.filter fun i => 1 < (V.held.filter fun v => v.signer = i).card).card <
      2 * S.card) :
    V.participants.card < 2 * V.score p true ∧ V.score q true < V.score p true := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  let own (i : Fin n) := V.held.filter fun v => v.signer = i
  let equiv := S.filter fun i => 1 < (own i).card
  have hLower : S.card ≤ V.score p true := by
    unfold Declaration.score
    apply Finset.card_le_card
    intro i hi
    rw [@Finset.mem_filter _ _ _ _ _]
    rcases hCarry i hi with hE | ⟨v, hv, hSign, hSup, hp⟩
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.lt_of_succ_lt hE)
      obtain ⟨hv, hSign⟩ := Finset.mem_filter.mp hv
      refine ⟨Finset.mem_image.mpr ⟨v, hv, hSign⟩, ?_⟩
      change (if 1 < (own i).card then true = true
        else ∃ w ∈ own i, w ∈ V.support ∧ p w.target)
      split
      · rfl
      · rename_i h
        exact (h (by convert hE)).elim
    · refine ⟨Finset.mem_image.mpr ⟨v, hv, hSign⟩, ?_⟩
      change (if 1 < (own i).card then true = true
        else ∃ w ∈ own i, w ∈ V.support ∧ p w.target)
      split
      · rfl
      · exact ⟨v, Finset.mem_filter.mpr ⟨hv, hSign⟩, hSup, hp⟩
  have hUpper : V.score q true ≤ ((K \ S) ∪ equiv).card := by
    unfold Declaration.score
    apply Finset.card_le_card
    intro i hi
    rw [@Finset.mem_filter _ _ _ _ _] at hi
    obtain ⟨hiV, hq⟩ := hi
    change (if 1 < (own i).card then true = true
      else ∃ w ∈ own i, w ∈ V.support ∧ q w.target) at hq
    by_cases hiS : i ∈ S
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiS, by_contra fun h => ?_⟩)
      simp only [ite_eq_right h] at hq
      obtain ⟨w, hw, -, hqw⟩ := hq
      rcases hCarry i hiS with hE | ⟨v, hv, hSign, -, hpv⟩
      · exact h hE
      have hEq := Finset.card_le_one.mp (Nat.le_of_not_gt h) v
        (Finset.mem_filter.mpr ⟨hv, hSign⟩) w hw
      exact hExclusive w.target (hEq ▸ hpv) hqw
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hVK hiV, hiS⟩)
  have hV := Finset.card_le_card hVK
  have hUnion := hUpper.trans (Finset.card_union_le _ _)
  have hDiff := Finset.card_sdiff_add_card_eq_card hSK
  have hMargin' : K.card + equiv.card < 2 * S.card := hMargin
  omega

/-- **The older split elects the carried status.** -/
theorem chooseStatus_of_carried_cover {a : Node} {s : Nat} {B : Beacon n}
    {H V : Declaration n Node} {ptc : PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} (hs : B.slot + 2 ≤ s) (full : Bool) (S K : Finset (Fin n))
    (hSK : S ⊆ K) (hVK : V.participants ⊆ K)
    (hCarry : ∀ i ∈ S, 1 < (V.held.filter fun v => v.signer = i).card ∨
      ∃ v ∈ V.held, v.signer = i ∧ v ∈ V.support ∧
        Extends Φ ⟨B.root, if full then .full else .empty⟩ v.target)
    (hExclusive : ∀ x, Extends Φ ⟨B.root, .full⟩ x → ¬ Extends Φ ⟨B.root, .empty⟩ x)
    (hDom : dom ⟨B.root, if full then .full else .empty⟩)
    (hMargin : K.card + (S.filter fun i => 1 < (V.held.filter fun v => v.signer = i).card).card
      < 2 * S.card) :
    chooseStatus Φ a s B H ptc dom held id V = if full then .full else .empty := by
  unfold chooseStatus
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  cases full with
  | true =>
    have h := score_of_count_cover V _ _ S K hSK hVK hCarry hExclusive hMargin
    simp only [↓reduceIte] at hDom h
    simp [ForkChoice.olderStatus, hDom, h.1, Nat.le_of_lt h.2]
  | false =>
    have h := score_of_count_cover V _ _ S K hSK hVK hCarry (fun x he hf => hExclusive x hf he)
      hMargin
    simp only [Bool.false_eq_true, ite_false] at hDom h
    simp [ForkChoice.olderStatus, hDom, Nat.not_le_of_lt h.2]

/-- **A walk that elects `st` at `B` ends at or above `⟨B, st⟩`.** -/
theorem headWalk_status_at {a : Node} {s : Nat} {H V : Declaration n Node}
    {P : Beacon n → PtcCount n} {dom : Node → Prop} {held : Envelope n → Prop} {B : Beacon n}
    (hB : B ∈ Φ.tree) {st : Status} (hst : chooseStatus Φ a s B H (P B) dom held id V = st)
    (fuel : Nat) :
    Extends Φ ⟨B.root, st⟩ (headWalk Φ a s H P V dom held id fuel B .pending) := by
  classical
  let status : Status := if (Status.pending : Status) = .pending then
    chooseStatus Φ a s B H (P B) dom held id V else .pending
  have hs : status = st := (ite_eq_left_of_eq_true _ _ (eq_true rfl)).trans hst
  cases fuel with
  | zero =>
    rw [headWalk]
    change Extends Φ ⟨B.root, st⟩ ⟨B.root, status⟩
    rw [hs]
  | succ k =>
    let score (C : Beacon n) := V.score (Extends Φ ⟨C.root, .pending⟩) true
    let eligible (C : Beacon n) := C ∈ Φ.tree ∧ dom ⟨C.root, .pending⟩ ∧
      ChildBinds B C status ∧ (B ∉ Φ.viableHeads ∨ C.slot = s ∨ V.participants.card < 2 * score C)
    rw [headWalk]
    change Extends Φ ⟨B.root, st⟩
      (if h : ∃ C, eligible C ∧ ∀ D, eligible D → score D < score C ∨
          (score D = score C ∧ C.root ≤ D.root) then
        headWalk Φ a s H P V dom held id k h.choose .pending else ⟨B.root, status⟩)
    split
    · rename_i h
      have hC := h.choose_spec.1
      have hbind : ChildBinds B h.choose st := hs ▸ hC.2.2.1
      have hstep : Extends Φ ⟨B.root, st⟩ ⟨h.choose.root, .pending⟩ :=
        .single ⟨B, hB, rfl, Or.inr ⟨rfl, h.choose, hC.1, rfl, hbind⟩⟩
      exact hstep.trans (headWalk_extends a s H V P dom held k _ .pending hC.1)
    · rw [hs]

private theorem pred_unique (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {x a b : Node} (ha : RefinedEdge Φ a x) (hb : RefinedEdge Φ b x) : a = b := by
  obtain ⟨A, hA, hAr, ha | ha⟩ := ha
  · obtain ⟨B, hB, hBr, hb | hb⟩ := hb
    · cases a; cases b
      exact (Node.mk.injEq ..).mpr ⟨hAr.symm.trans (ha.2.1.symm.trans (hb.2.1.trans hBr)),
        ha.1.trans hb.1.symm⟩
    · exact (ha.2.2 hb.1).elim
  · obtain ⟨B, hB, hBr, hb | hb⟩ := hb
    · exact (hb.2.2 ha.1).elim
    · obtain ⟨_, X, hX, hXr, hAX⟩ := ha
      obtain ⟨_, Y, hY, hYr, hBY⟩ := hb
      obtain rfl := hRoot hX hY (hXr.trans hYr.symm)
      obtain rfl := hRoot hA hB (Option.some.inj (hAX.1.symm.trans hBY.1))
      have hs : a.status = b.status := by
        cases hsa : a.status <;> cases hsb : b.status <;> simp_all [ChildBinds]
      cases a; cases b
      exact (Node.mk.injEq ..).mpr ⟨hAr.symm.trans hBr, hs⟩

/-- A refined path either stays at its start's root, starting PENDING unless empty, or reaches
a beacon of strictly larger slot. -/
theorem root_or_slot_lt (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {a b : Node} (h : Extends Φ a b) {A : Beacon n} (hA : A ∈ Φ.tree) (ha : A.root = a.root) :
    (b.root = a.root ∧ (a.status = .pending ∨ a = b)) ∨
      ∃ C ∈ Φ.tree, C.root = b.root ∧ A.slot < C.slot := by
  induction h with
  | refl => exact Or.inl ⟨rfl, Or.inr rfl⟩
  | @tail x y _ he ih =>
    obtain ⟨X, hX, hXx, he | ⟨_, C, hC, hCy, hbind⟩⟩ := he
    · rcases ih with ⟨hr, hp⟩ | ⟨C, hC, hCx, hlt⟩
      · refine Or.inl ⟨he.2.1.trans (hXx.trans hr), ?_⟩
        rcases hp with hp | rfl
        · exact Or.inl hp
        · exact Or.inl he.1
      · exact Or.inr ⟨C, hC, hCx.trans (hXx.symm.trans he.2.1.symm), hlt⟩
    · refine Or.inr ⟨C, hC, hCy, ?_⟩
      rcases ih with ⟨hr, -⟩ | ⟨D, hD, hDx, hlt⟩
      · obtain rfl := hRoot hX hA (hXx.trans (hr.trans ha.symm))
        exact hbind.2.1
      · obtain rfl := hRoot hX hD (hXx.trans hDx.symm)
        exact hlt.trans hbind.2.1

private theorem slot_lt_of_extends_ne (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {X Y : Beacon n} (hX : X ∈ Φ.tree) (hY : Y ∈ Φ.tree) {i j : Status}
    (h : Extends Φ ⟨X.root, i⟩ ⟨Y.root, j⟩) (hne : X.root ≠ Y.root) : X.slot < Y.slot := by
  rcases root_or_slot_lt hRoot h hX rfl with ⟨hr, -⟩ | ⟨C, hC, hCr, hlt⟩
  · exact (hne hr.symm).elim
  · obtain rfl := hRoot hC hY hCr
    exact hlt

/-- **A walk that passes `B` from below elects `B`'s status there.** If the walk starts at a
node `⟨X, i⟩` not above `⟨B, PENDING⟩` and ends above `⟨B, PENDING⟩`, it visits `B` undecided,
so its output extends `⟨B, chooseStatus …⟩`. -/
theorem headWalk_through (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a : Node}
    {s : Nat} {H V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {B : Beacon n} (hB : B ∈ Φ.tree) (fuel : Nat) (X : Beacon n)
    (i : Status) (hX : X ∈ Φ.tree) (hbelow : ¬ Extends Φ ⟨B.root, .pending⟩ ⟨X.root, i⟩)
    (hpass : Extends Φ ⟨B.root, .pending⟩ (headWalk Φ a s H P V dom held id fuel X i)) :
    Extends Φ ⟨B.root, chooseStatus Φ a s B H (P B) dom held id V⟩
      (headWalk Φ a s H P V dom held id fuel X i) := by
  classical
  have hXB : X.root ≠ B.root := fun he => hbelow (by
    rw [he]
    exact split_extends hB .pending i (fun h => (h rfl).elim))
  -- `⟨X, i⟩` is below `⟨B, PENDING⟩`, so `X` has a smaller slot
  have below : ∀ y, Extends Φ ⟨X.root, i⟩ y → Extends Φ ⟨B.root, .pending⟩ y →
      X.slot < B.slot := fun y hx hb => by
    rcases extends_total hRoot hx hb with h | h
    · exact slot_lt_of_extends_ne hRoot hX hB h hXB
    · exact (hbelow h).elim
  let status := if i = .pending then chooseStatus Φ a s X H (P X) dom held id V else i
  have hs : Extends Φ ⟨X.root, i⟩ ⟨X.root, status⟩ :=
    split_extends hX _ _ (fun h => ite_eq_right h)
  -- the walk cannot stop at `X`
  have here (hp : Extends Φ ⟨B.root, .pending⟩ ⟨X.root, status⟩) : False :=
    absurd (slot_lt_of_extends_ne hRoot hB hX hp (Ne.symm hXB)) (not_lt.mpr (below _ hs hp).le)
  cases fuel with
  | zero =>
    rw [headWalk] at hpass ⊢
    exact (here hpass).elim
  | succ k =>
    let score (C : Beacon n) := V.score (Extends Φ ⟨C.root, .pending⟩) true
    let eligible (C : Beacon n) := C ∈ Φ.tree ∧ dom ⟨C.root, .pending⟩ ∧
      ChildBinds X C status ∧ (X ∉ Φ.viableHeads ∨ C.slot = s ∨ V.participants.card < 2 * score C)
    have hw : headWalk Φ a s H P V dom held id (k + 1) X i =
        if h : ∃ C, eligible C ∧ ∀ D, eligible D → score D < score C ∨
          (score D = score C ∧ C.root ≤ D.root) then
        headWalk Φ a s H P V dom held id k h.choose .pending else ⟨X.root, status⟩ := by
      rw [headWalk]
    rw [hw] at hpass ⊢
    by_cases h : ∃ C, eligible C ∧ ∀ D, eligible D → score D < score C ∨
          (score D = score C ∧ C.root ≤ D.root)
    · rw [dite_eq_left h] at hpass ⊢
      have hC := h.choose_spec.1
      have hedge : RefinedEdge Φ ⟨X.root, status⟩ ⟨h.choose.root, .pending⟩ :=
        ⟨X, hX, rfl, Or.inr ⟨rfl, h.choose, hC.1, rfl, hC.2.2.1⟩⟩
      by_cases hCB : h.choose.root = B.root
      · obtain rfl : h.choose = B := hRoot hC.1 hB hCB
        exact headWalk_status_at hB rfl k
      · refine headWalk_through hRoot hB k _ _ hC.1 (fun hp => ?_) hpass
        have hx : Extends Φ ⟨X.root, i⟩ (headWalk Φ a s H P V dom held id k h.choose .pending) :=
          (hs.tail hedge).trans (headWalk_extends a s H V P dom held k _ .pending hC.1)
        have hlt := below _ hx hpass
        rcases hp.cases_tail with he | ⟨c, hc, hce⟩
        · exact hCB (congrArg Node.root he)
        · obtain rfl := pred_unique hRoot hce hedge
          exact here hc
    · rw [dite_eq_right h] at hpass
      exact (here hpass).elim

end Consensus.EpbsGoldilocks

end
