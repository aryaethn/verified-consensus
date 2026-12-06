module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk

/-! # An honest later-slot HEAD vote above a FULL candidate

The conjunct-4 form of the next-slot vote step (Batch/Walk, Batch/NextComparable): the candidate
is `P = ⟨b, FULL⟩` and the batch's honest votes are anywhere above it (an equivocating proposer
of `b`'s next slot may split them between FULL-binding children), not at it. The walk reaches
`⟨b, PENDING⟩` by the descent of `headWalk_reaches`, since nodes off `P`'s line get only faulty
support; at `b` a voter of a slot after `b.slot + 1` splits FULL (`olderStatus`: the FULL side
has every honest vote, the EMPTY side none); so the head, and the vote, are at or above `P`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat} {Φ : Frame n}

/-- An edge into a FULL node comes from its PENDING node. -/
theorem extends_full_cases {a : Node} {B : Beacon n} (h : Extends Φ a ⟨B.root, .full⟩) :
    a = ⟨B.root, .full⟩ ∨ Extends Φ a ⟨B.root, .pending⟩ := by
  rcases h.cases_tail with h | ⟨c, hac, hc⟩
  · exact Or.inl h.symm
  obtain ⟨A, hA, hAr, hc⟩ := hc
  rcases hc with ⟨hi, hcr, -⟩ | ⟨hcp, -⟩
  · right
    have : c = ⟨B.root, .pending⟩ := by
      cases c
      simp only [Node.mk.injEq]
      exact ⟨(hcr.trans hAr).symm, hi⟩
    exact this ▸ hac
  · simp at hcp

/-- The two resolved nodes of one beacon are incomparable. -/
theorem full_empty_incomparable (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {B : Beacon n} (hB : B ∈ Φ.tree) :
    ¬ Extends Φ ⟨B.root, .empty⟩ ⟨B.root, .full⟩ ∧ ¬ Extends Φ ⟨B.root, .full⟩ ⟨B.root, .empty⟩ :=
  ⟨fun h => absurd (split_exclusive hRoot hB (by decide) h .refl (by decide)) (by decide),
    fun h => absurd (split_exclusive hRoot hB (by decide) h .refl (by decide)) (by decide)⟩

/-- **A walk under a supermajority above `⟨b, FULL⟩` reaches it.** -/
theorem headWalk_top {a : Node} {s : Nat} {H V : Declaration n Node}
    {P : Beacon n → PtcCount n} {dom : Node → Prop} {held : Envelope n → Prop} {B : Beacon n}
    (hB : B ∈ Φ.tree) (hst : chooseStatus Φ a s B H (P B) dom held id V = .full) (fuel : Nat) :
    Extends Φ ⟨B.root, .full⟩ (headWalk Φ a s H P V dom held id fuel B .pending) := by
  classical
  cases fuel with
  | zero =>
    unfold headWalk
    simp only [↓reduceIte, hst]
    exact .refl
  | succ k =>
    rw [headWalk]
    simp only [↓reduceIte, hst]
    split
    · rename_i hex
      obtain ⟨⟨hC, -, hbind, -⟩, -⟩ := hex.choose_spec
      have hBC : Extends Φ ⟨B.root, .full⟩ ⟨hex.choose.root, .pending⟩ :=
        .single ⟨B, hB, rfl, Or.inr ⟨rfl, _, hC, rfl, hbind⟩⟩
      exact hBC.trans (headWalk_extends a s H V P dom held k _ .pending hC)
    · exact .refl

/-- **The walk reaches the FULL candidate.** `headWalk_reaches` with the split at `b` itself
selecting FULL (`hTop`). -/
theorem headWalk_reaches_full (hTree : Φ.tree.Finite)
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
    (hTop : chooseStatus Φ a s b H (P b) dom held id V = .full)
    (fuel : Nat) (B : Beacon n) (i : Status) (hB : B ∈ Φ.tree)
    (hpath : Extends Φ ⟨B.root, i⟩ ⟨b.root, .pending⟩)
    (hfuel : Confirmation.rank Φ ⟨b.root, .pending⟩ ≤ Confirmation.rank Φ ⟨B.root, i⟩ + 2 * fuel) :
    Extends Φ ⟨b.root, .full⟩ (headWalk Φ a s H P V dom held id fuel B i) := by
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
      obtain rfl : B = b := hRoot hB hb hr.symm
      exact headWalk_top hB hTop 0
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
      obtain rfl : B = b := hRoot hB hb hr.symm
      exact headWalk_top hB hTop (k + 1)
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

namespace AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {Φ : Frame sp.n} {A : State sp.n} {t : Time}

open Classical in
/-- Honest signers whose only held vote is above `x₀` are counted for every ancestor of `x₀`,
and for no node off `x₀`'s line. -/
theorem score_bounds_above (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {D : Declaration sp.n Node} {x₀ x : Node} (seats H : Finset (Fin sp.n))
    (hPart : D.participants ⊆ seats)
    (hVotes : ∀ k ∈ H, ∃ a ∈ D.held, a.signer = k ∧ a ∈ D.support ∧ Extends Φ x₀ a.target ∧
      ∀ a' ∈ D.held, a'.signer = k → a' = a) (w : Bool := false) :
    (Extends Φ x x₀ → H.card ≤ D.score (Extends Φ x) w) ∧
      (¬ Extends Φ x x₀ ∧ ¬ Extends Φ x₀ x → D.score (Extends Φ x) w ≤ (seats \ H).card) := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  have hown {k} (hk : k ∈ H) : ∃ a ∈ D.held, a.signer = k ∧ a ∈ D.support ∧
      Extends Φ x₀ a.target ∧ D.held.filter (fun v => v.signer = k) = {a} := by
    obtain ⟨a, ha, hka, hs, hb, hu⟩ := hVotes k hk
    refine ⟨a, ha, hka, hs, hb, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu v h.1 h.2, fun h => h ▸ ⟨ha, hka⟩⟩
  constructor
  · intro hxb
    apply Finset.card_le_card
    intro k hk
    obtain ⟨a, ha, rfl, hs, hb, he⟩ := hown hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    rw [he]
    simp only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton,
      exists_eq_left]
    exact ⟨hs, hxb.trans hb⟩
  · intro hxb
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hp, hk⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_sdiff.mpr ⟨hPart hp, fun hkH => ?_⟩
    obtain ⟨a, -, -, -, hb, he⟩ := hown hkH
    rw [he] at hk
    simp only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton,
      exists_eq_left] at hk
    rcases extends_total hRoot hb hk.2 with h | h
    · exact hxb.2 h
    · exact hxb.1 h

open Classical in
/-- **A walk under a supermajority above `⟨b, FULL⟩` reaches it.** More than two thirds of the
seats are signers whose only held vote is resolved and above `⟨b, FULL⟩`, the voter's slot is
after `b.slot + 1`, and every node at or below `⟨b, FULL⟩` is in the walk domain. -/
theorem headWalk_majority_full (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {a : Node} {s : Nat}
    {H V : Declaration sp.n Node} {P : Beacon sp.n → PtcCount sp.n} {dom : Node → Prop}
    {held : Envelope sp.n → Prop} {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot + 1 < s)
    (seats Hn : Finset (Fin sp.n)) (hHs : Hn ⊆ seats) (hFault : 2 * (seats \ Hn).card < seats.card)
    (hPart : V.participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ a ∈ V.held, a.signer = k ∧ a ∈ V.support ∧
      Extends Φ ⟨b.root, .full⟩ a.target ∧ ∀ a' ∈ V.held, a'.signer = k → a' = a)
    (hDom : ∀ x, Extends Φ x ⟨b.root, .full⟩ → dom x)
    {B : Beacon sp.n} {i : Status} (hB : B ∈ Φ.tree)
    (hpath : Extends Φ ⟨B.root, i⟩ ⟨b.root, .pending⟩) :
    Extends Φ ⟨b.root, .full⟩ (headWalk Φ a s H P V dom held id Φ.tree.ncard B i) := by
  have hsd := Finset.card_sdiff_add_card_inter seats Hn
  rw [Finset.inter_eq_right.mpr hHs] at hsd
  have hpS := Finset.card_le_card hPart
  have hbP : Extends Φ ⟨b.root, .pending⟩ ⟨b.root, .full⟩ :=
    split_extends hb .pending .full (fun h => absurd h (by decide))
  have up {x : Node} (hx : Extends Φ x ⟨b.root, .full⟩) :
      Hn.card ≤ V.score (Extends Φ x) true :=
    (score_bounds_above hRoot seats Hn hPart hVotes true).1 hx
  have down {x : Node} (hx : ¬ Extends Φ x ⟨b.root, .full⟩ ∧ ¬ Extends Φ ⟨b.root, .full⟩ x) :
      V.score (Extends Φ x) true ≤ (seats \ Hn).card :=
    (score_bounds_above hRoot seats Hn hPart hVotes true).2 hx
  refine headWalk_reaches_full hTree hRoot hb ?_ ?_ ?_ _ B i hB hpath ?_
  · intro B C st hB hC hbind hCb
    have hCslot : C.slot ≤ b.slot := by
      obtain ⟨X, hX, hXr, hle⟩ := slot_le_of_extends hRoot hCb hC rfl
      obtain rfl := hRoot hX hb hXr
      exact hle
    have hBs : B.slot + 1 < s := by have := hbind.2.1; omega
    have hst : st ≠ .pending := fun h => by rw [h] at hbind; exact hbind.2.2
    have hline : Extends Φ ⟨B.root, st⟩ ⟨b.root, .full⟩ :=
      ((Relation.ReflTransGen.single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩).trans
        hCb).trans hbP
    have hoff {u : Status} (hu : u ≠ .pending) (hne : u ≠ st) :
        ¬ Extends Φ ⟨B.root, u⟩ ⟨b.root, .full⟩ ∧ ¬ Extends Φ ⟨b.root, .full⟩ ⟨B.root, u⟩ := by
      refine ⟨fun h => hne (split_exclusive hRoot hB hu h hline hst), fun h => ?_⟩
      obtain ⟨X, hX, hXr, hle⟩ := slot_le_of_extends hRoot h hb rfl
      obtain rfl := hRoot hX hB hXr
      have := hbind.2.1
      omega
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
    have hCP := hCb.trans hbP
    have hs := up hCP
    refine ⟨⟨hDom _ hCP, Or.inr (Or.inr (by omega))⟩, fun D hD hbD hDC => ?_⟩
    have hDoff : ¬ Extends Φ ⟨D.root, .pending⟩ ⟨b.root, .full⟩ ∧
        ¬ Extends Φ ⟨b.root, .full⟩ ⟨D.root, .pending⟩ :=
      ⟨fun h => hDC (child_unique hRoot hB hD hC hbD hbind h hCP),
        fun h => hDC (child_unique hRoot hB hD hC hbD hbind .refl (hCP.trans h))⟩
    have := down hDoff
    omega
  · unfold chooseStatus
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    unfold ForkChoice.olderStatus
    dsimp only
    have hf := up .refl
    have he := down ⟨(full_empty_incomparable hRoot hb).1, (full_empty_incomparable hRoot hb).2⟩
    rw [ite_eq_left_of_eq_true _ _
      (eq_true ⟨⟨hDom _ .refl, Or.inr (by omega)⟩, Or.inr (by omega)⟩)]
  · have hsub : {D ∈ Φ.tree | Extends Φ ⟨D.root, .pending⟩ ⟨b.root, .pending⟩} ⊆ Φ.tree :=
      fun _ h => h.1
    have := Set.ncard_le_ncard hsub hTree
    unfold Confirmation.rank
    simp only [ite_true]
    omega

/-- A walk from a node on `⟨b, FULL⟩`'s line, under a supermajority above it, ends at or above
it. -/
theorem headWalk_of_comparable_full (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {a : Node}
    (hroot : ∃ B ∈ Φ.tree, B.root = a.root) {s : Nat}
    {V : Declaration sp.n Node} {P : Beacon sp.n → PtcCount sp.n} {dom : Node → Prop}
    {held : Envelope sp.n → Prop} {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot + 1 < s)
    (seats Hn : Finset (Fin sp.n)) (hHs : Hn ⊆ seats) (hFault : 2 * (seats \ Hn).card < seats.card)
    (hPart : V.participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ a ∈ V.held, a.signer = k ∧ a ∈ V.support ∧
      Extends Φ ⟨b.root, .full⟩ a.target ∧ ∀ a' ∈ V.held, a'.signer = k → a' = a)
    (hAnchor : Extends Φ ⟨b.root, .full⟩ a ∨ Extends Φ a ⟨b.root, .full⟩)
    (hDom : ∀ x, Extends Φ x ⟨b.root, .full⟩ → dom x) :
    Extends Φ ⟨b.root, .full⟩
      (headWalk Φ a s V P V dom held id Φ.tree.ncard (beacon sp Φ a) a.status) := by
  obtain ⟨hB, hBr⟩ := beacon_spec (sp := sp) hroot
  have ha : (⟨(beacon sp Φ a).root, a.status⟩ : Node) = a := by rw [hBr]
  have hw := headWalk_extends a s V V P dom held Φ.tree.ncard (beacon sp Φ a) a.status hB
  rw [ha] at hw
  rcases hAnchor with h | h
  · exact h.trans hw
  · rcases extends_full_cases h with h | h
    · rw [← h]; exact hw
    · rw [← ha] at h
      exact headWalk_majority_full hTree hRoot hb hbs seats Hn hHs hFault hPart hVotes hDom hB h

/-- **The voter's walk head is at or above `⟨b, FULL⟩`.** -/
theorem walk_extends_full (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot + 1 < sp.slot t)
    (seats Hn : Finset (Fin sp.n)) (hHs : Hn ⊆ seats) (hFault : 2 * (seats \ Hn).card < seats.card)
    (hPart : (views sp A Φ t false).participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ a ∈ (views sp A Φ t false).held, a.signer = k ∧
      a ∈ (views sp A Φ t false).support ∧ Extends Φ ⟨b.root, .full⟩ a.target ∧
      ∀ a' ∈ (views sp A Φ t false).held, a'.signer = k → a' = a)
    (hWalk : ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      (Extends Φ ⟨b.root, .full⟩ a ∨ Extends Φ a ⟨b.root, .full⟩) ∧
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .full⟩ → d x)
    (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y) :
    Extends Φ ⟨b.root, .full⟩ (walk sp A Φ t false).2.1 := by
  classical
  unfold walk at hWalk ⊢
  dsimp only at hWalk ⊢
  obtain ⟨hAnchor, hDom'⟩ := hWalk _ _ rfl
  have hDom := fun x (hx : Extends Φ x ⟨b.root, .full⟩) =>
    hDom' x (hAnch x (root_of_extends_left ⟨b, hb, rfl⟩ hx)) hx
  generalize unlock sp A Φ t _ _ = U at hAnchor hDom ⊢
  exact headWalk_of_comparable_full hTree hRoot (anchor_root hF) hb hbs seats Hn hHs hFault hPart
    hVotes hAnchor hDom

/-- **An honest HEAD vote of a slot after `b.slot + 1` is at or above `⟨b, FULL⟩`.** The voter's
merged view of the batch slot holds more than two thirds of the seats as unique resolved votes
above `⟨b, FULL⟩`; the recorded walk has its anchor on `⟨b, FULL⟩`'s line and its domain
containing that line; and every FULL node at or below `⟨b, FULL⟩`, `b`'s own included, was
sampled before the deadline. -/
theorem tryHead_target_extends_full (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot + 1 < sp.slot t)
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨b.root, .full⟩)
    (seats Hn : Finset (Fin sp.n)) (hHs : Hn ⊆ seats) (hFault : 2 * (seats \ Hn).card < seats.card)
    (hPart : (views sp A Φ t false).participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ a ∈ (views sp A Φ t false).held, a.signer = k ∧
      a ∈ (views sp A Φ t false).support ∧ Extends Φ ⟨b.root, .full⟩ a.target ∧
      ∀ a' ∈ (views sp A Φ t false).held, a'.signer = k → a' = a)
    (hWalk : ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      (Extends Φ ⟨b.root, .full⟩ a ∨ Extends Φ a ⟨b.root, .full⟩) ∧
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .full⟩ → d x)
    (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (hReady : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ ⟨b.root, .full⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A Φ t self).2, ∀ a, e.msg = .head a →
      Extends Φ ⟨b.root, .full⟩ a.target := by
  classical
  have hH := walk_extends_full hTree hRoot hF hb hbs seats Hn hHs hFault hPart hVotes hWalk hAnch
  unfold tryHead
  dsimp only
  split
  · intro e he; exact (List.not_mem_nil he).elim
  generalize walk sp A Φ t false = w at hH ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hH ⊢
  split
  · intro e he; exact (List.not_mem_nil he).elim
  split
  · intro e he; exact (List.not_mem_nil he).elim
  intro e he a ha
  obtain rfl := List.mem_singleton.mp he
  cases ha
  dsimp only
  have hx := retreat_extends hTree hRoot hF (ready := fun x => ∀ C ∈ Φ.tree,
    Extends Φ ⟨C.root, .full⟩ x → ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) hFb hH hReady
  exact extends_relabel hRoot ⟨b, hb, rfl⟩ (fun _ _ => by simp)
    (hx.trans (extends_present (root_of_extends ⟨b, hb, rfl⟩ hx) _)) fun h => h.1

end AC

end Consensus.EpbsGoldilocks

end
