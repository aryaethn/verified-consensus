module
public import ConsensusLeanTest.EpbsGoldilocks.ProjectionBridge

public section

/-! # The all-FULL head walk commutes with status erasure -/

namespace Consensus.EpbsGoldilocks.Test

open Goldilocks (Block FrameOK ParentIn)
open Goldilocks.AC

variable {n : Nat}

private abbrev project (B : Beacon n) : Blk n Unit :=
  ⟨B.root, B.parent, B.slot, B.proposer, B.input, (), ([], [])⟩

private abbrev projected (Φ : Frame n) : Frm n Unit :=
  ⟨project '' Φ.tree, project Φ.F, project '' Φ.viableHeads⟩

private abbrev erase (v : HeadVote n) : Vote n := ⟨v.signer, v.slot, v.target.root⟩

private abbrev erased (V : Declaration n Node) : View n :=
  ⟨erase '' ↑V.held, erase '' ↑V.support⟩

variable {Φ : Frame n} (wf : FrameOK Φ)

include wf in
private theorem project_inj : Φ.tree.InjOn project := fun _ hB _ hC h =>
  wf.coherent.1 hB hC (congrArg (Block.root : Blk n Unit → Nat) h)

include wf in
private theorem anc_project_iff {B C : Beacon n} (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree) :
    (projected Φ).Anc (project B) (project C) ↔ Φ.Anc B C := by
  constructor
  · intro h
    suffices lift : ∀ {D}, (projected Φ).Anc (project B) D →
        ∀ {E : Beacon n}, E ∈ Φ.tree → project E = D → Φ.Anc B E by
      exact lift h hC rfl
    clear h hC
    intro D hD
    induction hD with
    | refl => intro E hE he; obtain rfl := project_inj wf hE hB he; exact .refl
    | @tail P Q _ hp ih =>
      intro E hE he
      obtain ⟨P', hP', rfl⟩ := hp.1
      exact (ih hP' rfl).tail ⟨hP', hE, by simpa only [← he] using hp.2.2⟩
  · intro h
    clear hC
    induction h with
    | refl => exact .refl
    | tail _ hp ih => exact ih.tail ⟨⟨_, hp.1, rfl⟩, ⟨_, hp.2.1, rfl⟩, hp.2.2⟩

private theorem pending_path {B C : Beacon n}
    (binds : ∀ P Q, ParentIn Φ.tree P Q → ChildBinds P Q .full) (h : Φ.Anc B C) :
    Extends Φ ⟨B.root, .pending⟩ ⟨C.root, .pending⟩ := by
  induction h with
  | refl => exact .refl
  | @tail P Q _ hp ih =>
    have split : RefinedEdge Φ ⟨P.root, .pending⟩ ⟨P.root, .full⟩ :=
      ⟨P, hp.1, rfl, .inl ⟨rfl, rfl, by rintro ⟨⟩⟩⟩
    exact (ih.tail split).tail
      ⟨P, hp.1, rfl, .inr ⟨rfl, Q, hp.2.1, rfl, binds _ _ hp⟩⟩

include wf in
private theorem extends_pending_iff (binds : ∀ P Q, ParentIn Φ.tree P Q → ChildBinds P Q .full)
    {B C : Beacon n} (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree) {x : Node} (hr : C.root = x.root)
    (hx : x.status ≠ .empty) : Extends Φ ⟨B.root, .pending⟩ x ↔ Φ.Anc B C := by
  refine ⟨fun h => ancestor_of_refined_path Φ wf.coherent.1 h hB hC rfl hr, fun h => ?_⟩
  have hp := pending_path binds h
  obtain ⟨r, status⟩ := x
  cases hr
  cases status with
  | pending => exact hp
  | full => exact hp.tail ⟨C, hC, rfl, .inl ⟨rfl, rfl, by rintro ⟨⟩⟩⟩
  | empty => exact (hx rfl).elim

include wf in
private theorem erase_inj {V : Declaration n Node} (votes : StatusVotes Φ ↑V.held) :
    (↑V.held : Set (HeadVote n)).InjOn erase := by
  intro v hv w hw he
  have hi := congrArg Vote.val he
  have hs := congrArg Vote.slot he
  have hr := congrArg Vote.head he
  obtain ⟨C, hC, hc, _, hvst⟩ := votes v hv
  obtain ⟨D, hD, hd, _, hwst⟩ := votes w hw
  obtain rfl := wf.coherent.1 hC hD (hc.trans (hr.trans hd.symm))
  have ht : v.target.status = w.target.status := by rw [hvst, hwst, show v.slot = w.slot from hs]
  obtain ⟨i, s, r, a⟩ := v
  obtain ⟨j, t, q, b⟩ := w
  cases hi; cases hs; cases hr; cases ht; rfl

private theorem participants_transport (V : Declaration n Node) :
    (↑V.participants : Set (Fin n)) = voters (erased V).votes := by
  ext i
  simp [Declaration.participants, voters, eq_comm]

include wf in
private theorem equivocation_transport {V : Declaration n Node} (votes : StatusVotes Φ ↑V.held)
    (i : Fin n) : 1 < (V.held.filter fun v => v.signer = i).card ↔
      i ∈ equivocators (erased V).votes := by
  classical
  rw [Finset.one_lt_card]
  simp only [Finset.mem_filter, equivocators, Set.mem_ofPred_eq, Set.mem_image,
    Finset.mem_coe]
  constructor
  · rintro ⟨v, ⟨hv, hi⟩, w, ⟨hw, hj⟩, h⟩
    exact ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, fun he => h (erase_inj wf votes hv hw he), hi, hj⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, h, hi, hj⟩
    exact ⟨v, ⟨hv, hi⟩, w, ⟨hw, hj⟩, fun he => h (congrArg erase he)⟩

private theorem score_transport {sp : ACParams} {Φ : Frame sp.n} (wf : FrameOK Φ)
    (binds : ∀ P Q, ParentIn Φ.tree P Q → ChildBinds P Q .full) (V : Declaration sp.n Node)
    (sub : V.support ⊆ V.held) (votes : StatusVotes Φ ↑V.held) {batch : Nat}
    (inBatch : ∀ v ∈ V.held, v.slot = batch) {B : Beacon sp.n} (hB : B ∈ Φ.tree) :
    V.score (Extends Φ ⟨B.root, .pending⟩) true =
      headScore sp (projected Φ) (erased V) batch (project B) := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  let E := equivocators (erased V).votes
  let R := supporters (projected Φ) (erased V) batch (project B)
  have disj : Disjoint E R := Set.disjoint_left.mpr fun _ hi hj => hj.1 hi
  rw [headScore, ← Set.ncard_union_eq disj (Set.toFinite _) (Set.toFinite _)]
  unfold Declaration.score
  rw [← Set.ncard_coe_finset]
  congr 1
  have support_iff (i : Fin sp.n) :
      (∃ v ∈ V.held.filter (fun v => v.signer = i),
        v ∈ V.support ∧ Extends Φ ⟨B.root, .pending⟩ v.target) ↔
      ∃ x ∈ (erased V).support, x.val = i ∧ (x.slot : Int) = batch ∧
        AncR (projected Φ) (project B) x.head := by
    have path (v : HeadVote sp.n) (hv : v ∈ V.support) :
        Extends Φ ⟨B.root, .pending⟩ v.target ↔ AncR (projected Φ) (project B) (erase v).head := by
      obtain ⟨C, hC, hr, _, hst⟩ := votes v (sub hv)
      have notEmpty : v.target.status ≠ .empty := by rw [hst]; split <;> decide
      rw [extends_pending_iff wf binds hB hC hr notEmpty, ← anc_project_iff wf hB hC]
      constructor
      · exact fun h => ⟨project C, ⟨C, hC, rfl⟩, hr, h⟩
      · rintro ⟨_, ⟨D, hD, rfl⟩, hr', h⟩
        obtain rfl := wf.coherent.1 hD hC (hr'.trans hr.symm)
        exact h
    constructor
    · rintro ⟨v, hvi, hv, h⟩
      exact ⟨erase v, ⟨v, hv, rfl⟩, (Finset.mem_filter.mp hvi).2,
        congrArg (fun s : Nat => (s : Int)) (inBatch _ (sub hv)), (path v hv).mp h⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, hi, _, h⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨sub hv, hi⟩, hv, (path v hv).mpr h⟩
  ext i
  rw [Set.mem_union]
  rw [Finset.mem_coe, @Finset.mem_filter _ _ _ _ _]
  dsimp only
  have eqv := equivocation_transport wf votes i
  by_cases he : i ∈ E
  · have hi : i ∈ V.participants := by
      obtain ⟨_, ⟨v, hv, rfl⟩, _, _, _, hvi, _⟩ := he
      exact Finset.mem_image.mpr ⟨v, hv, hvi⟩
    exact iff_of_true ⟨hi, by rw [ite_eq_left (eqv.mpr he)]⟩ (.inl he)
  · have hs : ∀ (h : ∃ v ∈ V.held.filter (fun v => v.signer = i),
        v ∈ V.support ∧ Extends Φ ⟨B.root, .pending⟩ v.target), i ∈ V.participants := by
      rintro ⟨v, hv, _⟩
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mp hv⟩
    rw [ite_eq_right (fun h => he (eqv.mp h))]
    have he' : i ∉ equivocators (erased V).votes := he
    simp only [show i ∉ E from he, he', false_or, R, Set.mem_ofPred_eq, supporters,
      not_false_eq_true, true_and]
    exact ⟨fun h => (support_iff i).mp h.2, fun h =>
      let h' := (support_iff i).mpr h; ⟨hs h', h'⟩⟩

private theorem only_full (binds : ∀ P Q, ParentIn Φ.tree P Q → ChildBinds P Q .full)
    {B C : Beacon n} (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree) {st : Status}
    (h : ChildBinds B C st) : st = .full := by
  cases st with
  | full => rfl
  | pending => exact h.2.2.elim
  | empty =>
    have he : C.acPayload.parentPayload = none := h.2.2
    have hf := (binds B C ⟨hB, hC, h.1⟩).2.2
    rw [he] at hf
    contradiction

include wf in
private theorem empty_no_support (binds : ∀ P Q, ParentIn Φ.tree P Q → ChildBinds P Q .full)
    {B : Beacon n} (hB : B ∈ Φ.tree) {x : Node} (hx : x.status ≠ .empty) :
    ¬ Extends Φ ⟨B.root, .empty⟩ x := by
  intro h
  rcases h.cases_head with he | ⟨_, ⟨P, hP, hr, hedge⟩, _⟩
  · exact hx (congrArg Node.status he.symm)
  · obtain rfl := wf.coherent.1 hP hB hr
    rcases hedge with ⟨hp, _, _⟩ | ⟨_, C, hC, _, hc⟩
    · contradiction
    · cases only_full binds hB hC hc

include wf in
private theorem empty_score_le_full (binds : ∀ P Q, ParentIn Φ.tree P Q → ChildBinds P Q .full)
    {V : Declaration n Node} (votes : StatusVotes Φ ↑V.held) {B : Beacon n} (hB : B ∈ Φ.tree) :
    V.score (Extends Φ ⟨B.root, .empty⟩) true ≤ V.score (Extends Φ ⟨B.root, .full⟩) true := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  unfold Declaration.score
  apply Finset.card_le_card
  intro i hi
  rw [@Finset.mem_filter _ _ _ _ _] at hi ⊢
  refine ⟨hi.1, ?_⟩
  by_cases he : 1 < (V.held.filter fun v => v.signer = i).card
  · simp [he]
  · simp only [he, ite_false] at hi ⊢
    obtain ⟨v, hv, _, hpath⟩ := hi.2
    obtain ⟨C, _, _, _, hst⟩ := votes v (Finset.mem_filter.mp hv).1
    have nonempty : v.target.status ≠ .empty := by rw [hst]; split <;> decide
    exact (empty_no_support wf binds hB nonempty hpath).elim

private theorem status_full {sp : ACParams} {Φ : Frame sp.n} (wf : FrameOK Φ)
    (binds : ∀ P Q, ParentIn Φ.tree P Q → ChildBinds P Q .full) (A : State sp.n)
    (S : Set (Beacon sp.n)) (V : Declaration sp.n Node) (ptc : Beacon sp.n → PtcCount sp.n)
    (votes : StatusVotes Φ ↑V.held) {slot : Nat} {B C : Beacon sp.n} (a : Node)
    (hB : B ∈ Φ.viableTree S) (hBt : B ∈ Φ.tree) (hC : C ∈ Φ.viableTree S)
    (hc : ChildBinds B C .full) (hslot : C.slot ≤ slot)
    (ready : ReadyPayload B A.holds A.sampled id)
    (next : NextSlotFullMajority Φ slot ptc (AC.domain sp A Φ S)) (hCt : C ∈ Φ.tree)
    (old : B.slot + 2 ≤ slot → ¬ AC.domain sp A Φ S ⟨B.root, .empty⟩ ∨
      V.participants.card < 2 * V.score (Extends Φ ⟨B.root, .full⟩) true) :
    chooseStatus Φ a slot B V (ptc B) (AC.domain sp A Φ S) A.holds id V = .full := by
  have hfull : AC.domain sp A Φ S ⟨B.root, .full⟩ :=
    ⟨B, hB, rfl, .inr ⟨fun _ => ready, .inr ⟨C, hC, hc⟩⟩⟩
  obtain ⟨P, held, binding, _⟩ := ready
  have hheld : FullHeld A.holds id B := ⟨P, held, binding⟩
  have hlt : B.slot < slot := hc.2.1.trans_le hslot
  have hle := empty_score_le_full wf binds votes hBt
  by_cases h : slot = B.slot + 1
  · have hm := next B hBt h ⟨C, hCt, hc, ⟨C, hC, rfl, .inl rfl⟩⟩
    unfold chooseStatus
    rw [ite_eq_right (Nat.not_le.mpr hlt), ite_eq_left h, ite_eq_left ⟨hfull, hheld⟩]
    have : V.score (Extends Φ ⟨B.root, .empty⟩) true <
          V.score (Extends Φ ⟨B.root, .full⟩) true ∨
        (V.score (Extends Φ ⟨B.root, .empty⟩) true =
          V.score (Extends Φ ⟨B.root, .full⟩) true ∧ directMajority B (ptc B)) :=
      (lt_or_eq_of_le hle).imp_right fun he => ⟨he, hm⟩
    rw [ite_eq_left (Or.inr this)]
  · rw [chooseStatus_of_two_le (by omega)]
    simp [ForkChoice.olderStatus, hfull, old (by omega), hle]

private theorem eligible_iff {sp : ACParams} {Φ : Frame sp.n} (wf : FrameOK Φ)
    (A : State sp.n) (S : Set (Beacon sp.n)) (sub : S ⊆ Φ.tree) (t : Time)
    (V : Declaration sp.n Node) (batch : Nat) {B C : Beacon sp.n} (hB : B ∈ Φ.tree)
    (binds : ∀ P Q, ParentIn Φ.tree P Q → ChildBinds P Q .full)
    (scores : ∀ D ∈ Φ.tree, V.score (Extends Φ ⟨D.root, .pending⟩) true =
      headScore sp (projected Φ) (erased V) batch (project D)) :
    Child Φ (sp.slot t) V (AC.domain sp A Φ S) B .full C ↔
      C ∈ Φ.viableTree S ∧ C.parent = some B.root ∧
        headEligible sp (projected Φ) t (erased V) batch (project C) := by
  have eligible (hC : C ∈ Φ.tree) (hp : C.parent = some B.root) :
      (B ∉ Φ.viableHeads ∨ C.slot = sp.slot t ∨ V.participants.card <
        2 * V.score (Extends Φ ⟨C.root, .pending⟩) true) ↔
      headEligible sp (projected Φ) t (erased V) batch (project C) := by
    have parent : (∃ W ∈ (projected Φ).viableHeads, (project C).parent = some W.root) ↔
        B ∈ Φ.viableHeads := by
      constructor
      · rintro ⟨_, ⟨D, hd, rfl⟩, h⟩
        have he : B = D := wf.coherent.1 hB (wf.viableHeads_subset hd)
          (Option.some.inj (hp.symm.trans h))
        exact he ▸ hd
      · exact fun hb => ⟨project B, ⟨B, hb, rfl⟩, hp⟩
    rw [headEligible, parent, ← participants_transport V, Set.ncard_coe_finset, ← scores C hC]
  constructor
  · rintro ⟨hC, ⟨D, hD, hr, _⟩, hc, hel⟩
    obtain rfl := wf.coherent.1 (sub hD.1) hC hr
    exact ⟨hD, hc.1, (eligible hC hc.1).mp hel⟩
  · rintro ⟨hC, hp, hel⟩
    exact ⟨sub hC.1, ⟨C, hC, rfl, .inl rfl⟩, binds B C ⟨hB, sub hC.1, hp⟩,
      (eligible (sub hC.1) hp).mpr hel⟩

private theorem stock_best_unique {sp : ACParams} {sc : Blk sp.n Unit → Nat}
    {S : Set (Blk sp.n Unit)} {C D : Blk sp.n Unit} (hc : IsBest sp sc S C)
    (hd : IsBest sp sc S D) : C = D := by
  by_contra h
  rcases hc.2 D hd.1 (fun he => h he.symm) with h₁ | ⟨h₁, h₂⟩ <;>
    rcases hd.2 C hc.1 h with h₃ | ⟨h₃, h₄⟩ <;> omega

private theorem stock_succ_of_best {sp : ACParams} {T : Set (Blk sp.n Unit)}
    {sc : Blk sp.n Unit → Nat} {el : Blk sp.n Unit → Prop}
    (k : Nat) (B : Blk sp.n Unit) {C : Blk sp.n Unit}
    (hc : IsBest sp sc {Q | Q ∈ T ∧ Q.parent = some (ghost sp T sc el k B).root ∧ el Q} C) :
    ghost sp T sc el (k + 1) B = C := by
  induction k generalizing B with
  | zero =>
    rw [ghost] at hc
    have hex := Exists.intro C hc
    rw [ghost, dite_eq_left hex, ghost]
    exact stock_best_unique hex.choose_spec hc
  | succ k ih =>
    rw [ghost] at hc ⊢
    by_cases h : ∃ X, IsBest sp sc {Q | Q ∈ T ∧ Q.parent = some B.root ∧ el Q} X
    · rw [dite_eq_left h] at hc ⊢
      exact ih _ hc
    · rw [dite_eq_right h] at hc
      exact (h ⟨C, hc⟩).elim

/-- Status erasure preserves the walk on the stated all-FULL comparison domain. -/
theorem headWalk_bridge : HeadWalkBridge := by
  classical
  intro sp Φ A stock t batch V ptc S B initial
  dsimp only
  intro wf sub slots hB hi anchor ready binds supp hBatch votes _fullVotesHeld next supported
  let T := project '' Φ.viableTree S
  let sc := headScore sp (projected Φ) (erased V) batch
  let el := headEligible sp (projected Φ) t (erased V) batch
  let walk := ghost sp T sc el
  let step := fun k => walk k (project B)
  let d := AC.domain sp A Φ S
  let head := headWalk Φ ⟨B.root, initial⟩ (sp.slot t) V ptc V d A.holds id
  let score (C : Beacon sp.n) := V.score (Extends Φ ⟨C.root, .pending⟩) true
  have scores : ∀ C ∈ Φ.tree, score C = sc (project C) :=
    fun _ hC => score_transport wf binds V supp votes (fun v hv => (hBatch v hv).1) hC
  let kids (P : Beacon sp.n) := {Q | Q ∈ T ∧ Q.parent = some P.root ∧ el Q}
  let candidates (P : Beacon sp.n) (st : Status) := {C | Child Φ (sp.slot t) V d P st C}
  let best (P : Beacon sp.n) (st : Status) (C : Beacon sp.n) :=
    C ∈ candidates P st ∧ ∀ D ∈ candidates P st, score D < score C ∨
      (score D = score C ∧ C.root ≤ D.root)
  have childImage {P : Beacon sp.n} (hP : P ∈ Φ.tree) :
      project '' candidates P .full = kids P := by
    ext Q
    constructor
    · rintro ⟨C, hC, rfl⟩
      obtain ⟨hC', hp, hel⟩ := (eligible_iff wf A S sub t V batch hP binds scores).mp hC
      exact ⟨⟨C, hC', rfl⟩, hp, hel⟩
    · rintro ⟨⟨C, hC, rfl⟩, hp, hel⟩
      exact ⟨C, (eligible_iff wf A S sub t V batch hP binds scores).mpr ⟨hC, hp, hel⟩, rfl⟩
  have best_iff {P C : Beacon sp.n} (hP : P ∈ Φ.tree) (hC : C ∈ Φ.tree) :
      best P .full C ↔ IsBest sp sc (kids P) (project C) := by
    have hc : C ∈ candidates P .full ↔ project C ∈ kids P := by
      rw [← childImage hP]
      exact ⟨fun h => ⟨_, h, rfl⟩, by
        rintro ⟨D, hD, he⟩
        obtain rfl := project_inj wf hD.1 hC he
        exact hD⟩
    constructor
    · rintro ⟨hC', better⟩
      refine ⟨hc.mp hC', ?_⟩
      intro Q hQ ne
      rw [← childImage hP] at hQ
      obtain ⟨D, hD, rfl⟩ := hQ
      rw [← scores C hC, ← scores D hD.1]
      rcases better D hD with lt | ⟨eq, le⟩
      · exact .inl lt
      · refine .inr ⟨eq, lt_of_le_of_ne le ?_⟩
        exact fun h => ne (congrArg project (wf.coherent.1 hD.1 hC h.symm))
    · rintro ⟨hC', better⟩
      refine ⟨hc.mpr hC', ?_⟩
      intro D hD
      by_cases he : D = C
      · subst D; exact .inr ⟨rfl, le_rfl⟩
      · have hb := better (project D) ((childImage hP).subset ⟨D, hD, rfl⟩)
          (fun h => he (project_inj wf hD.1 hC h))
        rw [← scores C hC, ← scores D hD.1] at hb
        exact hb.imp_right fun h => ⟨h.1, h.2.le⟩
  -- The older FULL certificate refers to a parent of the actual stock descent, not
  -- every candidate in the domain. Retain the prefix index while decreasing fuel.
  have compare (fuel k : Nat) (P : Beacon sp.n) (st : Status) (hP : P ∈ Φ.viableTree S)
      (hst : st ≠ .empty) (atStep : project P = step k) (bound : k + fuel ≤ Φ.tree.ncard) :
      (head fuel P st).root = (walk fuel (project P)).root := by
    induction fuel generalizing k P st with
    | zero => rfl
    | succ fuel ih =>
      have hPt := sub hP.1
      let split := if st = .pending then
        chooseStatus Φ ⟨B.root, initial⟩ (sp.slot t) P V (ptc P) d A.holds id V else st
      change (head (fuel + 1) P st).root = (walk (fuel + 1) (project P)).root
      rw [show head (fuel + 1) P st =
        (if h : ∃ C, best P split C then head fuel h.choose .pending else ⟨P.root, split⟩) by
          unfold head
          rw [headWalk]
          by_cases h : ∃ C, best P split C
          · rw [dite_eq_left h]
            exact dite_eq_left h
          · rw [dite_eq_right h]
            exact dite_eq_right h]
      rw [show walk (fuel + 1) (project P) =
        (if h : ∃ Q, IsBest sp sc (kids P) Q then walk fuel h.choose else project P) by
          unfold walk; rw [ghost]]
      by_cases stockBest : ∃ Q, IsBest sp sc (kids P) Q
      · obtain ⟨C, hC, hproj⟩ := stockBest.choose_spec.1.1
        have hCt := sub hC.1
        have hp : C.parent = some P.root := by
          change (project C).parent = some P.root
          rw [hproj]
          exact stockBest.choose_spec.1.2.1
        have hc := binds P C ⟨hPt, hCt, hp⟩
        have hbest : IsBest sp sc (kids P) (project C) := hproj ▸ stockBest.choose_spec
        have np : project C = step (k + 1) := by
          symm
          apply stock_succ_of_best
          change IsBest sp sc {Q | Q ∈ T ∧ Q.parent = some (step k).root ∧ el Q} (project C)
          rw [← atStep]
          exact hbest
        have older := supported P ⟨hPt, k, by omega, atStep, C, hCt, np, hc⟩
        have hsplit : split = .full := by
          cases st with
          | full => rfl
          | empty => exact (hst rfl).elim
          | pending =>
            simpa only [split, ite_eq_left rfl] using
              status_full wf binds A S V ptc votes ⟨B.root, initial⟩ hP hPt hC hc
                (slots C hCt) (ready P hPt).2 next hCt older
        have epbsBest : ∃ X, best P split X := ⟨C, hsplit.symm ▸ (best_iff hPt hCt).mpr hbest⟩
        have selected : best P .full epbsBest.choose :=
          hsplit ▸ (show best P split epbsBest.choose from epbsBest.choose_spec)
        have he := stock_best_unique ((best_iff hPt selected.1.1).mp selected) hbest
        have chosen := project_inj wf selected.1.1 hCt he
        rw [dite_eq_left epbsBest, dite_eq_left stockBest, chosen, ← hproj]
        exact ih (k + 1) C .pending hC (by decide) np (by omega)
      · have noBest : ¬ ∃ X, best P split X := by
          rintro ⟨C, hC⟩
          have hsplit := only_full binds hPt hC.1.1 hC.1.2.2.1
          rw [hsplit] at hC
          exact stockBest ⟨project C, (best_iff hPt hC.1.1).mp hC⟩
        rw [dite_eq_right noBest, dite_eq_right stockBest]
  have size : (projected Φ).tree.ncard = Φ.tree.ncard := (project_inj wf).ncard_image
  rw [getHead]
  change (head Φ.tree.ncard B initial).root =
    (walk (projected Φ).tree.ncard (getAnchor sp stock (projected Φ) t)).root
  rw [← anchor, size]
  exact compare _ 0 B initial hB hi rfl (by omega)

end Consensus.EpbsGoldilocks.Test

end
