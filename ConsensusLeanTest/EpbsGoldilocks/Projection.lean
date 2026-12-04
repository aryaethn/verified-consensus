module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Instances.Goldilocks.NodeAsChainShape
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Confirmation
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
public import ConsensusLeanTest.EpbsGoldilocks.ViewRejection

@[expose] public section

namespace Consensus.EpbsGoldilocks.Test

variable {n : Nat}

theorem taggedRoot_eq_stock : Wire.taggedRoot = Goldilocks.NodeAsChainShape.taggedRoot := rfl

theorem rawRoot_eq_stock : Wire.rawRoot = Goldilocks.NodeAsChainShape.rawRoot := rfl

/-- Stock uses a sum type for the wire parent; ePBS uses `none` for genesis. -/
theorem parentRef_eq_stock (g r : Nat) : Wire.parentRef g r =
    Blocks.ParentRef.equiv (Goldilocks.NodeAsChainShape.parentRef g (some r)) := by
  by_cases h : r = g <;> simp [Wire.parentRef, Goldilocks.NodeAsChainShape.parentRef, h,
    Blocks.ParentRef.equiv, rawRoot_eq_stock]

/-- Even with an envelope and a viable FULL child, zero PTC votes at the direct split
select EMPTY. A current-slot beacon child needs no stock head score. -/
theorem zero_head_tie (sp : Goldilocks.AC.ACParams) (B : Beacon sp.n)
    (Φ : Frame sp.n) (a : Node)
    (signed : Envelope sp.n → Prop) (viable : Node → Prop)
    (hEmpty : viable ⟨B.root, .empty⟩)
    (Ψ : Goldilocks.AC.Frm sp.n Unit) (t : Time) (V : Goldilocks.AC.View sp.n)
    (C : Goldilocks.AC.Blk sp.n Unit) (hslot : C.slot = sp.slot t) :
    chooseStatus Φ a (B.slot + 1) B ⟨∅, ∅⟩ (emptyCount B) viable signed id = .empty ∧
      Goldilocks.AC.headEligible sp Ψ t V B.slot C := by
  classical
  exact ⟨by simp [chooseStatus, hEmpty, directMajority, emptyCount, PtcCount.score,
    Declaration.score], Or.inr (Or.inl hslot)⟩

/-- A binding envelope first seen at the cutoff does not give early FULL support even
though the beacon is early. Compare the stamps at the very same root. -/
theorem envelope_at_cut (A : State n) (r : Nat) (cut : Goldilocks.AC.ETime)
    (hb : State.stamp A.blocks (fun B => B.root = r) < cut)
    (hp : State.stamp A.envelopes (fun p => ∃ B t, (B, t) ∈ A.blocks ∧ B.root = r ∧
      p.Binds B id) = cut) :
    A.targetStamp ⟨r, .pending⟩ < cut ∧ ¬ A.targetStamp ⟨r, .full⟩ < cut := by
  refine ⟨hb, ?_⟩
  change ¬ max _ (State.stamp A.envelopes _) < cut
  rw [hp, max_eq_right hb.le]
  exact lt_irrefl _

/-- In the origin slot C3 admits the beacon but excludes its FULL rank. -/
theorem c3_origin_candidate (B : Beacon n) :
    Confirmation.Candidate (single B) B.slot ⟨B.root, .pending⟩ ∧
    ¬ Confirmation.Candidate (single B) B.slot ⟨B.root, .full⟩ := by
  exact ⟨⟨B, rfl, .refl, rfl, Or.inl rfl⟩, by
    rintro ⟨C, hC, -, -, h⟩
    obtain rfl : C = B := hC
    cases h with
    | inl h => contradiction
    | inr h => exact (lt_irrefl _ h)⟩

/-- The EMPTY lock and FULL target conflict even when their projected blocks coincide. -/
theorem empty_lock_conflict (B : Beacon n) :
    (¬ Extends (single B) ⟨B.root, .empty⟩ ⟨B.root, .full⟩ ∧
      ¬ Extends (single B) ⟨B.root, .full⟩ ⟨B.root, .empty⟩) ∧
    Goldilocks.Compatible (single B).tree B B := by
  simp only [extends_status_iff B (by decide : Status.empty ≠ .pending),
    extends_status_iff B (by decide : Status.full ≠ .pending)]
  exact ⟨⟨by rintro ⟨⟩, by rintro ⟨⟩⟩, Or.inl .refl⟩

/-- A signed declaration backed in a proposal need not be held separately in the pool. -/
theorem declared_vote_without_local_entry (sp : Goldilocks.AC.ACParams) (v : HeadVote sp.n) :
    v ∈ (Declaration.merge ⟨∅, ∅⟩ v.slot [⟨{v}, {v}⟩] (fun _ => True) (fun _ => True)).support ∧
    ¬ Goldilocks.AC.ShouldCountDeclaredVote sp (.initial sp.genesisRoot)
      ⟨v.signer, v.slot, v.target.root⟩ := by
  classical
  simp [Declaration.merge, Goldilocks.AC.ShouldCountDeclaredVote,
    Goldilocks.AC.equivocators, Goldilocks.AC.ACState.poolAt, Goldilocks.AC.ACState.pool,
    Goldilocks.AC.ACState.initial]

/-- Even comparable FULL votes are two ballots. One signer supports neither status
unambiguously, but supplies a wildcard to both, so (b′) cannot break the tie. -/
theorem comparable_full_wildcard (Φ : Frame 1) (B C : Beacon 1) (hBC : ChildBinds B C .full)
    (hB : B ∈ Φ.tree) (hC : C ∈ Φ.tree) (hne : B.root ≠ C.root) :
    let b : Node := ⟨B.root, .full⟩
    let c : Node := ⟨C.root, .full⟩
    let V := castDecl C.slot (fun _ : Fin 1 => {b, c})
    Extends Φ b c ∧ V.score (Extends Φ b) = 0 ∧
      V.score (Extends Φ b) true = 1 ∧ V.score (Extends Φ ⟨B.root, .empty⟩) true = 1 := by
  intro b c V
  have hne' : b ≠ c := fun h => hne (congrArg Node.root h)
  have hpath : Extends Φ b ⟨C.root, .pending⟩ := Relation.ReflTransGen.single
    ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hBC⟩⟩
  refine ⟨hpath.tail ⟨C, hC, rfl, Or.inl ⟨rfl, rfl, by rintro ⟨⟩⟩⟩, ?_⟩
  simp [V, castDecl_score, hne']

/-- Lift a prepared stock ballot, retaining the slot as well as the signer. -/
def liftVote (v : Goldilocks.AC.Vote n) : HeadVote n := ⟨v.val, v.slot, ⟨v.head, .full⟩⟩

private theorem liftVote_injective : Function.Injective (@liftVote n) := by
  rintro ⟨i, s, r⟩ ⟨j, t, q⟩ h
  simpa [liftVote] using h

def fullView (held support : Finset (Goldilocks.AC.Vote n)) : Declaration n Node :=
  ⟨held.image liftVote, support.image liftVote⟩

theorem fullView_denominator (held support : Finset (Goldilocks.AC.Vote n)) :
    (fullView held support).participants.card = (Goldilocks.AC.voters (n := n) ↑held).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [Declaration.participants, fullView, Goldilocks.AC.voters, liftVote]

theorem fullView_equivocator (held support : Finset (Goldilocks.AC.Vote n)) (i : Fin n) :
    1 < ((fullView held support).held.filter fun v => v.signer = i).card ↔
      i ∈ Goldilocks.AC.equivocators ↑held := by
  rw [Finset.one_lt_card]
  simp only [fullView, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hi⟩, _, ⟨⟨y, hy, rfl⟩, hj⟩, hn⟩
    exact ⟨x, hx, y, hy, fun h => hn (congrArg liftVote h), hi, hj⟩
  · rintro ⟨x, hx, y, hy, hn, hi, hj⟩
    exact ⟨_, ⟨⟨x, hx, rfl⟩, hi⟩, _, ⟨⟨y, hy, rfl⟩, hj⟩, liftVote_injective.ne hn⟩

/-- Refining each parent edge into two steps preserves ancestry of FULL votes. -/
theorem full_path_of_ancestor (Φ : Frame n) (binds : ∀ B C, Goldilocks.ParentIn Φ.tree B C →
    ChildBinds B C .full) {B C : Beacon n} (anc : Φ.Anc B C) :
    Extends Φ ⟨B.root, .full⟩ ⟨C.root, .full⟩ := by
  induction anc with
  | refl => exact .refl
  | @tail P Q _ hp ih =>
    have h : RefinedEdge Φ ⟨P.root, .full⟩ ⟨Q.root, .pending⟩ :=
      ⟨P, hp.1, rfl, Or.inr ⟨rfl, Q, hp.2.1, rfl, binds _ _ hp⟩⟩
    exact (ih.tail h).tail ⟨Q, hp.2.1, rfl, Or.inl ⟨rfl, rfl, by rintro ⟨⟩⟩⟩

/-- Conversely, each refined step projects to equality or one beacon parent edge. -/
theorem ancestor_of_refined_path (Φ : Frame n) (inj : Φ.tree.InjOn Goldilocks.Block.root)
    {x y : Node} (h : Extends Φ x y) {B C : Beacon n} (hb : B ∈ Φ.tree) (hc : C ∈ Φ.tree)
    (hr : B.root = x.root) (ht : C.root = y.root) : Φ.Anc B C := by
  induction h generalizing C with
  | refl => exact inj hb hc (hr.trans ht.symm) ▸ Relation.ReflTransGen.refl
  | @tail u v _ he ih =>
    obtain ⟨P, hP, hroot, he⟩ := he
    have hp := ih hP hroot
    rcases he with ⟨-, hv, -⟩ | ⟨-, Q, hQ, hv, he⟩
    · exact inj hP hc (hv.symm.trans ht.symm) ▸ hp
    · obtain rfl := inj hQ hc (hv.trans ht.symm)
      exact hp.tail ⟨hP, hQ, he.1⟩

/-! Walk comparison after preparing the two domains and vote scores. The induction
compares both choice predicates, not the particular witnesses chosen by `Classical.choose`. -/

abbrev Child {n : Nat} (Φ : Frame n) (slot : Nat) (V : Declaration n Node)
    (domain : Node → Prop) (B : Beacon n) (status : Status) (C : Beacon n) :=
  C ∈ Φ.tree ∧ domain ⟨C.root, .pending⟩ ∧ ChildBinds B C status ∧
    (B ∉ Φ.viableHeads ∨ C.slot = slot ∨ V.participants.card <
      2 * V.score (Extends Φ ⟨C.root, .pending⟩) true)

/-- Equal projected eligible children and wildcard scores at each step give equal walks
from corresponding anchors. Root injectivity reconciles the two root-order tie tests. -/
theorem headWalk_prepared {sp : Goldilocks.AC.ACParams} {FGP : Type} (Φ : Frame sp.n)
    (a : Node) (t : Time) (heads votes : Declaration sp.n Node) (ptc : Beacon sp.n → PtcCount sp.n)
    (domain : Node → Prop) (signed : Envelope sp.n → Prop) (digest : Nat → Nat)
    (Ψ : Goldilocks.AC.Frm sp.n FGP) (A : Goldilocks.AC.ACState sp.n)
    (T : Set (Goldilocks.AC.Blk sp.n FGP)) (V : Goldilocks.AC.View sp.n) (s : Int)
    (project : Beacon sp.n → Goldilocks.AC.Blk sp.n FGP)
    (roots : ∀ B, (project B).root = B.root) (inj : Φ.tree.InjOn Goldilocks.Block.root)
    (size : Φ.tree.ncard = Ψ.tree.ncard)
    (scores : ∀ C ∈ Φ.tree, votes.score (Extends Φ ⟨C.root, .pending⟩) true =
      Goldilocks.AC.headScore sp Ψ V s (project C))
    (children : ∀ B ∈ Φ.tree, ∀ initial : Status, initial ≠ .empty →
      let st := if initial = .pending then
        chooseStatus Φ a (sp.slot t) B heads (ptc B) domain signed digest votes else initial
      project '' {C | Child Φ (sp.slot t) votes domain B st C} =
        {D | D ∈ T ∧ D.parent = some (project B).root ∧ Goldilocks.AC.headEligible sp Ψ t V s D})
    (B : Beacon sp.n) (hB : B ∈ Φ.tree) (ha : project B = Goldilocks.AC.getAnchor sp A Ψ t)
    (initial : Status) (hi : initial ≠ .empty) :
    (headWalk Φ a (sp.slot t) heads ptc votes domain signed digest Φ.tree.ncard B initial).root =
      (Goldilocks.AC.getHead sp A Ψ t T V s).root := by
  classical
  unfold Goldilocks.AC.getHead
  rw [← size, ← ha]
  clear ha
  generalize Φ.tree.ncard = k
  induction k generalizing B initial with
  | zero => exact (roots B).symm
  | succ k ih =>
    rw [headWalk, Goldilocks.AC.ghost]
    dsimp only
    have hc := children B hB initial hi
    generalize hs : (if initial = .pending then
      chooseStatus Φ a (sp.slot t) B heads (ptc B) domain signed digest votes else initial) =
        st at hc ⊢
    split <;> rename_i hev <;> split <;> rename_i hsv
    · obtain ⟨C, hC, hproj⟩ := hc.symm.subset hsv.choose_spec.1
      have he := hev.choose_spec
      have hh := he.2 C hC
      have hbest := hsv.choose_spec.2 (project hev.choose) (hc.subset ⟨_, he.1, rfl⟩)
      have eq : project hev.choose = hsv.choose := by
        by_contra hn
        specialize hbest hn
        rw [← hproj, ← scores _ hC.1, ← scores _ he.1.1, roots, roots] at hbest
        rcases hh with h | ⟨h, h'⟩ <;> rcases hbest with j | ⟨j, j'⟩ <;> omega
      rw [← eq]
      exact ih _ he.1.1 _ (by decide)
    · exfalso
      apply hsv
      obtain ⟨C, hC, hbest⟩ := hev
      refine ⟨project C, hc.subset ⟨_, hC, rfl⟩, ?_⟩
      intro D hD hn
      obtain ⟨E, hE, rfl⟩ := hc.symm.subset hD
      rw [← scores _ hE.1, ← scores _ hC.1, roots, roots]
      rcases hbest E hE with h | ⟨h, hr⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, hr.lt_of_ne (fun he => hn (congrArg project (inj hC.1 hE.1 he).symm))⟩
    · exfalso
      apply hev
      obtain ⟨D, hD, hbest⟩ := hsv
      obtain ⟨C, hC, rfl⟩ := hc.symm.subset hD
      refine ⟨C, hC, ?_⟩
      intro E hE
      by_cases he : project E = project C
      · have hr := congrArg Goldilocks.Block.root he
        rw [roots, roots] at hr
        obtain rfl := inj hE.1 hC.1 hr
        exact Or.inr ⟨rfl, le_rfl⟩
      · specialize hbest (project E) (hc.subset ⟨_, hE, rfl⟩) he
        rw [← scores _ hE.1, ← scores _ hC.1, roots, roots] at hbest
        exact hbest.imp_right fun h => ⟨h.1, h.2.le⟩
    · exact (roots B).symm

section Selection

open Goldilocks.AC (Blk Frm ACParams ACState depth)

variable {sp : ACParams} {FGP : Type} {Φ : Frame sp.n} {Ψ : Frm sp.n FGP}

/-- Compare the two deepest selections after preparing the candidate predicates. Each
beacon candidate has a refined representative, and each refined rank is the beacon
depth followed by the status step. Distinct qualifying beacons have distinct depths. -/
private theorem deepest_prepared {p : Node → Prop} {S : Set (Blk sp.n FGP)}
    (wf : Goldilocks.FrameOK Ψ) (sub : S ⊆ Ψ.tree)
    (cover : ∀ B ∈ S, ∃ x, p x ∧ x.root = B.root)
    (rank : ∀ x, p x → ∃ B ∈ S, x.root = B.root ∧ Confirmation.rank Φ x =
      2 * depth Ψ B + (if x.status = .pending then 0 else 1))
    (chain : S.InjOn (depth Ψ)) :
    (Confirmation.deepest Φ p).map Node.root =
      (Goldilocks.AC.deepest Ψ S).map Goldilocks.Block.root := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨B, hB⟩ := Goldilocks.AC.exists_deepest wf sub hn
    have best := Goldilocks.AC.deepest_mem hB
    obtain ⟨x, hx, hr⟩ := cover B best.1
    let b (st : Status) : Node := ⟨B.root, st⟩
    let top := if p (b .empty) then b .empty else if p (b .full) then b .full else b .pending
    have hp : p top := by
      dsimp [top]; split <;> try assumption
      split <;> try assumption
      obtain ⟨r, st⟩ := x; cases hr; cases st <;> simp_all [b]
    have ht : top.root = B.root := by dsimp [top]; split <;> simp_all [b]; split <;> rfl
    have hrt : Confirmation.rank Φ top =
        2 * depth Ψ B + (if top.status = .pending then 0 else 1) := by
      obtain ⟨D, hD, hroot, h⟩ := rank _ hp
      obtain rfl := wf.coherent.1 (sub hD) (sub best.1) (hroot.symm.trans ht)
      exact h
    have lower (y : Node) (hy : p y) (hr : y.root ≠ B.root) :
        Confirmation.rank Φ y < Confirmation.rank Φ top := by
      obtain ⟨D, hD, hroot, h⟩ := rank y hy
      have ne : D ≠ B := fun he => hr (he ▸ hroot)
      have lt : depth Ψ D < depth Ψ B := (best.2 D hD ne).resolve_right fun he =>
        ne (chain hD best.1 he.1)
      rw [h, hrt]; split <;> split <;> omega
    have hex : ∃ z, p z ∧ ∀ y, p y → Confirmation.rank Φ y < Confirmation.rank Φ z ∨
        (Confirmation.rank Φ y = Confirmation.rank Φ z ∧ (z.root < y.root ∨
          (z.root = y.root ∧ (z.status = y.status ∨ z.status = .empty)))) := by
      refine ⟨top, hp, fun y hy => ?_⟩
      by_cases hr : y.root = B.root
      · obtain ⟨D, hD, hrD, hd⟩ := rank y hy
        obtain rfl := wf.coherent.1 (sub hD) (sub best.1) (hrD.symm.trans hr)
        rw [hd, hrt, ht]
        obtain ⟨r, st⟩ := y; cases hr
        by_cases he : p (b .empty) <;> by_cases hf : p (b .full) <;>
          cases st <;> simp_all [top, b]
      · exact Or.inl (lower y hy hr)
    rw [Confirmation.deepest, dite_eq_left hex, hB]; simp only [Option.map_some, Option.some.injEq]
    by_contra he
    have := hex.choose_spec.2 top hp
    have := lower _ hex.choose_spec.1 he
    omega
  · have hnone : ∀ x, ¬p x := fun x hx => hn ⟨_, (rank x hx).choose_spec.1⟩
    have hs : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    simp [Confirmation.deepest, hnone, Goldilocks.AC.deepest, Goldilocks.AC.IsDeepest, hs]

/-- In a prepared view, `support` counts the stock signers. At a beacon (PENDING)
the refined count is exactly that count; a status child can only lose support. -/
structure PreparedSelection (Φ : Frame sp.n) (Ψ : Frm sp.n FGP) (s : Nat)
    (count : Node → Nat) (support : Blk sp.n FGP → Nat) where
  frameOK : Goldilocks.FrameOK Ψ
  beacon : ∀ B ∈ Ψ.tree, Confirmation.Candidate Φ s ⟨B.root, .pending⟩ ∧
    count ⟨B.root, .pending⟩ = support B
  refined : ∀ x, Confirmation.Candidate Φ s x → ∃ B ∈ Ψ.tree, x.root = B.root ∧
    count x ≤ support B ∧ Confirmation.rank Φ x =
      2 * depth Ψ B + (if x.status = .pending then 0 else 1)

/-- Equal prepared beacon support and whole-batch denominators select the same root
when ranks project by depth. The stock strict-majority chain theorem rules out ties. -/
theorem getConfirmation_prepared (A : ACState sp.n) (s : Nat) (V : Declaration sp.n Node)
    (prepared : PreparedSelection Φ Ψ s (fun x => V.score (Extends Φ x))
      (Goldilocks.AC.confirmationScore sp A Ψ s))
    (denom : V.participants.card = (Goldilocks.AC.voters {v | v ∈ A.pool s}).ncard) :
    (Confirmation.getConfirmation Φ s V).map Node.root =
      (Goldilocks.AC.getConfirmation sp A Ψ s).map Goldilocks.Block.root := by
  apply deepest_prepared prepared.frameOK (fun _ h => h.1)
  · intro B hB
    obtain ⟨hb, he⟩ := prepared.beacon B hB.1
    exact ⟨_, ⟨hb, by rw [he, denom]; exact hB.2.2⟩, rfl⟩
  · intro x hx
    obtain ⟨B, hB, hr, hle, hd⟩ := prepared.refined x hx.1
    exact ⟨B, ⟨hB, prepared.frameOK.rooted.2 _ hB,
      denom ▸ hx.2.trans_le (Nat.mul_le_mul_left 2 hle)⟩, hr, hd⟩
  · intro B hB C hC he
    let W : Goldilocks.AC.View sp.n := ⟨{v | v ∈ A.pool s}, {v | v ∈ A.pool s ∧
      Goldilocks.AC.resolutionTime A Ψ v < Goldilocks.AC.ETime.of (sp.ts s + 2 * sp.Δ)}⟩
    have hc := Goldilocks.AC.majority_chain sp FGP Ψ W s B C prepared.frameOK
      (fun _ h => h.1) hB.1 hC.1 hB.2.2 hC.2.2
    by_contra hn
    rcases hc with h | h
    · exact (Goldilocks.AC.depth_lt_of_anc prepared.frameOK h hn hC.1).ne he
    · exact (Goldilocks.AC.depth_lt_of_anc prepared.frameOK h (Ne.symm hn) hB.1).ne he.symm

/-- With optimism enabled, compare actual signers, projected vetoes on quorum candidates,
and the refined rank. No two distinct quorum beacons may tie by depth. -/
theorem optimisticSelect_prepared (A : ACState sp.n) (t : Time) (V : Declaration sp.n Node)
    (enabled : sp.optimistic = true) (veto : Node → Prop)
    (prepared : PreparedSelection Φ Ψ (sp.slot t)
      (fun x => (Confirmation.actual Φ { V with held := V.support } x).card)
      (fun B => (Goldilocks.AC.optimisticVoters sp A Ψ (sp.slot t) B).ncard))
    (locks : ∀ x B, Confirmation.Candidate Φ (sp.slot t) x → B ∈ Ψ.tree → x.root = B.root →
      3 * sp.committeeSize ≤ 4 * (Confirmation.actual Φ { V with held := V.support } x).card →
      (veto x ↔ Goldilocks.AC.conflictsWithLock sp A.locks Ψ t B))
    (chain : Set.InjOn (depth Ψ) {B ∈ Ψ.tree | 3 * sp.committeeSize ≤
      4 * (Goldilocks.AC.optimisticVoters sp A Ψ (sp.slot t) B).ncard}) :
    (Confirmation.optimisticSelect sp Φ t (Goldilocks.AC.joined sp A t) veto V).map Node.root =
      (Goldilocks.AC.optimisticSelect sp A Ψ t).map Goldilocks.Block.root := by
  classical
  unfold Confirmation.optimisticSelect Goldilocks.AC.optimisticSelect
  dsimp only
  split_ifs with h k k
  · exfalso
    rcases k with k | k | k | k
    · exact k h.1
    · omega
    · exact h.2.2.not_ge k
    · simp [enabled] at k
  · apply deepest_prepared prepared.frameOK (fun _ h => h.1)
    · intro B hB
      obtain ⟨hc, he⟩ := prepared.beacon B hB.1
      have hq := he.symm ▸ hB.2.1
      exact ⟨_, ⟨hc, fun hv => hB.2.2 ((locks _ _ hc hB.1 rfl hq).mp hv), hq⟩, rfl⟩
    · intro x hx
      obtain ⟨B, hB, hr, hle, hd⟩ := prepared.refined x hx.1
      exact ⟨B, ⟨hB, hx.2.2.trans (Nat.mul_le_mul_left 4 hle), fun hv =>
        hx.2.1 ((locks _ _ hx.1 hB hr hx.2.2).mpr hv)⟩, hr, hd⟩
    · intro B hB C hC he
      exact chain ⟨hB.1, hB.2.1⟩ ⟨hC.1, hC.2.1⟩ he
  · rfl
  · exfalso
    push Not at k
    exact h ⟨k.1, Nat.pos_of_ne_zero k.2.1, k.2.2.1⟩

end Selection

end Consensus.EpbsGoldilocks.Test

end
