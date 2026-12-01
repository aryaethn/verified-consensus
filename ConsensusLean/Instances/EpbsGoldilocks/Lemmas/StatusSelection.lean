module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Confirmation
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Optimistic

/-! # Transfer through the old status split

As in the beacon cover argument, a carried signature can count as a wildcard on both
sides; only a non-equivocating signer can give the winning side a strict edge. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

private theorem node_eq {a b : Node} (hr : a.root = b.root) (hs : a.status = b.status) :
    a = b := by
  cases a; cases b; congr

private theorem refinedEdge_unique_parent {Φ : Frame n}
    (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree) :
    Relator.RightUnique (Function.swap (RefinedEdge Φ)) := by
  intro x a b ha hb
  obtain ⟨A, hA, hAr, ha | ha⟩ := ha
  · obtain ⟨B, hB, hBr, hb | hb⟩ := hb
    · exact node_eq (hAr.symm.trans (ha.2.1.symm.trans (hb.2.1.trans hBr)))
        (ha.1.trans hb.1.symm)
    · exact (ha.2.2 hb.1).elim
  · obtain ⟨B, hB, hBr, hb | hb⟩ := hb
    · exact (hb.2.2 ha.1).elim
    · obtain ⟨_, X, hX, hXr, hAX⟩ := ha
      obtain ⟨_, Y, hY, hYr, hBY⟩ := hb
      have hXY := hRoot hX hY (hXr.trans hYr.symm)
      subst Y
      have hAB : A.root = B.root := Option.some.inj (hAX.1.symm.trans hBY.1)
      obtain rfl := hRoot hA hB hAB
      refine node_eq (hAr.symm.trans hBr) ?_
      cases hsa : a.status <;> cases hsb : b.status <;>
        simp_all [ChildBinds]

/-- Compatibility of two optimistic origins in a common refined frame. `sameTarget`
is the trace obligation: a non-faulty signer in this batch cannot have two targets. -/
theorem optimistic_origins_compatible {Φ : Frame n} (hRoot : Set.InjOn Goldilocks.Block.root Φ.tree)
    {a b : Node} {V W : Declaration n Node} {C F : Set (Fin n)} {N : Nat}
    (hN : C.ncard = N)
    (hV : (Confirmation.actual Φ V a : Set (Fin n)) ⊆ C)
    (hW : (Confirmation.actual Φ W b : Set (Fin n)) ⊆ C)
    (hqV : 3 * N ≤ 4 * (Confirmation.actual Φ V a).card)
    (hqW : 3 * N ≤ 4 * (Confirmation.actual Φ W b).card)
    (hf : 2 * (C ∩ F).ncard < C.ncard)
    (sameTarget : ∀ v ∈ V.held, ∀ w ∈ W.held, v.signer = w.signer → v.signer ∉ F →
      v.target = w.target) : Extends Φ a b ∨ Extends Φ b a := by
  classical
  refine ProtocolBlocks.AC.optimistic_origins_compatible (below := Extends Φ)
    (fun ha hb => ?_) hN hV hW (by simpa) (by simpa) hf ?_
  · have h := (Relation.reflTransGen_swap.mpr ha).total_of_right_unique
      (refinedEdge_unique_parent hRoot) (Relation.reflTransGen_swap.mpr hb)
    exact h.elim (fun h => Or.inr (Relation.reflTransGen_swap.mp h))
      (fun h => Or.inl (Relation.reflTransGen_swap.mp h))
  · rintro k ⟨hv, hw⟩ hk
    obtain ⟨v, hv', hvk⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    obtain ⟨w, hw', hwk⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    obtain ⟨hv, hva, -⟩ := Finset.mem_filter.mp hv'
    obtain ⟨hw, hwb, -⟩ := Finset.mem_filter.mp hw'
    exact ⟨v.target, hva, (sameTarget v hv w hw (hvk.trans hwk.symm) (hvk ▸ hk)).symm ▸ hwb⟩

open Classical in
private theorem score_of_cover (V : Declaration n Node) (p q : Node → Prop)
    (S K : Finset (Fin n)) (hSK : S ⊆ K) (hVK : V.participants ⊆ K)
    (hCarry : ∀ i ∈ S, ∃ v ∈ V.held, v.signer = i ∧ v ∈ V.support ∧ p v.target)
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
    obtain ⟨v, hv, hSign, hSup, hp⟩ := hCarry i hi
    rw [@Finset.mem_filter _ _ _ _ _]
    refine ⟨Finset.mem_image.mpr ⟨v, hv, hSign⟩, ?_⟩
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
      obtain ⟨v, hv, hSign, -, hpv⟩ := hCarry i hiS
      have hEq := Finset.card_le_one.mp (Nat.le_of_not_gt h) v
        (Finset.mem_filter.mpr ⟨hv, hSign⟩) w hw
      exact hExclusive w.target (hEq ▸ hpv) hqw
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hVK hiV, hiS⟩)
  have hV := Finset.card_le_card hVK
  have hUnion := hUpper.trans (Finset.card_union_le _ _)
  have hDiff := Finset.card_sdiff_add_card_eq_card hSK
  have hMargin' : K.card + equiv.card < 2 * S.card := hMargin
  omega

open Classical in
/-- From `s+2` on, a carried cover transfers a viable status under (b′). The anchor
must not already extend the opposite status. `hExclusive` is the frame geometry:
one target cannot extend both siblings. An equivocation inside the cover is charged to both
scores; outside the cover it has already been charged to the opponent. -/
theorem selectsFull_of_carried_cover (Φ : Frame n) (B : Beacon n) (V : Declaration n Node)
    (anchor : Node) (viable : Node → Prop) (full : Bool) (S K : Finset (Fin n))
    (hSK : S ⊆ K) (hVK : V.participants ⊆ K)
    (hCarry : ∀ i ∈ S, ∃ v ∈ V.held, v.signer = i ∧ v ∈ V.support ∧
      Extends Φ ⟨B.root, if full then .full else .empty⟩ v.target)
    (hExclusive : ∀ x, Extends Φ ⟨B.root, .full⟩ x → ¬ Extends Φ ⟨B.root, .empty⟩ x)
    (hViable : viable ⟨B.root, if full then .full else .empty⟩)
    (hAnchor : ¬ Extends Φ ⟨B.root, if full then .empty else .full⟩ anchor)
    (hMargin : K.card + (S.filter fun i => 1 < (V.held.filter fun v => v.signer = i).card).card <
      2 * S.card) :
    ForkChoice.selectsFull Φ anchor V B viable ↔ full = true := by
  cases full with
  | true =>
    have h := score_of_cover V _ _ S K hSK hVK hCarry hExclusive hMargin
    exact ⟨fun _ => rfl, fun _ => ⟨hViable, Or.inr (Or.inr h)⟩⟩
  | false =>
    have h := score_of_cover V _ _ S K hSK hVK hCarry (fun x he hf => hExclusive x hf he) hMargin
    constructor
    · rintro ⟨-, h | h | ⟨-, hl⟩⟩
      · exact (h hViable).elim
      · exact (hAnchor h).elim
      · exact (Nat.not_lt_of_ge (Nat.le_of_lt h.2) hl).elim
    · intro h
      contradiction

/-- The stock optimistic count pays the cover margin when equivocal signers are strictly
below half the assigned committee. At equality the arithmetic permits a score tie, which
does not transfer FULL. -/
theorem optimistic_cover_margin (S K E : Finset (Fin n)) (hOpt : 3 * K.card ≤ 4 * S.card)
    (hFault : 2 * E.card < K.card) : K.card + E.card < 2 * S.card := by
  omega

open Classical in
/-- Transfer a stock optimistic quorum for a descendant to the old split at `B`.
Each counted key must supply a resolved extension of the stored status in the receiving frame.
Only equivocations by members of that quorum need to be strictly below half the committee. -/
theorem selectsFull_of_optimistic_quorum (source receiver : Frame n) (B : Beacon n)
    (before after : Declaration n Node) (confirmed anchor : Node) (viable : Node → Prop)
    (full : Bool) (K : Finset (Fin n))
    (hAssigned : Confirmation.actual source before confirmed ⊆ K)
    (hParticipants : after.participants ⊆ K)
    (hQuorum : 3 * K.card ≤ 4 * (Confirmation.actual source before confirmed).card)
    (hFault : 2 * ((Confirmation.actual source before confirmed).filter
      fun i => 1 < (after.held.filter fun v => v.signer = i).card).card < K.card)
    (hCarry : ∀ i ∈ Confirmation.actual source before confirmed,
      ∃ v ∈ after.held, v.signer = i ∧ v ∈ after.support ∧
        Extends receiver ⟨B.root, if full then .full else .empty⟩ v.target)
    (hExclusive : ∀ x, Extends receiver ⟨B.root, .full⟩ x →
      ¬ Extends receiver ⟨B.root, .empty⟩ x)
    (hViable : viable ⟨B.root, if full then .full else .empty⟩)
    (hAnchor : ¬ Extends receiver ⟨B.root, if full then .empty else .full⟩ anchor) :
    ForkChoice.selectsFull receiver anchor after B viable ↔ full = true :=
  selectsFull_of_carried_cover receiver B after anchor viable full _ K hAssigned hParticipants
    hCarry hExclusive hViable hAnchor (optimistic_cover_margin _ K _ hQuorum hFault)

private def oneBeacon : Beacon 1 :=
  ⟨1, none, 1, 0, 0, [], ⟨none, ⟨1, 0, 0, 0⟩, ⟨∅, ∅⟩, ⟨∅, ∅⟩, []⟩⟩

private def oneEmptyVote : HeadVote 1 := ⟨0, 2, ⟨1, .empty⟩⟩

/-- Even a unanimous, carried EMPTY vote does not override an already crossed FULL anchor. -/
theorem unanimous_empty_does_not_override_full_anchor :
    ∃ B : Beacon 1, ∃ Φ : Frame 1, ∃ V : Declaration 1 Node,
      B ∈ Φ.tree ∧ V.participants.card = 1 ∧
      V.score (Extends Φ ⟨B.root, .empty⟩) = 1 ∧
      ForkChoice.selectsFull Φ ⟨B.root, .full⟩ V B (fun _ => True) := by
  classical
  refine ⟨oneBeacon, ⟨{oneBeacon}, oneBeacon, {oneBeacon}⟩,
    ⟨{oneEmptyVote}, {oneEmptyVote}⟩, Set.mem_singleton _, ?_, ?_,
    trivial, Or.inr (Or.inl Relation.ReflTransGen.refl)⟩
  · simp [Declaration.participants]
  · simp [Declaration.score, Declaration.participants, oneEmptyVote, oneBeacon,
      Relation.ReflTransGen.refl, Finset.filter_singleton]

private def tieBeacon : Beacon 4 :=
  ⟨1, none, 1, 0, 0, [], ⟨none, ⟨1, 0, 0, 0⟩, ⟨∅, ∅⟩, ⟨∅, ∅⟩, []⟩⟩

private def tieFrame : Frame 4 := ⟨{tieBeacon}, tieBeacon, {tieBeacon}⟩

private theorem tie_extends {s : Status} (hs : s ≠ .pending) (x : Node) :
    Extends tieFrame ⟨1, s⟩ x ↔ x = ⟨1, s⟩ := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ he ih =>
      rw [ih] at he
      obtain ⟨B, -, -, hChange | ⟨-, C, hC, -, hBind⟩⟩ := he
      · exact (hs hChange.1).elim
      · have hc : C = tieBeacon := Set.mem_singleton_iff.mp hC
        subst C
        have h : none = some B.root := hBind.1
        contradiction
  · rintro rfl
    exact Relation.ReflTransGen.refl

private def tieVote (i : Fin 4) (s : Status) : HeadVote 4 := ⟨i, 2, ⟨1, s⟩⟩

private def tieVotes : Finset (HeadVote 4) :=
  {tieVote 0 .full, tieVote 1 .full, tieVote 1 .empty,
   tieVote 2 .full, tieVote 2 .empty, tieVote 3 .empty}

private def tieView : Declaration 4 Node := ⟨tieVotes, tieVotes⟩

private theorem filter_eq_of_mem_iff {α : Type} {p q : α → Prop} {s : Finset α}
    (dp : DecidablePred p) (dq : DecidablePred q) (h : ∀ a ∈ s, p a ↔ q a) :
    @Finset.filter α p dp s = @Finset.filter α q dq s := Finset.filter_congr h

/-- At half equivocal keys, an actual three-quarter FULL quorum can tie EMPTY in (b′). -/
theorem half_equivocal_quorum_full_ties_empty :
    ∃ B : Beacon 4, ∃ Φ : Frame 4, ∃ V : Declaration 4 Node,
      B ∈ Φ.tree ∧ V.participants.card = 4 ∧
      (V.participants.filter (fun i => 1 < (V.held.filter fun v => v.signer = i).card)).card = 2 ∧
      (Confirmation.actual Φ V ⟨B.root, .full⟩).card = 3 ∧
      V.score (Extends Φ ⟨B.root, .full⟩) true = 3 ∧
      V.score (Extends Φ ⟨B.root, .empty⟩) true = 3 ∧
      ¬ ForkChoice.selectsFull Φ ⟨B.root, .pending⟩ V B (fun _ => True) := by
  refine ⟨tieBeacon, tieFrame, tieView, Set.mem_singleton _, ?_⟩
  have hr : ∀ v ∈ tieVotes, ∃ B ∈ tieFrame.tree, B.root = v.target.root := by
    intro v hv
    refine ⟨tieBeacon, Set.mem_singleton _, ?_⟩
    simp only [tieVotes, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hF := tie_extends (s := .full) (by decide)
  have hPart : tieView.participants = {0, 1, 2, 3} := by
    simp only [Declaration.participants, tieView, tieVotes, Finset.image_insert,
      Finset.image_singleton, tieVote]
    decide
  have hs : ∀ (s : Status), s ≠ .pending →
      tieView.score (Extends tieFrame ⟨1, s⟩) true =
        (({0, 1, 2, 3} : Finset (Fin 4)).filter fun i =>
          let own := tieVotes.filter fun v => v.signer = i
          if 1 < own.card then True else ∃ v ∈ own, v.target = ⟨1, s⟩).card := by
    intro s hn
    unfold Declaration.score
    rw [hPart]
    apply congrArg Finset.card
    refine filter_eq_of_mem_iff _ _ ?_
    intro i _
    let own := tieVotes.filter fun v => v.signer = i
    change (if 1 < own.card then true = true
      else ∃ v ∈ own, v ∈ tieVotes ∧ Extends tieFrame ⟨1, s⟩ v.target) ↔
      (if 1 < own.card then True else ∃ v ∈ own, v.target = ⟨1, s⟩)
    by_cases h : 1 < own.card
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h, tie_extends hn]
      constructor
      · rintro ⟨v, hv, -, ht⟩
        exact ⟨v, hv, ht⟩
      · rintro ⟨v, hv, ht⟩
        exact ⟨v, hv, Finset.filter_subset _ _ hv, ht⟩
  have hFull : tieView.score (Extends tieFrame ⟨1, .full⟩) true = 3 := by
    rw [hs .full (by decide)]
    decide
  have hEmpty : tieView.score (Extends tieFrame ⟨1, .empty⟩) true = 3 := by
    rw [hs .empty (by decide)]
    decide
  change _ ∧ _ ∧ (Confirmation.actual tieFrame tieView ⟨1, .full⟩).card = 3 ∧
    tieView.score (Extends tieFrame ⟨1, .full⟩) true = 3 ∧
    tieView.score (Extends tieFrame ⟨1, .empty⟩) true = 3 ∧ _
  refine ⟨by rw [hPart]; decide, ?_, ?_, hFull, hEmpty, ?_⟩
  · rw [hPart]
    decide
  · have hActual := (show ((tieVotes.filter (fun v => v.target = ⟨1, .full⟩)).image
        Ballot.signer).card = 3 by decide)
    unfold Confirmation.actual
    rw [← hActual]
    apply congrArg (fun vs : Finset (HeadVote 4) => (vs.image Ballot.signer).card)
    refine filter_eq_of_mem_iff _ _ ?_
    intro v hv
    simp [hF, hr v hv]
  · rintro ⟨-, h | h | ⟨-, h⟩⟩
    · exact h trivial
    · exact (by decide : (⟨1, .pending⟩ : Node) ≠ ⟨1, .full⟩) ((hF _).mp h)
    · have h' : tieView.score (Extends tieFrame ⟨1, .empty⟩) true <
          tieView.score (Extends tieFrame ⟨1, .full⟩) true := h
      rw [hEmpty, hFull] at h'
      exact (Nat.lt_irrefl 3) h'

end Consensus.EpbsGoldilocks

end
