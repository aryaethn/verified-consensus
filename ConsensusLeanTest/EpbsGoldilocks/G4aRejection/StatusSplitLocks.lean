module
public import ConsensusLeanTest.EpbsGoldilocks.G4bRejection.Kit

@[expose] public section

/-! # X4: a fresh status split without an honest proposer locks the beacon only

Sleepy case 2 under fix (a′). Eight seats: honest `0..4`, faulty `5, 6, 7`. `B` (root 1, slot 1,
digest 7) is a child of genesis `G` binding EMPTY, and there is no unique slot-2 proposal
(`fullBound = false`).

* PTC view divergence (decided). Voter P's pool holds early YES from `0, 1, 2, 5, 6` and NO from
  `3`: a YES majority (`p_majority`). Voter Q also holds late NO ballots from `5, 6`, which the
  not-bound rule counts, so `5, 6` become pairs on the NO side: no majority (`q_no_majority`).
* The fresh split (`chooseStatus`, slot `B.slot + 1`; the slot-1 votes are origin votes on
  `(B, PENDING)`, so `e = f = 0`): P takes FULL (`p_full`), Q takes EMPTY (`q_empty`).
* The slot-2 batch, under (a′)'s count over resolved support: `⟨B,FULL⟩` has 4 actual signers and
  `⟨B,EMPTY⟩` has 4, neither reaching `3·8 ≤ 4·a` (`full_short`, `empty_short`). `(B, PENDING)`
  has 8, and the optimistic choice is `(B, PENDING)` (`select_pending`): every qualifying node
  is a common ancestor of both statuses. -/

namespace Consensus.EpbsGoldilocks.Test.G4aRejection.StatusSplitLocks

open G4bRejection

abbrev N := 8

/-! ## PTC view divergence -/

def yesS : Sample := ⟨1, 7, true⟩
def noS : Sample := ⟨1, 7, false⟩

def ballot (i : Fin N) (x : Sample) : PtcVote N := ⟨i, 1, x⟩

def poolP : PtcPool N := [(ballot 0 yesS, 5), (ballot 1 yesS, 5), (ballot 2 yesS, 5),
  (ballot 3 noS, 5), (ballot 5 yesS, 5), (ballot 6 yesS, 5)]

def poolQ : PtcPool N := poolP ++ [(ballot 5 noS, 20), (ballot 6 noS, 20)]

theorem p_majority : (ptcCount poolP 1 yesS 10 false false).participants.card <
    2 * (ptcCount poolP 1 yesS 10 false false).yes := by decide

theorem q_no_majority : ¬(ptcCount poolQ 1 yesS 10 false false).participants.card <
    2 * (ptcCount poolQ 1 yesS 10 false false).yes := by decide

/-! ## The frame -/

def hdr (k : Fin N) (digest : Nat) : Header N := ⟨none, ⟨1, k, digest, 0⟩, ⟨∅, ∅⟩, []⟩

def G : Beacon N := ⟨0, none, 0, 0, 0, [], hdr 0 0⟩
def B : Beacon N := ⟨1, some 0, 1, 1, 0, [], hdr 1 7⟩

def Φ : Frame N := ⟨{G, B}, G, {G, B}⟩

abbrev bP : Node := ⟨1, .pending⟩
abbrev bF : Node := ⟨1, .full⟩
abbrev bE : Node := ⟨1, .empty⟩
abbrev gE : Node := ⟨0, .empty⟩
abbrev gP : Node := ⟨0, .pending⟩

theorem fin_Φ : Φ.tree.Finite := (Set.finite_singleton _).insert _

theorem inj_Φ : Set.InjOn Goldilocks.Block.root Φ.tree := by
  rintro X (rfl | rfl) Y (rfl | rfl) h <;> first | rfl | cases h

theorem e_gP_gE : RefinedEdge Φ gP gE := ⟨G, Or.inl rfl, rfl, Or.inl ⟨rfl, rfl, by decide⟩⟩
theorem e_gE_bP : RefinedEdge Φ gE bP :=
  ⟨G, Or.inl rfl, rfl, Or.inr ⟨rfl, B, Or.inr rfl, rfl, rfl, by simp [G, B], rfl⟩⟩
theorem e_bP_bF : RefinedEdge Φ bP bF := ⟨B, Or.inr rfl, rfl, Or.inl ⟨rfl, rfl, by decide⟩⟩
theorem e_bP_bE : RefinedEdge Φ bP bE := ⟨B, Or.inr rfl, rfl, Or.inl ⟨rfl, rfl, by decide⟩⟩

theorem ext_gP_bP : Extends Φ gP bP :=
  (Relation.ReflTransGen.single e_gP_gE).tail e_gE_bP
theorem ext_gE_bP : Extends Φ gE bP := Relation.ReflTransGen.single e_gE_bP

/-- The refined predecessors of a node in `Φ`. -/
theorem pred {a b : Node} (h : RefinedEdge Φ a b) :
    (b = bF ∧ a = bP) ∨ (b = bE ∧ a = bP) ∨ (b = bP ∧ a = gE) ∨ (b = gE ∧ a = gP) ∨
      (b.root = 0 ∧ b.status ≠ .pending ∧ a = gP) ∨
      (b.root = 1 ∧ b.status ≠ .pending ∧ a = bP) := by
  obtain ⟨X, hX, hXa, he | ⟨hb, C, hC, hCb, hXC⟩⟩ := h
  · obtain ⟨ha, hbr, hbs⟩ := he
    rcases hX with rfl | rfl
    · right; right; right; right; left
      exact ⟨hbr, hbs, node_eq hXa.symm ha⟩
    · right; right; right; right; right
      exact ⟨hbr, hbs, node_eq hXa.symm ha⟩
  · rcases hX with rfl | rfl <;> rcases hC with rfl | rfl <;> obtain ⟨hp, -, hs⟩ := hXC <;>
      simp [G, B] at hp
    right; right; left
    refine ⟨node_eq hCb.symm hb, node_eq hXa.symm ?_⟩
    rcases hsa : a.status with _ | _ | _ <;> simp [hsa, hdr, B, G] at hs ⊢

/-- Ancestors of `(B, s)` for a non-pending `s` that `B` does not bind below: `(B, s)` itself,
`(B, PENDING)`, `(G, EMPTY)`, `(G, PENDING)`. -/
theorem anc_status {y : Node} (st : Status) (h : Extends Φ y ⟨1, st⟩) :
    y = ⟨1, st⟩ ∨ y = bP ∨ y = gE ∨ y = gP := by
  refine of_extends_closed (Q := fun y : Node => y = ⟨1, st⟩ ∨ y = bP ∨ y = gE ∨ y = gP)
    (fun a b he hb => ?_) h (Or.inl rfl)
  rcases pred he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hr, hs, rfl⟩ |
      ⟨hr, hs, rfl⟩
  all_goals first
    | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))
    | (rcases hb with rfl | rfl | rfl | rfl <;> simp_all)

theorem common_anc {y : Node} (hF : Extends Φ y bF) (hE : Extends Φ y bE) : Extends Φ y bP := by
  rcases anc_status .full hF with h | h | h | h
  · rcases anc_status .empty (h ▸ hE) with h' | h' | h' | h' <;> simp_all
  all_goals subst h
  · exact Relation.ReflTransGen.refl
  · exact ext_gE_bP
  · exact ext_gP_bP

/-! ## The fresh split at the two voters -/

/-- The slot-1 origin votes. -/
def V1 : Declaration N Node := ⟨{⟨0, 1, bP⟩, ⟨1, 1, bP⟩}, {⟨0, 1, bP⟩, ⟨1, 1, bP⟩}⟩

/-- Ancestors of `(B, PENDING)`: itself, `(G, EMPTY)`, `(G, PENDING)`. -/
theorem anc_bP {y : Node} (h : Extends Φ y bP) : y = bP ∨ y = gE ∨ y = gP := by
  refine of_extends_closed (Q := fun y : Node => y = bP ∨ y = gE ∨ y = gP)
    (fun a b he hb => ?_) h (Or.inl rfl)
  rcases pred he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hr, hs, rfl⟩ |
      ⟨hr, hs, rfl⟩
  all_goals first
    | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact Or.inl rfl
    | (rcases hb with rfl | rfl | rfl <;> simp_all)

theorem not_ext_status (st : Status) (hst : st ≠ .pending) : ¬Extends Φ ⟨1, st⟩ bP := by
  intro h
  rcases anc_bP h with h | h | h <;> simp_all

theorem score_zero (st : Status) (hst : st ≠ .pending) :
    V1.score (Extends Φ ⟨1, st⟩) true = 0 := by
  classical
  have h := not_ext_status st hst
  simp [Declaration.score, Declaration.participants, V1, h] <;> decide

open Classical in
theorem fresh_status (dom : Node → Prop) (signed : Envelope N → Prop) (p : PtcCount N)
    (hF : dom bF) (hE : dom bE) (hheld : FullHeld signed id B) :
    chooseStatus Φ gP 2 B V1 p dom signed id =
      if directMajority B p then Status.full else Status.empty := by
  classical
  unfold chooseStatus
  simp only [show 2 = B.slot + 1 by decide, ↓reduceIte]
  simp only [show B.root = 1 from rfl]
  rw [score_zero .full (by decide), score_zero .empty (by decide)]
  simp [hF, hE, hheld]

theorem dm_iff (pool : PtcPool N) :
    directMajority B (ptcCount pool 1 yesS 10 false false) ↔
      (ptcCount pool 1 yesS 10 false false).participants.card <
        2 * (ptcCount pool 1 yesS 10 false false).yes := by
  simp [directMajority, PtcCount.score, ptcCount, B, hdr, yesS]

theorem p_full (dom : Node → Prop) (signed : Envelope N → Prop) (hF : dom bF) (hE : dom bE)
    (hheld : FullHeld signed id B) :
    chooseStatus Φ gP 2 B V1 (ptcCount poolP 1 yesS 10 false false) dom signed id = .full := by
  rw [fresh_status _ _ _ hF hE hheld]
  simp [(dm_iff _).2 p_majority]

theorem q_empty (dom : Node → Prop) (signed : Envelope N → Prop) (hF : dom bF) (hE : dom bE)
    (hheld : FullHeld signed id B) :
    chooseStatus Φ gP 2 B V1 (ptcCount poolQ 1 yesS 10 false false) dom signed id = .empty := by
  rw [fresh_status _ _ _ hF hE hheld]
  have h : ¬directMajority B (ptcCount poolQ 1 yesS 10 false false) :=
    fun h => q_no_majority ((dm_iff _).1 h)
  simp [h]

/-! ## The slot-2 batch under (a′) -/

def hv (i : Fin N) (x : Node) : HeadVote N := ⟨i, 2, x⟩

def fullV : Finset (HeadVote N) := {hv 0 bF, hv 1 bF, hv 2 bF, hv 5 bF}
def emptyV : Finset (HeadVote N) := {hv 3 bE, hv 4 bE, hv 6 bE, hv 7 bE}

/-- The batch read at the voters, with every vote resolved (honest FULL voters hold the
envelope and relay it). (a′) counts `{V with held := V.support}`, here the same set. -/
def V2 : Declaration N Node := ⟨fullV ∪ emptyV, fullV ∪ emptyV⟩

theorem tree1 : ∃ X ∈ Φ.tree, X.root = 1 := ⟨B, Or.inr rfl, rfl⟩

theorem not_ext_FE : ¬Extends Φ bF bE := fun h => by
  rcases anc_status .empty h with h | h | h | h <;> simp at h
theorem not_ext_EF : ¬Extends Φ bE bF := fun h => by
  rcases anc_status .full h with h | h | h | h <;> simp at h

theorem full_count :
    (Confirmation.actual Φ { V2 with held := V2.support } bF).card = 4 := by
  classical
  have h : Confirmation.actual Φ { V2 with held := V2.support } bF = {0, 1, 2, 5} := by
    unfold Confirmation.actual
    simp only [V2, fullV, emptyV, Finset.union_insert, Finset.insert_union,
      Finset.singleton_union, Finset.filter_insert, Finset.filter_singleton, hv,
      Relation.ReflTransGen.refl, not_ext_FE, tree1, and_true, ite_true,
      ite_false]
    decide
  rw [h]; rfl

theorem empty_count :
    (Confirmation.actual Φ { V2 with held := V2.support } bE).card = 4 := by
  classical
  have h : Confirmation.actual Φ { V2 with held := V2.support } bE = {3, 4, 6, 7} := by
    unfold Confirmation.actual
    simp only [V2, fullV, emptyV, Finset.union_insert, Finset.insert_union,
      Finset.singleton_union, Finset.filter_insert, Finset.filter_singleton, hv,
      Relation.ReflTransGen.refl, not_ext_EF, tree1, and_true, ite_true,
      ite_false]
    decide
  rw [h]; rfl

theorem full_short : ¬3 * 8 ≤ 4 * (Confirmation.actual Φ { V2 with held := V2.support } bF).card :=
  by rw [full_count]; decide

theorem empty_short :
    ¬3 * 8 ≤ 4 * (Confirmation.actual Φ { V2 with held := V2.support } bE).card := by
  rw [empty_count]; decide

theorem pending_count :
    (Confirmation.actual Φ { V2 with held := V2.support } bP).card = 8 := by
  classical
  have e1 : Extends Φ bP bF := Relation.ReflTransGen.single e_bP_bF
  have e2 : Extends Φ bP bE := Relation.ReflTransGen.single e_bP_bE
  have h : Confirmation.actual Φ { V2 with held := V2.support } bP = Finset.univ := by
    unfold Confirmation.actual
    simp only [V2, fullV, emptyV, Finset.union_insert, Finset.insert_union,
      Finset.singleton_union, Finset.filter_insert, Finset.filter_singleton, hv, e1, e2, tree1,
      and_true, ite_true]
    decide
  rw [h]; rfl

/-- A qualifying node is extended by a FULL vote and an EMPTY vote, so it is an ancestor of
`(B, PENDING)`. -/
theorem qualifying_below {y : Node}
    (hy : 3 * 8 ≤ 4 * (Confirmation.actual Φ { V2 with held := V2.support } y).card) :
    Extends Φ y bP := by
  classical
  have bound (T : Finset (HeadVote N)) (hT : (T.image Ballot.signer).card ≤ 4)
      (S : Finset (HeadVote N)) (hS : S ⊆ T) (h : 3 * 8 ≤ 4 * (S.image Ballot.signer).card) :
      False := by
    have := (Finset.card_le_card (Finset.image_subset_image hS)).trans hT
    omega
  unfold Confirmation.actual at hy
  simp only [V2] at hy
  by_cases hF : Extends Φ y bF
  · by_cases hE : Extends Φ y bE
    · exact common_anc hF hE
    · refine (bound fullV (by decide) _ (fun v hv' => ?_) hy).elim
      simp only [Finset.mem_filter, Finset.mem_union] at hv'
      rcases hv'.1 with h | h
      · exact h
      · simp only [emptyV, Finset.mem_insert, Finset.mem_singleton, hv] at h
        rcases h with rfl | rfl | rfl | rfl <;> exact absurd hv'.2.1 hE
  · refine (bound emptyV (by decide) _ (fun v hv' => ?_) hy).elim
    simp only [Finset.mem_filter, Finset.mem_union] at hv'
    rcases hv'.1 with h | h
    · simp only [fullV, Finset.mem_insert, Finset.mem_singleton, hv] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact absurd hv'.2.1 hF
    · exact h

/-- **Both voters lock the beacon only.** The optimistic choice of slot 2 (committee 8, no veto)
over (a′)'s count is `(B, PENDING)`. -/
theorem select_pending :
    Confirmation.deepest Φ (fun x => Confirmation.Candidate Φ 2 x ∧ ¬False ∧
      3 * 8 ≤ 4 * (Confirmation.actual Φ { V2 with held := V2.support } x).card) = some bP :=
  deepest_eq_top fin_Φ inj_Φ
    ⟨⟨B, Or.inr rfl, Relation.ReflTransGen.single ⟨Or.inl rfl, Or.inr rfl, rfl⟩, rfl, Or.inl rfl⟩,
      not_false, by rw [pending_count]; decide⟩
    fun y hy => qualifying_below hy.2.2

end Consensus.EpbsGoldilocks.Test.G4aRejection.StatusSplitLocks

end
