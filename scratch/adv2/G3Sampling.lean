module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics

@[expose] public section

/-! # adv2: the G3 sampling gap, local steps (scratch)

The run (argued in `README-G3.md`): validators `p` (B's proposer, the only slot-1 PTC seat, and
P's builder) and `w` (the only C1 seat of slots 1–3, P's proposer, B's builder), both honest and
awake throughout, synchronous. `P` (root 1, slot 1) binds genesis EMPTY; its envelope reaches
both nodes, its sampling observation reaches only `p` (`p` records its own as the builder).
`B` (root 2, slot 2) is `p`'s proposal on `⟨P, FULL⟩`; `C` (root 3, slot 3) is `p`'s proposal on
`⟨P, EMPTY⟩`. The steps checked here, on the Spec functions:

* `ptc_proposer_yes`, `ptc_seat_no`: the PTC counts that the proposer reads, as computed by
  `ptcCount` (n = 2, decided), and `seat_ballot_no`: a seat without the sample signs NO.
* `proposer_full`: the proposer's status step at `P` (slot 2) is FULL. The slot-1 HEAD votes are
  origin votes `⟨P, PENDING⟩`, so `e = f = 0` (`score_full_origin`, `score_empty_origin`) and the
  tie is broken by `directMajority`, which `p`'s own YES gives.
* `proposer_empty_of_absent`: control. If the slot-1 PTC seat lacks the sample (signs NO), the
  same proposer takes EMPTY: FULL beats the tie only with a PTC majority of sample holders.
* `seat_not_domain_full`, `seat_empty`: the seat has no observation of root 1, so `⟨P, FULL⟩` is
  outside its walk domain and its status step at `P` is EMPTY.
* `seat_missing_dependency`: the seat defers any item that binds `P` FULL (B stays pending).
* `older_empty_at_c`: at slot 3 the proposer's older-split step at `P`, with the seat's slot-2
  vote `⟨P, EMPTY⟩` and `B` in its tree, is EMPTY, so `C` binds EMPTY.
* `payment_fails`: `paymentCount 1 = 1`, `releaseCount 1 = 1`, `5·0 < 1`; and with the proposer
  also seated (`n = 2`) its own vote is not enough: `paymentCount 2 = 2`.
* `SeatPremise` (A3's candidate, at one seat and one FULL ancestor): `premise_fails_at_seat`
  (the run violates it) and `premise_ready`, `premise_not_missing` (it supplies the sample
  that both `domain` and dependency resolution need; `tryHead`'s `observed` is the same
  predicate at `cutoff = ts s + Δ`). -/

namespace Consensus.EpbsGoldilocks.Test.Adv2.G3Sampling

-- Scratch only: this Mathlib deprecates `if_pos`/`if_neg`/`Set.mem_setOf_eq`, which the
-- repository's own files still use.
set_option linter.deprecated false

open Goldilocks

section Blocks

variable {n : Nat} (p w : Fin n)

def hdr (pp : Option Nat) (b : Bid n) : Header n := ⟨pp, b, ⟨∅, ∅⟩, []⟩

/-- Genesis. -/
def G : Beacon n := ⟨0, none, 0, p, 0, [], hdr none ⟨0, p, 0, 0⟩⟩
/-- `P`: slot 1, proposed by `w`, built by `p` (digest 7), binds genesis EMPTY. -/
def P : Beacon n := ⟨1, some 0, 1, w, 0, [], hdr none ⟨1, p, 7, 0⟩⟩
/-- `B`: slot 2, proposed by `p`, built by `w`, binds `P` FULL. -/
def B : Beacon n := ⟨2, some 1, 2, p, 0, [], hdr (some 7) ⟨2, w, 9, 1⟩⟩
/-- `P`'s envelope, signed by its builder `p`. -/
def eP : Envelope n := ⟨p, 1, 1, 7⟩

theorem eP_binds : (eP p).Binds (P p w) id := ⟨rfl, rfl, rfl, rfl⟩

/-- The frame at slot 2 before `B` is admitted (the proposer before proposing, the seat
throughout, since `B` stays pending there). -/
def Φ1 : Frame n := ⟨{x | x = G p ∨ x = P p w}, G p, {x | x = P p w}⟩

/-- The proposer's frame at slot 3, with `B`. -/
def Φ3 : Frame n := ⟨{x | x = G p ∨ x = P p w ∨ x = B p w}, G p, {x | x = B p w}⟩

/-- The slot-1 origin HEAD vote of `w` and the slot-2 EMPTY vote of `w`, as declarations. -/
def origin1 : Declaration n Node := ⟨{⟨w, 1, ⟨1, .pending⟩⟩}, {⟨w, 1, ⟨1, .pending⟩⟩}⟩
def empty2 : Declaration n Node := ⟨{⟨w, 2, ⟨1, .empty⟩⟩}, {⟨w, 2, ⟨1, .empty⟩⟩}⟩

/-- PTC counts of the slot-1 split as the proposer reads them. -/
def ptcYes : PtcCount n := ⟨⟨1, 7, true⟩, {p}, 1⟩
def ptcNo : PtcCount n := ⟨⟨1, 7, true⟩, {w}, 0⟩

end Blocks

section Ptc

/-- The proposer's PTC batch: its own YES ballot. -/
theorem ptc_proposer_yes :
    ptcCount [((⟨0, 1, ⟨1, 7, true⟩⟩ : PtcVote 2), (10 : Time))] 1 ⟨1, 7, true⟩ 12 true false =
      ptcYes (0 : Fin 2) := by
  simp only [ptcCount, ptcYes, PtcCount.mk.injEq, true_and]; decide

/-- If the PTC seat signed NO, the proposer's count has no YES. -/
theorem ptc_seat_no :
    ptcCount [((⟨1, 1, ⟨1, 7, false⟩⟩ : PtcVote 2), (10 : Time))] 1 ⟨1, 7, true⟩ 12 true false =
      ptcNo (1 : Fin 2) := by
  simp only [ptcCount, ptcNo, PtcCount.mk.injEq, true_and]; decide

end Ptc

section Steps

variable {n : Nat} {p w : Fin n}

open Classical in
theorem score_single {α : Type} (v : Ballot n α) (pos : α → Prop) (wc : Bool) :
    (⟨{v}, {v}⟩ : Declaration n α).score pos wc = if pos v.target then 1 else 0 := by
  classical
  unfold Declaration.score Declaration.participants
  simp only [Finset.image_singleton]
  by_cases h : pos v.target
  · simp only [h, if_true]
    rw [Finset.card_eq_one]
    refine ⟨v.signer, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h' => h'.1
    · rintro rfl
      refine ⟨rfl, ?_⟩
      simp [h, Finset.filter_singleton]
  · simp only [h, if_false]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi
    simp [h, Finset.filter_singleton]

/-- No refined edge leaves a non-pending node of `P` in `Φ1`: `P` has no child there. -/
theorem no_edge_Φ1 {st : Status} (hst : st ≠ .pending) (y : Node) :
    ¬ RefinedEdge (Φ1 p w) ⟨1, st⟩ y := by
  rintro ⟨X, hX, hr, (⟨h, -⟩ | ⟨-, C, hC, -, hb⟩)⟩
  · exact hst h
  · simp only [Φ1, Set.mem_setOf_eq] at hX hC
    rcases hX with rfl | rfl <;> simp [G, P] at hr
    rcases hC with rfl | rfl <;> simp [ChildBinds, G, P] at hb

theorem reach_Φ1 {st : Status} (hst : st ≠ .pending) {y : Node}
    (h : Extends (Φ1 p w) ⟨1, st⟩ y) : y = ⟨1, st⟩ := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, -⟩
  · exact h.symm
  · exact absurd hc (no_edge_Φ1 hst c)

theorem score_full_origin :
    (origin1 w).score (Extends (Φ1 p w) ⟨1, .full⟩) true = 0 := by
  rw [origin1, score_single, if_neg]
  intro h
  have := reach_Φ1 (p := p) (by decide) h
  simp at this

theorem score_empty_origin :
    (origin1 w).score (Extends (Φ1 p w) ⟨1, .empty⟩) true = 0 := by
  rw [origin1, score_single, if_neg]
  intro h
  have := reach_Φ1 (p := p) (by decide) h
  simp at this

theorem fullHeld_P : FullHeld (· = eP p) id (P p w) := ⟨eP p, rfl, eP_binds p w⟩

theorem directMajority_yes : directMajority (P p w) (ptcYes p) := by
  classical
  unfold directMajority PtcCount.score
  simp [ptcYes, P, hdr]

theorem not_directMajority_no : ¬ directMajority (P p w) (ptcNo w) := by
  classical
  unfold directMajority PtcCount.score
  simp [ptcNo]

/-- **The proposer takes FULL at `P`.** Origin votes give `e = f = 0`; its PTC YES majority
breaks the tie. -/
theorem proposer_full (anchor : Node) (viable : Node → Prop) (hF : viable ⟨1, .full⟩) :
    chooseStatus (Φ1 p w) anchor 2 (P p w) (origin1 w) (ptcYes p) viable (· = eP p) id =
      .full := by
  classical
  have hs : (P p w).root = 1 := rfl
  unfold chooseStatus
  rw [if_neg (by simp [P]), if_pos (by simp [P])]
  simp only [hs, score_full_origin, score_empty_origin]
  simp [hF, fullHeld_P, directMajority_yes]

/-- **Control: without a YES majority the proposer takes EMPTY.** -/
theorem proposer_empty_of_absent (anchor : Node) (viable : Node → Prop)
    (hF : viable ⟨1, .full⟩) (hE : viable ⟨1, .empty⟩) :
    chooseStatus (Φ1 p w) anchor 2 (P p w) (origin1 w) (ptcNo w) viable (· = eP p) id =
      .empty := by
  classical
  have hs : (P p w).root = 1 := rfl
  unfold chooseStatus
  rw [if_neg (by simp [P]), if_pos (by simp [P])]
  simp only [hs, score_full_origin, score_empty_origin]
  simp [hF, hE, fullHeld_P, not_directMajority_no]

/-- A seat that never observed a payload of root 1 has no `⟨1, FULL⟩` in any walk domain. -/
theorem seat_not_domain_full (sp : AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (S : Set (Beacon sp.n)) (hobs : ∀ x u, (x, u) ∈ A.observations → x.root ≠ 1) :
    ¬ AC.domain sp A Φ S ⟨1, .full⟩ := by
  rintro ⟨X, -, hX, (hp | ⟨hready, -⟩)⟩
  · cases hp
  obtain ⟨e, -, ⟨-, -, he, -⟩, u, hu⟩ := hready rfl
  exact hobs _ u hu (he.trans hX)

/-- **The seat takes EMPTY at `P`**, whatever the PTC count says. -/
theorem seat_empty (anchor : Node) (ptc : PtcCount n) (viable : Node → Prop)
    (signed : Envelope n → Prop) (hF : ¬ viable ⟨1, .full⟩) (hE : viable ⟨1, .empty⟩) :
    chooseStatus (Φ1 p w) anchor 2 (P p w) (origin1 w) ptc viable signed id = .empty := by
  classical
  unfold chooseStatus
  rw [if_neg (by simp [P]), if_pos (by simp [P])]
  have hs : (P p w).root = 1 := rfl
  simp only [hs]
  simp [hF, hE]

/-- **The seat defers `B`.** An item binding a held parent FULL, at a node with no observation of
that parent's root, is a missing dependency. -/
theorem seat_missing_dependency {ep : EpbsParams} {pub : Model.Public} (L : Family.Local ep pub)
    (o : Wire.Object pub.n) (i : Wire.Item pub.n) (Q : Beacon pub.n) (hi : o.msg = .item i)
    (hQ : L.node.fg.blocks (Wire.parentRoot ep.genesisRoot i.parent) = some Q)
    (hbind : i.header.parentPayload = some Q.acPayload.bid.digest)
    (hobs : ∀ x u, (x, u) ∈ L.node.ac.observations → x.root ≠ Q.root) :
    Family.missingDependency L o := by
  refine ⟨i, hi, ?_⟩
  rw [hQ]
  refine ⟨hbind, ?_⟩
  rintro ⟨e, -, ⟨-, -, he, -⟩, u, hu⟩
  exact hobs _ u hu he

/-- From `⟨1, FULL⟩` in `Φ3` only `⟨1, FULL⟩` and nodes of `B` are reachable. -/
theorem reach_Φ3 {y : Node} (h : Extends (Φ3 p w) ⟨1, .full⟩ y) :
    y = ⟨1, .full⟩ ∨ y.root = 2 := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ e ih =>
    obtain ⟨X, hX, hr, hcase⟩ := e
    simp only [Φ3, Set.mem_setOf_eq] at hX
    rcases ih with rfl | hb
    · rcases hcase with ⟨h, -⟩ | ⟨-, C, hC, hCr, hb⟩
      · cases h
      · simp only [Φ3, Set.mem_setOf_eq] at hC
        right
        rcases hX with rfl | rfl | rfl <;> simp [G, P, B] at hr
        rcases hC with rfl | rfl | rfl <;> simp_all [ChildBinds, G, P, B]
    · rcases hcase with ⟨-, h, -⟩ | ⟨-, C, hC, hCr, hb'⟩
      · right; rw [h, hr, hb]
      · simp only [Φ3, Set.mem_setOf_eq] at hC
        rcases hX with rfl | rfl | rfl <;> simp [G, P, B] at hr <;> try omega
        rcases hC with rfl | rfl | rfl <;> simp [ChildBinds, G, P, B] at hb'

theorem score_full_empty2 :
    (empty2 w).score (Extends (Φ3 p w) ⟨1, .full⟩) true = 0 := by
  rw [empty2, score_single, if_neg]
  intro h
  rcases reach_Φ3 h with h | h <;> simp at h

theorem score_empty_empty2 :
    (empty2 w).score (Extends (Φ3 p w) ⟨1, .empty⟩) true = 1 := by
  rw [empty2, score_single, if_pos Relation.ReflTransGen.refl]

/-- **`C`'s proposer takes EMPTY at `P` at slot 3**: the seat's EMPTY vote outweighs nothing on
FULL, even though the proposer holds `B` and the sample. -/
theorem older_empty_at_c (anchor : Node) (ptc : PtcCount n) (viable : Node → Prop)
    (signed : Envelope n → Prop) (hE : viable ⟨1, .empty⟩) :
    chooseStatus (Φ3 p w) anchor 3 (P p w) (empty2 w) ptc viable signed id = .empty := by
  classical
  unfold chooseStatus
  rw [if_neg (by simp [P]), if_neg (by simp [P])]
  unfold ForkChoice.olderStatus
  have hs : (P p w).root = 1 := rfl
  simp only [hs, score_full_empty2, score_empty_empty2]
  simp [hE]

end Steps

/-- The payment threshold with one seat, and with the proposer also seated. -/
theorem payment_fails :
    paymentCount 1 = 1 ∧ releaseCount 1 = 1 ∧ 5 * 0 < 1 ∧ paymentCount 2 = 2 := by decide

section Premise

variable {n : Nat}

/-- **A3's candidate premise at one seat and one FULL ancestor `Q`**: `Q` is `ReadyPayload` at
the seat's state, with its observation strictly before `cutoff` (`t + Δ`). -/
def SeatPremise (A : State n) (Q : Beacon n) (cutoff : Time) : Prop :=
  ReadyPayload Q A.holds
    (fun e => ∃ u < cutoff, (⟨e.slot, e.root, e.payload⟩, u) ∈ A.observations) id

/-- The run violates it at `w`. -/
theorem premise_fails_at_seat (A : State n) (Q : Beacon n) (cutoff : Time)
    (hobs : ∀ x u, (x, u) ∈ A.observations → x.root ≠ Q.root) : ¬ SeatPremise A Q cutoff := by
  rintro ⟨e, -, ⟨-, -, he, -⟩, u, -, hu⟩
  exact hobs _ u hu he

/-- It gives the readiness that `domain` and dependency resolution read. -/
theorem premise_ready (A : State n) (Q : Beacon n) (cutoff : Time) (h : SeatPremise A Q cutoff) :
    ReadyPayload Q A.holds A.sampled id := by
  obtain ⟨e, hh, hb, u, -, hu⟩ := h
  exact ⟨e, hh, hb, u, hu⟩

/-- With the premise at the seat's node state, `B` is not deferred on its FULL parent. -/
theorem premise_not_missing {ep : EpbsParams} {pub : Model.Public} (L : Family.Local ep pub)
    (o : Wire.Object pub.n) (i : Wire.Item pub.n) (Q : Beacon pub.n) (cutoff : Time)
    (hi : o.msg = .item i)
    (hQ : L.node.fg.blocks (Wire.parentRoot ep.genesisRoot i.parent) = some Q)
    (h : SeatPremise L.node.ac Q cutoff) : ¬ Family.missingDependency L o := by
  rintro ⟨i', hi', hm⟩
  rw [hi] at hi'
  cases hi'
  rw [hQ] at hm
  exact hm.2 (premise_ready _ _ _ h)

end Premise

end Consensus.EpbsGoldilocks.Test.Adv2.G3Sampling

end
