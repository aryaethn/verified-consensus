module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.ForkChoice

@[expose] public section

/-! # X4 (i): the fresh status split cannot orphan an honest proposal

A next-slot split of the parent `P` is decided by the PTC count alone: the slot-`(s−1)` HEAD votes
name `(P, PENDING)` (a same-slot status target is unresolved), so `e = f = 0` in `chooseStatus`.
The honest slot-`s` proposer counts its whole PTC batch (`proposer = true`); a voter counts relative
to the unique proposal's binding (`fullBound`). The voter follows the proposer's split whenever

* `Covers`: the voter holds each ballot of the proposer's batch, or already two signatures
  of that seat. The proposal carries the proposer's signed `seen` objects as parts, so a voter
  that admits it holds them; the pool cap of two keeps a pair.
* `Backs`: each ballot the voter held before the freeze reached the proposer, or the proposer holds
  two signatures of that seat. Honest relay delivers a ballot received before `ts s − Δ` by
  `ts s − 2`.

`voter_follows_full`: a proposer YES majority gives the binding-relative voter (`fullBound`) a YES
majority. `voter_follows_empty`: no proposer majority gives the voter (not `fullBound`) none.

`binding_blind_voter_orphans` is the control: the same pools, counted by a voter that ignores the
binding (the not-`fullBound` rule), lose the majority, so that voter takes EMPTY while the proposal
binds FULL, and the proposal is orphaned. Two faulty seats sent YES to the proposer and NO to the
voter after the freeze.

`fullBound` needs the unique slot-`s` proposal; the proposer's key is honest through `ts s + Δ`
(recurrence hold 1), so no second slot-`s` proposal is received before the voter's deadline. With
hold 0 it could be, and the voter would fall back to the binding-blind rule. -/

namespace Consensus.EpbsGoldilocks.Test.G4aRejection.StatusSplit

variable {n : Nat}

/-- Two distinct signatures of one seat in one slot. -/
def Pair (pool : PtcPool n) (slot : Nat) (k : Fin n) : Prop :=
  ∃ a ∈ pool, ∃ b ∈ pool, a.1 ≠ b.1 ∧ a.1.slot = slot ∧ b.1.slot = slot ∧
    a.1.signer = k ∧ b.1.signer = k

def Covers (pp pv : PtcPool n) (slot : Nat) : Prop :=
  ∀ e ∈ pp, e.1.slot = slot → (∃ τ, (e.1, τ) ∈ pv) ∨ Pair pv slot e.1.signer

def Backs (pv pp : PtcPool n) (slot : Nat) (cut : Time) : Prop :=
  ∀ e ∈ pv, e.2 < cut → e.1.slot = slot → (∃ τ, (e.1, τ) ∈ pp) ∨ Pair pp slot e.1.signer

theorem length_of_ne {α : Type} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (h : a ≠ b) :
    1 < l.length := by
  match l, ha, hb with
  | [x], ha, hb => simp at ha hb; exact absurd (ha.trans hb.symm) h
  | _ :: _ :: _, _, _ => simp

/-- A pair is the voter's `pair` bit. -/
theorem pair_bit {pool : PtcPool n} {slot : Nat} {k : Fin n} (h : Pair pool slot k) :
    ((pool.filter fun e => e.1.slot == slot && e.1.signer == k).map Prod.fst).eraseDups.length
      > 1 := by
  obtain ⟨a, ha, b, hb, hab, has, hbs, hak, hbk⟩ := h
  refine length_of_ne (a := a.1) (b := b.1) ?_ ?_ hab <;>
    simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  · exact ⟨a, ⟨ha, has, hak⟩, rfl⟩
  · exact ⟨b, ⟨hb, hbs, hbk⟩, rfl⟩

/-- Two distinct signatures of one seat name different samples, so one of them is not `yes`. -/
theorem pair_no {pool : PtcPool n} {slot : Nat} {k : Fin n} (yes : Sample) (h : Pair pool slot k) :
    ∃ e ∈ pool, e.1.slot = slot ∧ e.1.signer = k ∧ e.1.target ≠ yes := by
  obtain ⟨⟨⟨ai, as, at_⟩, _⟩, ha, ⟨⟨bi, bs, bt⟩, _⟩, hb, hab, has, hbs, hak, hbk⟩ := h
  simp only at has hbs hak hbk
  subst has hbs hak hbk
  by_cases hy : at_ = yes
  · refine ⟨_, hb, rfl, rfl, fun hb' => hab ?_⟩
    simp_all
  · exact ⟨_, ha, rfl, rfl, hy⟩

variable {pp pv : PtcPool n} {slot : Nat} {yes : Sample} {cut : Time}

/-- Some held ballot of seat `k` in the slot satisfies `p`. -/
def Has (pool : PtcPool n) (slot : Nat) (k : Fin n) (p : Ballot n Sample → Prop) : Prop :=
  ∃ e ∈ pool, e.1.slot = slot ∧ e.1.signer = k ∧ p e.1

/-- The seat's own ballots, as in `ptcSeat`. -/
theorem any_own (pool : PtcPool n) (k : Fin n) (p : Ballot n Sample × Time → Bool) :
    (pool.filter fun e => e.1.slot == slot && e.1.signer == k).any p = true ↔
      ∃ e ∈ pool, e.1.slot = slot ∧ e.1.signer = k ∧ p e = true := by
  simp [List.any_eq_true, and_assoc]

theorem seat_prop (pool : PtcPool n) (k : Fin n) (fb : Bool) :
    ptcSeat pool slot yes k cut true fb =
      if (pool.filter fun e => e.1.slot == slot && e.1.signer == k).isEmpty then none else
        some ((pool.filter fun e => e.1.slot == slot && e.1.signer == k).any
          (fun e => e.1.target == yes) &&
          !(pool.filter fun e => e.1.slot == slot && e.1.signer == k).any
            (fun e => e.1.target != yes)) := rfl

theorem prop_true {pool : PtcPool n} {k : Fin n} {fb : Bool}
    (h : ptcSeat pool slot yes k cut true fb = some true) :
    Has pool slot k (·.target = yes) ∧ ¬Has pool slot k (·.target ≠ yes) := by
  rw [seat_prop] at h
  split_ifs at h
  simp only [Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨?_, fun ⟨e, he, h1, h2, h3⟩ => ?_⟩
  · obtain ⟨e, he, h1, h2, h3⟩ := (any_own pool k _).1 h.1
    exact ⟨e, he, h1, h2, by simpa using h3⟩
  · have := (any_own pool k (fun e => e.1.target != yes)).2 ⟨e, he, h1, h2, by simpa using h3⟩
    simp_all

theorem own_ne {pool : PtcPool n} {k : Fin n}
    (h₀ : ¬(pool.filter fun e => e.1.slot == slot && e.1.signer == k).isEmpty = true) :
    ∃ e ∈ pool, e.1.slot = slot ∧ e.1.signer = k := by
  simpa using h₀

theorem prop_false {pool : PtcPool n} {k : Fin n} {fb : Bool}
    (h : ptcSeat pool slot yes k cut true fb = some false) : Has pool slot k (·.target ≠ yes) := by
  rw [seat_prop] at h
  split_ifs at h with h₀
  simp only [Option.some.injEq, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
  rcases h with h | h
  · obtain ⟨e, he, h1, h2⟩ := own_ne h₀
    refine ⟨e, he, h1, h2, fun hy => ?_⟩
    have := (any_own pool k (fun e => e.1.target == yes)).2 ⟨e, he, h1, h2, by simpa using hy⟩
    simp_all
  · obtain ⟨e, he, h1, h2, h3⟩ := (any_own pool k _).1 h
    exact ⟨e, he, h1, h2, by simpa using h3⟩

theorem own_of_has {pool : PtcPool n} {k : Fin n} {p : Ballot n Sample → Prop}
    (h : Has pool slot k p) :
    ¬(pool.filter fun e => e.1.slot == slot && e.1.signer == k).isEmpty = true := by
  obtain ⟨e, he, h1, h2, -⟩ := h
  simp only [List.isEmpty_iff, List.filter_eq_nil_iff, not_forall]
  exact ⟨e, he, by simp [h1, h2]⟩

theorem prop_false_of {pool : PtcPool n} {k : Fin n} (fb : Bool)
    (h : Has pool slot k (·.target ≠ yes)) : ptcSeat pool slot yes k cut true fb = some false := by
  rw [seat_prop]
  simp only [own_of_has h]
  obtain ⟨e, he, h1, h2, h3⟩ := h
  have := (any_own pool k (fun e => e.1.target != yes)).2 ⟨e, he, h1, h2, by simpa using h3⟩
  simp [this]

theorem prop_true_of {pool : PtcPool n} {k : Fin n} (fb : Bool)
    (hy : Has pool slot k (·.target = yes)) (hn : ¬Has pool slot k (·.target ≠ yes)) :
    ptcSeat pool slot yes k cut true fb = some true := by
  rw [seat_prop]
  simp only [own_of_has hy]
  obtain ⟨e, he, h1, h2, h3⟩ := hy
  have h₁ := (any_own pool k (fun e => e.1.target == yes)).2 ⟨e, he, h1, h2, by simpa using h3⟩
  have h₂ : (pool.filter fun e => e.1.slot == slot && e.1.signer == k).any
      (fun e => e.1.target != yes) = false := by
    rw [Bool.eq_false_iff]
    intro hx
    obtain ⟨x, hx, x1, x2, x3⟩ := (any_own pool k _).1 hx
    exact hn ⟨x, hx, x1, x2, by simpa using x3⟩
  simp [h₁, h₂]

theorem seat_voter (pool : PtcPool n) (k : Fin n) (fb : Bool) :
    ptcSeat pool slot yes k cut false fb =
      let own := pool.filter fun e => e.1.slot == slot && e.1.signer == k
      let liveYes := own.any fun e => e.1.target == yes
      let liveNo := own.any fun e => e.1.target != yes
      let pair := (own.map Prod.fst).eraseDups.length > 1
      if fb then
        if liveYes ∨ pair then some true else if own.any (·.2 < cut) then some false else none
      else if liveNo ∨ pair then some false else if own.any (·.2 < cut) then some true else none :=
  rfl

theorem full_yes (hc : Covers pp pv slot) (k : Fin n) (fb : Bool)
    (h : ptcSeat pp slot yes k cut true fb = some true) :
    ptcSeat pv slot yes k cut false true = some true := by
  obtain ⟨⟨e, he, hs, hk, hy⟩, -⟩ := prop_true h
  have hcond : ((pv.filter fun e => e.1.slot == slot && e.1.signer == k).any
      fun e => e.1.target == yes) = true ∨
      ((pv.filter fun e => e.1.slot == slot && e.1.signer == k).map Prod.fst).eraseDups.length
        > 1 := by
    rcases hc e he hs with ⟨τ, hτ⟩ | hp
    · exact Or.inl ((any_own pv k _).2 ⟨(e.1, τ), hτ, hs, hk, by simpa using hy⟩)
    · exact Or.inr (pair_bit (hk ▸ hp))
  rw [seat_voter]
  simp only [hcond, ↓reduceIte]

/-- A voter seat that is not YES and holds no pair has no YES and no pair. -/
theorem full_no (hc : Covers pp pv slot) (hb : Backs pv pp slot cut) (k : Fin n) (fb : Bool)
    (h : ptcSeat pv slot yes k cut false true = some false) :
    ptcSeat pp slot yes k cut true fb = some false := by
  rw [seat_voter] at h
  simp only [ite_true] at h
  split_ifs at h with h₁ h₂ <;> try simp at h
  obtain ⟨hY, hP⟩ := not_or.1 h₁
  obtain ⟨e, he, hs, hk, hc'⟩ := (any_own pv k _).1 h₂
  apply prop_false_of
  rcases hb e he (by simpa using hc') hs with ⟨τ, hτ⟩ | hp
  · refine ⟨(e.1, τ), hτ, hs, hk, fun hy => ?_⟩
    -- the proposer's YES ballot reached the voter, or the voter holds a pair
    rcases hc _ hτ hs with ⟨τ', hτ'⟩ | hp
    · exact hY ((any_own pv k _).2 ⟨(e.1, τ'), hτ', hs, hk, by simpa using hy⟩)
    · exact hP (pair_bit (hk ▸ hp))
  · exact hk ▸ pair_no yes hp

theorem empty_yes (hc : Covers pp pv slot) (hb : Backs pv pp slot cut) (k : Fin n) (fb : Bool)
    (h : ptcSeat pv slot yes k cut false false = some true) :
    ptcSeat pp slot yes k cut true fb = some true := by
  rw [seat_voter] at h
  simp only [Bool.false_eq_true, ite_false] at h
  split_ifs at h with h₁ h₂ <;> try simp at h
  obtain ⟨hN, hP⟩ := not_or.1 h₁
  obtain ⟨e, he, hs, hk, hc'⟩ := (any_own pv k _).1 h₂
  have hNv : ¬Has pv slot k (·.target ≠ yes) := fun ⟨x, hx, h1, h2, h3⟩ =>
    hN ((any_own pv k _).2 ⟨x, hx, h1, h2, by simpa using h3⟩)
  have hPv : ¬Pair pv slot k := fun hp => hP (pair_bit hp)
  -- Every ballot of the proposer's batch for this seat reached the voter, so it is `yes`.
  have hNp : ¬Has pp slot k (·.target ≠ yes) := by
    rintro ⟨x, hx, h1, h2, h3⟩
    rcases hc x hx h1 with ⟨τ, hτ⟩ | hp
    · exact hNv ⟨(x.1, τ), hτ, h1, h2, h3⟩
    · exact hPv (h2 ▸ hp)
  apply prop_true_of fb _ hNp
  rcases hb e he (by simpa using hc') hs with ⟨τ, hτ⟩ | hp
  · exact ⟨(e.1, τ), hτ, hs, hk, by_contra fun hy => hNv ⟨e, he, hs, hk, hy⟩⟩
  · exact absurd (hk ▸ pair_no yes hp) hNp

theorem empty_no (hc : Covers pp pv slot) (k : Fin n) (fb : Bool)
    (h : ptcSeat pp slot yes k cut true fb = some false) :
    ptcSeat pv slot yes k cut false false = some false := by
  obtain ⟨e, he, hs, hk, hy⟩ := prop_false h
  have hcond : ((pv.filter fun e => e.1.slot == slot && e.1.signer == k).any
      fun e => e.1.target != yes) = true ∨
      ((pv.filter fun e => e.1.slot == slot && e.1.signer == k).map Prod.fst).eraseDups.length
        > 1 := by
    rcases hc e he hs with ⟨τ, hτ⟩ | hp
    · exact Or.inl ((any_own pv k _).2 ⟨(e.1, τ), hτ, hs, hk, by simpa using hy⟩)
    · exact Or.inr (pair_bit (hk ▸ hp))
  rw [seat_voter]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]

/-- Participants split into YES and NO seats. -/
theorem participants_card (pool : PtcPool n) (target : Sample) (p fb : Bool) :
    (ptcCount pool slot target cut p fb).participants.card =
      (Finset.univ.filter fun k => ptcSeat pool slot target k cut p fb = some true).card +
      (Finset.univ.filter fun k => ptcSeat pool slot target k cut p fb = some false).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h₁ h₂ => by simp_all)]
  congr 1
  ext k
  simp only [ptcCount, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rcases ptcSeat pool slot target k cut p fb with _ | _ | _ <;> simp

/-- **The FULL side.** A proposer majority for `yes` is a binding-relative voter majority. -/
theorem voter_follows_full (hc : Covers pp pv slot) (hb : Backs pv pp slot cut) (fb : Bool)
    (h : (ptcCount pp slot yes cut true fb).participants.card <
      2 * (ptcCount pp slot yes cut true fb).yes) :
    (ptcCount pv slot yes cut false true).participants.card <
      2 * (ptcCount pv slot yes cut false true).yes := by
  rw [participants_card] at h ⊢
  simp only [ptcCount] at h ⊢
  have hY : (Finset.univ.filter fun k => ptcSeat pp slot yes k cut true fb = some true).card ≤
      (Finset.univ.filter fun k => ptcSeat pv slot yes k cut false true = some true).card :=
    Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact full_yes hc k fb hk
  have hN : (Finset.univ.filter fun k => ptcSeat pv slot yes k cut false true = some false).card ≤
      (Finset.univ.filter fun k => ptcSeat pp slot yes k cut true fb = some false).card :=
    Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact full_no hc hb k fb hk
  omega

/-- **The EMPTY side.** Without a proposer majority the voter not bound FULL has none. -/
theorem voter_follows_empty (hc : Covers pp pv slot) (hb : Backs pv pp slot cut) (fb : Bool)
    (h : ¬(ptcCount pp slot yes cut true fb).participants.card <
      2 * (ptcCount pp slot yes cut true fb).yes) :
    ¬(ptcCount pv slot yes cut false false).participants.card <
      2 * (ptcCount pv slot yes cut false false).yes := by
  rw [participants_card] at h ⊢
  simp only [ptcCount] at h ⊢
  have hY : (Finset.univ.filter fun k => ptcSeat pv slot yes k cut false false = some true).card ≤
      (Finset.univ.filter fun k => ptcSeat pp slot yes k cut true fb = some true).card :=
    Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact empty_yes hc hb k fb hk
  have hN : (Finset.univ.filter fun k => ptcSeat pp slot yes k cut true fb = some false).card ≤
      (Finset.univ.filter fun k => ptcSeat pv slot yes k cut false false = some false).card :=
    Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact empty_no hc k fb hk
  omega

/-- `directMajority` on a split count is the participant majority of its YES seats. -/
theorem directMajority_iff (B : Beacon n) (pool : PtcPool n) (p fb : Bool) :
    directMajority B (ptcCount pool slot ⟨B.root, B.acPayload.bid.digest, true⟩ cut p fb) ↔
      (ptcCount pool slot ⟨B.root, B.acPayload.bid.digest, true⟩ cut p fb).participants.card <
        2 * (ptcCount pool slot ⟨B.root, B.acPayload.bid.digest, true⟩ cut p fb).yes := by
  simp [directMajority, PtcCount.score, ptcCount]

/-! ## Control: a binding-blind voter orphans the proposal

Three PTC seats, all faulty, slot 9, freeze `10`. The proposer's batch: seats 0 and 1 YES, seat 2
NO, all before the freeze. The voter also holds NO ballots of seats 0 and 1, received after the
freeze (sent to the voter only). -/

def yesS : Sample := ⟨1, 7, true⟩
def noS : Sample := ⟨1, 7, false⟩

def batch : PtcPool 3 := [(⟨0, 9, yesS⟩, 5), (⟨1, 9, yesS⟩, 5), (⟨2, 9, noS⟩, 5)]
def voterPool : PtcPool 3 := batch ++ [(⟨0, 9, noS⟩, 20), (⟨1, 9, noS⟩, 20)]

theorem control_covers : Covers batch voterPool 9 := by
  intro e he _
  exact Or.inl ⟨e.2, List.mem_append_left _ he⟩

theorem control_backs : Backs voterPool batch 9 10 := by
  intro e he hcut _
  simp only [voterPool, batch, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (rfl | rfl | rfl) | rfl | rfl <;>
    first | exact absurd hcut (by decide) | exact Or.inl ⟨5, by simp [batch]⟩

/-- The proposer sees a strict YES majority (2 of 3) and binds FULL. -/
theorem proposer_majority :
    (ptcCount batch 9 yesS 10 true true).participants.card <
      2 * (ptcCount batch 9 yesS 10 true true).yes := by decide

/-- The binding-relative voter follows: both pairs count YES. -/
theorem voter_majority :
    (ptcCount voterPool 9 yesS 10 false true).participants.card <
      2 * (ptcCount voterPool 9 yesS 10 false true).yes := by decide

/-- **The control.** Counted blind to the binding, the same pool has no YES seat at all, so the
voter's split takes EMPTY and the FULL-binding honest proposal is not its child. -/
theorem binding_blind_voter_orphans :
    (ptcCount voterPool 9 yesS 10 false false).yes = 0 ∧
      ¬(ptcCount voterPool 9 yesS 10 false false).participants.card <
        2 * (ptcCount voterPool 9 yesS 10 false false).yes := by decide

end Consensus.EpbsGoldilocks.Test.G4aRejection.StatusSplit

end
