module
public import ConsensusLeanTest.EpbsGoldilocks.ViewRejection

@[expose] public section

/-! # Rejections of the best-effort settlement

Kind (r), rejection tests (CONTRIBUTING "Statements"), of the ledger fold `ledgerFold` and the
counts `R = releaseCount 100 = 60`, `Q = paymentCount 100 = 80` (`Settlement`; `spec.tex`
§Builder and payment), on the Spec's pure functions with concrete counts. External `B` has root 1,
slot 1, proposer 0, builder 1 and bid value 5; the carrier `C` has root 2 and slot 2. Each EMPTY
claim is evaluated on the canonical chain `(B, EMPTY), (C, PENDING)`.

* `late_disclosure_exceeds_fifth` (R9, recomputed): the builder holds 59 exact signatures at the
  cutoff and does not release. 21 faulty keys disclose their signatures on `B` afterwards, so a
  carrier holds 80 = Q and the withholding builder is charged on EMPTY. 21 faults exceed `N/5`;
  at 20 faults the bound `R - 1 + f < Q` still holds (79 < 80). The trace in the plan's source
  (`N = 100`, `f = 24`, `R = 63`, `Q = 76`) does not match the Spec's counts, so it is restated at
  the Spec's `R = 60`, `Q = 80`, where the first failing count is `f = 21`.
* `no_erasure_reaches_q` (O4): 59 honest and 19 faulty keys sign `B` (5 · 19 < 100), 22 honest keys
  sign the parent. Two of those 22 are corrupted after `Δ` and sign `B` with their slot keys, which
  were not erased: the carrier reaches 80 = Q and charges the builder, who never reached `R`.
  Without the two late signatures the count is 78 < Q. This is why G2 assumes `HeadKeysErased`.
* `gst_only_payment_fails` (B12, recomputed): an honest proposer's `B` gets 79 signatures because
  21 stale-locked honest keys vote on a conflicting branch. A builder that reached `R` withholds,
  `B` is canonical EMPTY, and 79 < Q signatures pay the proposer nothing. Under `Q = 80` a stale
  fraction above 1/5 (21 of 100) already breaks G3, which is why G3 assumes the healed start H.
* `full_pays_second_root_of_bid` (B17, restated): two roots of slot 1 name the same bid, and the
  first is retained first. The canonical `(B₂, FULL)` with an exact signed envelope pays the bid.
  Decision 8 removed the reader-local first-root reservation from the ledger, so the old B17
  rejection (an observer's first-seen root blocks payment for another root) no longer applies;
  the eager builder's own first-root reservation only limits its release. -/

namespace Consensus.EpbsGoldilocks.Test

open Finset

/-- The external beacon of the settlement traces. -/
abbrev Bx : Beacon 100 := beacon 100 1 1 0 1 7 (parent := some 0) (value := 5)

/-- The slot-2 carrier of payment evidence. -/
abbrev Cx : Beacon 100 := beacon 100 2 2 0 0 0 (parent := some 1)

/-- Payment evidence for `Bx` carried by `Cx`. -/
def carried (votes : Finset (HeadVote 100)) : Nat → List (PaymentEvidence 100) :=
  fun root => if root = 2 then [⟨1, votes⟩] else []

/-- The EMPTY claim of `Bx` on the canonical chain `(Bx, EMPTY), (Cx, PENDING)` pays exactly
when the carried votes reach `Q`. -/
theorem fold_empty_claim (opening : Fin 100 → Int) (signed : Envelope 100 → Prop)
    (digest : Nat → Nat) (votes : Finset (HeadVote 100)) :
    ledgerFold opening signed digest (fun _ => univ) (fun _ => True) (carried votes)
        [(Bx, .empty), (Cx, .pending)] =
      if 80 ≤ (exactSigners Bx univ (fun _ => True) votes).card then
        Ledger.pay ⟨opening, ∅, [Bx]⟩ Bx
      else ⟨opening, ∅, [Bx]⟩ := by
  have hc : ∀ e ∈ carried votes Cx.root, e = ⟨1, votes⟩ := by simp [carried, Cx, beacon]
  by_cases h : 80 ≤ (exactSigners Bx univ (fun _ => True) votes).card
  · have hpay : Bx.slot < Cx.slot ∧ Cx.slot ≤ Bx.slot + 2 ∧ (univ : Finset (Fin 100)).Nonempty ∧
        ∃ e ∈ carried votes Cx.root, e.root = Bx.root ∧
          paymentCount (univ : Finset (Fin 100)).card ≤
            (exactSigners Bx univ (fun _ => True) e.votes).card :=
      ⟨by decide, by decide, univ_nonempty, ⟨1, votes⟩, by simp [carried, Cx, beacon], rfl, h⟩
    simp only [ledgerFold, List.foldl, hpay, h]
    rfl
  · have hpay : ¬ (Bx.slot < Cx.slot ∧ Cx.slot ≤ Bx.slot + 2 ∧
        (univ : Finset (Fin 100)).Nonempty ∧ ∃ e ∈ carried votes Cx.root, e.root = Bx.root ∧
          paymentCount (univ : Finset (Fin 100)).card ≤
            (exactSigners Bx univ (fun _ => True) e.votes).card) := by
      rintro ⟨-, -, -, e, he, -, hq⟩
      rw [hc e he] at hq
      exact h hq
    simp only [ledgerFold, List.foldl, hpay, h]

/-- The paid ledger moves the bid value from builder 1 to proposer 0 once. -/
theorem pay_Bx (opening : Fin 100 → Int) :
    (Ledger.pay ⟨opening, ∅, [Bx]⟩ Bx).spent = {Bx.acPayload.bid} ∧
      (Ledger.pay ⟨opening, ∅, [Bx]⟩ Bx).balance 1 = opening 1 - 5 ∧
      (Ledger.pay ⟨opening, ∅, [Bx]⟩ Bx).balance 0 = opening 0 + 5 := by
  simp [Ledger.pay, Bx, beacon]

/-- R9. 59 timely signatures at the cutoff, 21 late faulty disclosures: the builder does not
release and is charged on EMPTY. -/
theorem late_disclosure_exceeds_fifth (opening : Fin 100 → Int) (signed : Envelope 100 → Prop)
    (digest : Nat → Nat) :
    let timely := castDecl 1 fun i : Fin 100 =>
      if i.val < 59 then {(⟨1, .pending⟩ : Node)} else if i.val < 80 then ∅ else {⟨0, .pending⟩}
    let eventual := castDecl 1 fun i : Fin 100 =>
      if i.val < 80 then {(⟨1, .pending⟩ : Node)} else {⟨0, .pending⟩}
    let L := ledgerFold opening signed digest (fun _ => univ) (fun _ => True)
      (carried eventual.held) [(Bx, .empty), (Cx, .pending)]
    ¬ releaseSignal Bx univ (fun _ => True) timely.held ∧
      (exactSigners Bx univ (fun _ => True) eventual.held).card = 80 ∧
      100 < 5 * 21 ∧ releaseCount 100 - 1 + 20 < paymentCount 100 ∧
      L.spent = {Bx.acPayload.bid} ∧ L.balance 1 = opening 1 - 5 := by
  intro timely eventual L
  have ht : (exactSigners Bx univ (fun _ => True) timely.held).card = 59 := by
    simp only [timely]
    rw [exactSigners_castDecl Bx 1 rfl]
    decide
  have he : (exactSigners Bx univ (fun _ => True) eventual.held).card = 80 := by
    simp only [eventual]
    rw [exactSigners_castDecl Bx 1 rfl]
    decide
  have hL : L = Ledger.pay ⟨opening, ∅, [Bx]⟩ Bx := by
    simp only [L, fold_empty_claim, he]
    rfl
  refine ⟨?_, he, by decide, by decide, ?_, ?_⟩
  · rintro ⟨-, hr⟩
    rw [ht] at hr
    exact absurd hr (by decide)
  · rw [hL]
    exact (pay_Bx opening).1
  · rw [hL]
    exact (pay_Bx opening).2.1

/-- O4. 59 honest and 19 faulty keys sign `B`; keys 98 and 99 sign the parent honestly and, once
corrupted after `Δ`, also `B`. The carrier reaches `Q` only through those two late signatures. -/
theorem no_erasure_reaches_q (opening : Fin 100 → Int) (signed : Envelope 100 → Prop)
    (digest : Nat → Nat) :
    let timely := castDecl 1 fun i : Fin 100 =>
      if i.val < 59 then {(⟨1, .pending⟩ : Node)} else if i.val < 78 then ∅ else {⟨0, .pending⟩}
    let erased := castDecl 1 fun i : Fin 100 =>
      if i.val < 78 then {(⟨1, .pending⟩ : Node)} else {⟨0, .pending⟩}
    let unerased := castDecl 1 fun i : Fin 100 =>
      if i.val < 78 then {(⟨1, .pending⟩ : Node)} else if i.val < 98 then {⟨0, .pending⟩}
      else {⟨0, .pending⟩, ⟨1, .pending⟩}
    let faultyAtΔ := (univ : Finset (Fin 100)).filter fun i => 59 ≤ i.val ∧ i.val < 78
    let L := ledgerFold opening signed digest (fun _ => univ) (fun _ => True)
      (carried unerased.held) [(Bx, .empty), (Cx, .pending)]
    5 * faultyAtΔ.card < 100 ∧ ¬ releaseSignal Bx univ (fun _ => True) timely.held ∧
      (exactSigners Bx univ (fun _ => True) erased.held).card = 78 ∧
      (exactSigners Bx univ (fun _ => True) unerased.held).card = 80 ∧
      L.spent = {Bx.acPayload.bid} ∧ L.balance 1 = opening 1 - 5 := by
  intro timely erased unerased faultyAtΔ L
  have ht : (exactSigners Bx univ (fun _ => True) timely.held).card = 59 := by
    simp only [timely]
    rw [exactSigners_castDecl Bx 1 rfl]
    decide
  have he : (exactSigners Bx univ (fun _ => True) erased.held).card = 78 := by
    simp only [erased]
    rw [exactSigners_castDecl Bx 1 rfl]
    decide
  have hu : (exactSigners Bx univ (fun _ => True) unerased.held).card = 80 := by
    simp only [unerased]
    rw [exactSigners_castDecl Bx 1 rfl]
    decide
  have hL : L = Ledger.pay ⟨opening, ∅, [Bx]⟩ Bx := by
    simp only [L, fold_empty_claim, hu]
    rfl
  refine ⟨by decide, ?_, he, hu, ?_, ?_⟩
  · rintro ⟨-, hr⟩
    rw [ht] at hr
    exact absurd hr (by decide)
  · rw [hL]
    exact (pay_Bx opening).1
  · rw [hL]
    exact (pay_Bx opening).2.1

/-- B12. 79 keys sign the honest proposer's `B` and 21 stale-locked keys sign a conflicting root.
The builder reaches `R` but withholds; the canonical EMPTY claim pays nothing. -/
theorem gst_only_payment_fails (opening : Fin 100 → Int) (signed : Envelope 100 → Prop)
    (digest : Nat → Nat) :
    let votes := castDecl 1 fun i : Fin 100 =>
      if i.val < 79 then {(⟨1, .pending⟩ : Node)} else {⟨3, .pending⟩}
    let L := ledgerFold opening signed digest (fun _ => univ) (fun _ => True)
      (carried votes.held) [(Bx, .empty), (Cx, .pending)]
    releaseSignal Bx univ (fun _ => True) votes.held ∧
      (exactSigners Bx univ (fun _ => True) votes.held).card = 79 ∧
      L.spent = ∅ ∧ L.balance 0 = opening 0 := by
  intro votes L
  have hv : (exactSigners Bx univ (fun _ => True) votes.held).card = 79 := by
    simp only [votes]
    rw [exactSigners_castDecl Bx 1 rfl]
    decide
  have hL : L = ⟨opening, ∅, [Bx]⟩ := by
    simp only [L, fold_empty_claim, hv]
    rfl
  refine ⟨⟨univ_nonempty, by rw [hv]; decide⟩, hv, ?_, ?_⟩ <;> rw [hL]

/-- B17, restated under decision 8. Roots 1 and 2 of slot 1 name the same bid. The ledger of the
canonical `(B₂, FULL)` with an exact signed envelope pays the bid; it reads no reservation. -/
theorem full_pays_second_root_of_bid (opening : Fin 100 → Int) (committee : Nat → Finset (Fin 100))
    (verified : HeadVote 100 → Prop) (evidence : Nat → List (PaymentEvidence 100)) :
    let B₁ := beacon 100 1 1 0 1 7 (parent := some 0) (value := 5)
    let B₂ := beacon 100 2 1 0 1 7 (parent := some 0) (value := 5)
    let P : Envelope 100 := ⟨1, 1, 2, 7⟩
    let L := ledgerFold opening (· = P) id committee verified evidence [(B₂, .full)]
    B₁.acPayload.bid = B₂.acPayload.bid ∧ B₁.root ≠ B₂.root ∧
      L.spent = {B₂.acPayload.bid} ∧ L.balance 1 = opening 1 - 5 ∧
      L.balance 0 = opening 0 + 5 := by
  intro B₁ B₂ P L
  have hheld : FullHeld (· = P) id B₂ := ⟨P, rfl, rfl, rfl, rfl, rfl⟩
  have hL : L = Ledger.pay ⟨opening, ∅, []⟩ B₂ := by
    simp only [L, ledgerFold, List.foldl, hheld, ↓reduceIte]
  refine ⟨rfl, by decide, ?_⟩
  rw [hL]
  simp [Ledger.pay, B₂, beacon]

end Consensus.EpbsGoldilocks.Test

end
