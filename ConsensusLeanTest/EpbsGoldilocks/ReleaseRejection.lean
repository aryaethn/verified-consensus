module
public import ConsensusLeanTest.EpbsGoldilocks.ViewRejection

@[expose] public section

/-! # Rejections of the waiting builder's release count

Kind (r), rejection tests (CONTRIBUTING "Statements"), of the release and payment counts
`releaseCount N = ⌈3N/5⌉` and `paymentCount N = ⌈4N/5⌉` (`Settlement`; `spec.tex` §Builder and
payment), on the Spec's pure functions with concrete counts. A C1 committee of `N = 100` has
`R = 60` and `Q = 80` (`counts_at_100`).

* `no_release_41_59` (B1a): 41 exact signatures on `B` against 59 on its parent do not reach
  `R`, although they exceed a 40% release threshold, and `B` has no beacon majority.
* `no_release_tie_45_45_10`, `no_release_46_44_10` (B2): an equivocating proposer splits the
  honest committee between two roots, and 10 faulty keys sign both. Neither root reaches `R`
  (55 and 55; 56 and 54, all below 60).
* `empty_without_fast_hop`: all 100 C1 keys sign the external `B`, so the builder's release
  count and the payment count are both met. Without the fast hop the PTC sees no YES (0 of 16
  participants), every node takes EMPTY at the next slot, and a canonical carrier with the
  100 signatures charges the builder on EMPTY. This is why G1 assumes `FastHop`.
* `counts_fail_at_fifth`: at `5f = N` (`N = 5`, `f = 1`, `R = 3`) the head margin `2R > N + f`
  fails (6 is not greater than 6), and two sibling roots both reach `R` with one double signer.
* `two_roots_reach_release_growing_faults` (decision 8): `N = 10`, `R = 6`. One key is faulty
  when the C1 vote is counted at `Δ` (`5 · 1 < 10`) and a second, which voted honestly for the
  first root at `Δ`, is corrupted before the cutoff `T` and signs the other root. Both roots
  reach `R`. So under the fault bound counted at `Δ` the R-qualified root need not be unique,
  which is why decision 8 drops G1's uniqueness claim and lets B be the first R-qualified root
  the builder signs for. Two roots reaching `R` need `f ≥ 2 = N/5` by the cutoff. -/

namespace Consensus.EpbsGoldilocks.Test

open Finset

/-- The counts for a committee of 100 seats. -/
theorem counts_at_100 : releaseCount 100 = 60 ∧ paymentCount 100 = 80 := by decide

/-- B1a. 41 exact signatures on `B` (root 1) and 59 on its parent (root 0). -/
theorem no_release_41_59 :
    let B := beacon 100 1 1 0 1 7 (parent := some 0)
    let votes := castDecl 1 fun i : Fin 100 =>
      if i.val < 41 then {(⟨1, .pending⟩ : Node)} else {⟨0, .pending⟩}
    (exactSigners B univ (fun _ => True) votes.held).card = 41 ∧
      ¬ releaseSignal B univ (fun _ => True) votes.held ∧
      2 * 100 < 5 * 41 ∧ ¬ 100 < 2 * 41 := by
  intro B votes
  have h : (exactSigners B univ (fun _ => True) votes.held).card = 41 := by
    simp only [votes]
    rw [exactSigners_castDecl B 1 rfl]
    decide
  refine ⟨h, ?_, by decide, by decide⟩
  rintro ⟨-, hr⟩
  rw [h] at hr
  exact absurd hr (by decide)

/-- B2. Two roots of slot 1 (roots 1 and 2): 45 honest keys sign each, and the last 10 keys
sign both. -/
theorem no_release_tie_45_45_10 :
    let B := beacon 100 1 1 0 1 7
    let B' := beacon 100 2 1 0 1 7
    let votes := castDecl 1 fun i : Fin 100 =>
      if i.val < 45 then {(⟨1, .pending⟩ : Node)}
      else if i.val < 90 then {⟨2, .pending⟩} else {⟨1, .pending⟩, ⟨2, .pending⟩}
    (exactSigners B univ (fun _ => True) votes.held).card = 55 ∧
      (exactSigners B' univ (fun _ => True) votes.held).card = 55 ∧
      ¬ releaseSignal B univ (fun _ => True) votes.held ∧
      ¬ releaseSignal B' univ (fun _ => True) votes.held := by
  intro B B' votes
  have h : (exactSigners B univ (fun _ => True) votes.held).card = 55 := by
    simp only [votes]
    rw [exactSigners_castDecl B 1 rfl]
    decide
  have h' : (exactSigners B' univ (fun _ => True) votes.held).card = 55 := by
    simp only [votes]
    rw [exactSigners_castDecl B' 1 rfl]
    decide
  refine ⟨h, h', ?_, ?_⟩
  · rintro ⟨-, hr⟩
    rw [h] at hr
    exact absurd hr (by decide)
  · rintro ⟨-, hr⟩
    rw [h'] at hr
    exact absurd hr (by decide)

/-- B2, asymmetric. 46 honest keys sign root 1, 44 sign root 2, and the last 10 sign both. -/
theorem no_release_46_44_10 :
    let B := beacon 100 1 1 0 1 7
    let B' := beacon 100 2 1 0 1 7
    let votes := castDecl 1 fun i : Fin 100 =>
      if i.val < 46 then {(⟨1, .pending⟩ : Node)}
      else if i.val < 90 then {⟨2, .pending⟩} else {⟨1, .pending⟩, ⟨2, .pending⟩}
    (exactSigners B univ (fun _ => True) votes.held).card = 56 ∧
      (exactSigners B' univ (fun _ => True) votes.held).card = 54 ∧
      ¬ releaseSignal B univ (fun _ => True) votes.held ∧
      ¬ releaseSignal B' univ (fun _ => True) votes.held := by
  intro B B' votes
  have h : (exactSigners B univ (fun _ => True) votes.held).card = 56 := by
    simp only [votes]
    rw [exactSigners_castDecl B 1 rfl]
    decide
  have h' : (exactSigners B' univ (fun _ => True) votes.held).card = 54 := by
    simp only [votes]
    rw [exactSigners_castDecl B' 1 rfl]
    decide
  refine ⟨h, h', ?_, ?_⟩
  · rintro ⟨-, hr⟩
    rw [h] at hr
    exact absurd hr (by decide)
  · rintro ⟨-, hr⟩
    rw [h'] at hr
    exact absurd hr (by decide)

/-- External `B` (root 1, slot 1, proposer 0, builder 1, bid value 5) with all 100 C1 keys
signing it and 16 PTC keys voting NO on it. The release and payment counts are met, every node
takes EMPTY at slot 2, and the slot-2 carrier `C` (root 2) with the 100 signatures as payment
evidence charges the builder once on the canonical chain `(B, EMPTY), (C, PENDING)`. -/
theorem empty_without_fast_hop (Φ : Frame 100) (anchor : Node) (heads : Declaration 100 Node)
    (viable : Node → Prop) (signed : Envelope 100 → Prop) (digest : Nat → Nat)
    (hEmpty : viable ⟨1, .empty⟩)
    (opening : Fin 100 → Int) :
    let B := beacon 100 1 1 0 1 7 (value := 5)
    let C := beacon 100 2 2 0 0 0 (parent := some 1)
    let votes := castDecl 1 fun _ : Fin 100 => {(⟨1, .pending⟩ : Node)}
    let pool := ((List.finRange 100).take 16).map fun i => (⟨i, 1, ⟨1, 7, false⟩⟩, 0)
    let ptc := ptcCount pool 1 ⟨1, 7, true⟩ 1 false false
    let evidence := fun root => if root = 2 then [(⟨1, votes.held⟩ : PaymentEvidence 100)] else []
    let L := ledgerFold opening signed digest (fun _ => univ) (fun _ => True) evidence
      [(B, .empty), (C, .pending)]
    releaseSignal B univ (fun _ => True) votes.held ∧
      paymentCount 100 ≤ (exactSigners B univ (fun _ => True) votes.held).card ∧
      chooseStatus Φ anchor 2 B heads ptc viable signed digest ⟨∅, ∅⟩ = .empty ∧
      L.spent = {B.acPayload.bid} ∧ L.balance 1 = opening 1 - 5 ∧
      L.balance 0 = opening 0 + 5 := by
  intro B C votes pool ptc evidence L
  have hcount : (exactSigners B univ (fun _ => True) votes.held).card = 100 := by
    simp only [votes]
    rw [exactSigners_castDecl B 1 rfl]
    decide
  have hnosplit : ¬ directMajority B ptc := by
    simp only [directMajority, PtcCount.score, B, beacon, ptc, pool]
    decide
  have hslot : B.slot = 1 := rfl
  have he : viable ⟨B.root, .empty⟩ := hEmpty
  have hpay : B.slot < C.slot ∧ C.slot ≤ B.slot + 2 ∧ (univ : Finset (Fin 100)).Nonempty ∧
      ∃ e ∈ evidence C.root, e.root = B.root ∧
        paymentCount (univ : Finset (Fin 100)).card ≤
          (exactSigners B univ (fun _ => True) e.votes).card := by
    refine ⟨by decide, by decide, univ_nonempty, ⟨1, votes.held⟩, by simp [evidence, C, beacon],
      rfl, ?_⟩
    rw [hcount]
    decide
  have hL : L = Ledger.pay ⟨opening, ∅, [B]⟩ B := by
    simp only [L, ledgerFold, List.foldl, hpay]
    rfl
  refine ⟨⟨univ_nonempty, by rw [hcount]; decide⟩, by rw [hcount]; decide,
    by simp [chooseStatus, hslot, hnosplit, he, Declaration.score], ?_⟩
  rw [hL]
  simp [Ledger.pay, B, beacon]

/-- At `5f = N` with `N = 5` and `f = 1`: `R = 3`, `Q = 4`, and `2R > N + f` fails. Two sibling
roots of slot 1 both reach `R` when key 2 signs both. -/
theorem counts_fail_at_fifth :
    let B := beacon 5 1 1 0 1 7
    let B' := beacon 5 2 1 0 1 7
    let votes := castDecl 1 fun i : Fin 5 =>
      if i.val < 2 then {(⟨1, .pending⟩ : Node)}
      else if i.val = 2 then {⟨1, .pending⟩, ⟨2, .pending⟩} else {⟨2, .pending⟩}
    releaseCount 5 = 3 ∧ paymentCount 5 = 4 ∧ ¬ 5 + 1 < 2 * releaseCount 5 ∧
      releaseSignal B univ (fun _ => True) votes.held ∧
      releaseSignal B' univ (fun _ => True) votes.held := by
  intro B B' votes
  refine ⟨by decide, by decide, by decide, ⟨univ_nonempty, ?_⟩, ⟨univ_nonempty, ?_⟩⟩
  · simp only [votes]
    rw [exactSigners_castDecl B 1 rfl]
    decide
  · simp only [votes]
    rw [exactSigners_castDecl B' 1 rfl]
    decide

/-- Decision 8. Ten C1 keys, `R = 6`. Keys 0–3 sign root 1 and keys 4–7 root 2. Key 8 is faulty
when C1 is counted at `Δ` and signs both. Key 9 signs root 1 honestly at `Δ`, is corrupted before
the cutoff and then signs root 2. Both roots reach `R`; the fault count at `Δ` satisfies
`5f < N`, and every key that signed both roots is faulty by the cutoff, where `5f < N` fails. -/
theorem two_roots_reach_release_growing_faults :
    let B := beacon 10 1 1 0 1 7
    let B' := beacon 10 2 1 0 1 7
    let votes := castDecl 1 fun i : Fin 10 =>
      if i.val < 4 then {(⟨1, .pending⟩ : Node)}
      else if i.val < 8 then {⟨2, .pending⟩} else {⟨1, .pending⟩, ⟨2, .pending⟩}
    let faultyAtΔ : Finset (Fin 10) := {8}
    let faultyByCutoff : Finset (Fin 10) := {8, 9}
    releaseCount 10 = 6 ∧ 5 * faultyAtΔ.card < 10 ∧
      releaseSignal B univ (fun _ => True) votes.held ∧
      releaseSignal B' univ (fun _ => True) votes.held ∧
      (∀ i, i ∈ exactSigners B univ (fun _ => True) votes.held →
        i ∈ exactSigners B' univ (fun _ => True) votes.held → i ∈ faultyByCutoff) ∧
      ¬ 5 * faultyByCutoff.card < 10 := by
  intro B B' votes faultyAtΔ faultyByCutoff
  refine ⟨by decide, by decide, ⟨univ_nonempty, ?_⟩, ⟨univ_nonempty, ?_⟩, ?_, by decide⟩
  · simp only [votes]
    rw [exactSigners_castDecl B 1 rfl]
    decide
  · simp only [votes]
    rw [exactSigners_castDecl B' 1 rfl]
    decide
  · simp only [votes]
    rw [exactSigners_castDecl B 1 rfl, exactSigners_castDecl B' 1 rfl]
    decide

end Consensus.EpbsGoldilocks.Test

end
