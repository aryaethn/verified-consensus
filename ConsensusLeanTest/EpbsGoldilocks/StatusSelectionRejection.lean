module
public import ConsensusLeanTest.EpbsGoldilocks.InheritanceRejection

@[expose] public section

/-! # Rejections behind the status selection and C3

Kind (r), rejection tests (CONTRIBUTING "Statements"), of rule (b′), the slot-`s+1` direct split
and the C3 exclusion (`spec.tex` §Fork choice, §Confirmation), on the Spec's pure functions with
concrete counts, in the one-beacon frame with 100 HEAD voters.

* `ruleB_takes_full_54_against_75_empty` (Q4, also Q9's separating trace): 46 EMPTY-only, 25
  FULL-only and 29 voters signing both. 75 signers actually sign `(B, EMPTY)`, a stock optimistic
  EMPTY record (3/4, with 29 ≤ 50 of the counted signers faulty). Rule (b) checks only FULL's
  majority (54 of 100) and takes FULL against it; `selectsFull` also compares with EMPTY, and
  75 > 54 gives EMPTY. This is the control showing the comparison is needed.
* `direct_split_50_against_75_full` (Q3): a self-build with 50 FULL-only, 25 double signers and
  25 EMPTY-only. 75 signers actually sign `(B, FULL)`, which meets the stock 3/4 optimistic count,
  but the direct split at slot `s+1` reads a separate tied PTC batch (50 YES of 100), so it takes
  EMPTY. C3 makes the status child no confirmation candidate in slot `s`, so no record or lock
  can be written on `(B, FULL)` that the split would then orphan.
* `bPrime_keeps_optimistic_full_50_25_25` (Q9's transfer, positive control): the FULL mirror of
  Q4's record. 50 honest FULL-only, 25 faulty double signers and 25 honest EMPTY-only: 75 actual
  FULL signers with 25 ≤ 50 faulty, and (b′) takes FULL, with margin
  `u_FULL - u_EMPTY = 50 - 25 > 0`. -/

namespace Consensus.EpbsGoldilocks.Test

open Finset

variable {n : Nat}

/-- Rule (b): FULL needs only its own strict majority, without the comparison with EMPTY. -/
def ruleBSelectsFull (Φ : Frame n) (anchor : Node) (V : Declaration n Node) (B : Beacon n)
    (viable : Node → Prop) : Prop :=
  let F : Node := ⟨B.root, .full⟩
  let E : Node := ⟨B.root, .empty⟩
  viable F ∧ (¬viable E ∨ Extends Φ F anchor ∨
    V.participants.card < 2 * V.score (Extends Φ F) true)

/-- In the one-beacon frame, the actual signers of a status node are the keys that cast it. -/
theorem actual_single_castDecl (B : Beacon n) (root : Nat) (hr : root = B.root) (s : Status)
    (hs : s ≠ .pending) (slot : Nat) (targets : Fin n → Finset Node) :
    Confirmation.actual (single B) (castDecl slot targets) ⟨root, s⟩ =
      univ.filter fun i => (⟨root, s⟩ : Node) ∈ targets i := by
  subst hr
  ext i
  simp only [Confirmation.actual, mem_image, mem_filter, mem_castDecl_held,
    extends_status_iff B hs, mem_univ, true_and]
  constructor
  · rintro ⟨v, ⟨⟨-, hv⟩, he, -⟩, rfl⟩
    rw [he] at hv
    exact hv
  · intro h
    exact ⟨⟨i, slot, ⟨B.root, s⟩⟩, ⟨⟨rfl, h⟩, rfl, B, rfl, rfl⟩, rfl⟩

/-- Q4. Rule (b) takes FULL at 54 of 100 against 75 EMPTY signers; (b′) takes EMPTY. -/
theorem ruleB_takes_full_54_against_75_empty (ptc : PtcCount 100)
    (signed : Envelope 100 → Prop) (digest : Nat → Nat) :
    let V := castDecl 2 fun i : Fin 100 =>
      if i.val < 46 then {(⟨1, .empty⟩ : Node)} else if i.val < 71 then {⟨1, .full⟩}
      else {⟨1, .full⟩, ⟨1, .empty⟩}
    (Confirmation.actual (single B1) V ⟨1, .empty⟩).card = 75 ∧
      V.score (Extends (single B1) ⟨1, .full⟩) true = 54 ∧
      V.score (Extends (single B1) ⟨1, .empty⟩) true = 75 ∧
      ruleBSelectsFull (single B1) ⟨1, .pending⟩ V B1 (fun _ => True) ∧
      ForkChoice.olderStatus (single B1) V B1 (fun _ => True) = .empty ∧
      chooseStatus (single B1) ⟨1, .pending⟩ 3 B1 V ptc (fun _ => True) signed digest =
        .empty := by
  intro V
  have h : ForkChoice.olderStatus (single B1) V B1 (fun _ => True) = .empty := by
    simp only [ForkChoice.olderStatus, single_nonviable_parent, extends_full_B1,
      extends_empty_B1, V,
      castDecl_score_dec, castDecl_participants, ↓reduceIte]
    decide
  refine ⟨?_, ?_, ?_, ?_, h, by simp [chooseStatus, h, B1_slot]⟩
  · simp only [V]
    rw [actual_single_castDecl B1 1 rfl .empty (by decide)]
    decide
  · simp only [extends_full_one, V, castDecl_score_dec]
    decide
  · simp only [extends_empty_one, V, castDecl_score_dec]
    decide
  · simp only [ruleBSelectsFull, extends_full_B1, extends_full_B1_iff, V, castDecl_score_dec,
      castDecl_participants]
    decide

/-- The self-build of Q3: root 1, slot 1, proposer and builder 0. -/
abbrev Bs : Beacon 100 := beacon 100 1 1 0 0 7 (parent := some 0)

/-- A PTC YES tiebreak cannot override a current-slot EMPTY score, nor can a negative
tiebreak override a current-slot FULL score. Only the walk declaration changes. -/
theorem selected_score_overrides_tiebreak (a : Node) (p : PtcCount 100)
    (held : Envelope 100 → Prop) (h : FullHeld held id B1) (H : Declaration 100 Node) :
    let pick := fun s => chooseStatus (single B1) a 2 B1 H p (fun _ => True) held id
      (castDecl 2 fun _ => {⟨B1.root, s⟩})
    pick .empty = .empty ∧ pick .full = .full := by
  dsimp only
  have score (s q : Status) (hq : q ≠ .pending) :
      (castDecl 2 fun _ : Fin 100 => {(⟨B1.root, s⟩ : Node)}).score
        (Extends (single B1) ⟨B1.root, q⟩) true = (if s = q then 100 else 0) := by
    rw [show Extends (single B1) ⟨B1.root, q⟩ = (· = ⟨B1.root, q⟩) from
      funext fun x => propext (extends_status_iff B1 hq x), castDecl_score_dec]
    by_cases hsq : s = q <;> simp [hsq]
    exact fun h => (hsq h.symm).elim
  simp [chooseStatus, B1_slot, h, score .full .full (by decide), score .empty .empty (by decide),
    score .full .empty (by decide), score .empty .full (by decide)]

-- The 100-seat concrete pool is filtered once for every seat by `ptcCount`.
set_option maxRecDepth 2048 in
/-- Q3. 75 actual FULL signers meet the optimistic count, the direct split at slot 2 sees 50 of
100 PTC YES and takes EMPTY, and C3 excludes `(B, FULL)` from the slot-1 candidates. -/
theorem direct_split_50_against_75_full (Φ : Frame 100) (anchor : Node)
    (viable : Node → Prop) (signed : Envelope 100 → Prop)
    (digest : Nat → Nat) (he : viable ⟨Bs.root, .empty⟩) :
    let pool : PtcPool 100 := (List.finRange 100).map fun i => (⟨i, 1, ⟨1, 7, i.val < 50⟩⟩, 0)
    let ptc := ptcCount pool 1 ⟨1, 7, true⟩ 1 false false
    let V := castDecl 1 fun i : Fin 100 =>
      if i.val < 50 then {(⟨1, .full⟩ : Node)} else if i.val < 75 then {⟨1, .full⟩, ⟨1, .empty⟩}
      else {⟨1, .empty⟩}
    let filtered := {V with support := ∅}
    (Confirmation.actual (single Bs) V ⟨1, .full⟩).card = 75 ∧
      3 * 100 ≤ 4 * (Confirmation.actual (single Bs) V ⟨1, .full⟩).card ∧
      ¬ directMajority Bs ptc ∧
      filtered.score (Extends Φ ⟨Bs.root, .full⟩) true = 25 ∧
      filtered.score (Extends Φ ⟨Bs.root, .empty⟩) true = 25 ∧
      chooseStatus Φ anchor 2 Bs V ptc viable signed digest filtered = .empty ∧
      ¬ Confirmation.Candidate (single Bs) Bs.slot ⟨1, .full⟩ := by
  intro pool ptc V filtered
  have hact : (Confirmation.actual (single Bs) V ⟨1, .full⟩).card = 75 := by
    simp only [V]
    rw [actual_single_castDecl Bs 1 rfl .full (by decide)]
    decide
  have hmaj : ¬ directMajority Bs ptc := by
    rw [directMajority, PtcCount.score, ite_eq_left (show ptc.target = ⟨Bs.root, _, true⟩ by rfl)]
    dsimp only [ptc, pool]
    decide +revert
  have wild (p : Node → Prop) : filtered.score p true = 25 := by
    classical
    have eq : filtered.score p true = V.score (fun _ => False) true := by
      simp [filtered, Declaration.score, Declaration.participants]
    rw [eq]; simp only [V, castDecl_score_dec]; decide
  have hslot : Bs.slot = 1 := rfl
  refine ⟨hact, by rw [hact], hmaj, wild _, wild _, ?_, ?_⟩
  · simp [chooseStatus, hslot, he, wild, hmaj]
  rintro ⟨B, hB, -, -, h⟩
  simp only [single, Set.mem_singleton_iff] at hB
  subst hB
  rcases h with h | h
  · exact Status.noConfusion h
  · exact lt_irrefl _ h

/-- Q9's transfer, FULL side. 75 actual FULL signers, 25 of them faulty double signers; (b′)
takes FULL. -/
theorem bPrime_keeps_optimistic_full_50_25_25 (ptc : PtcCount 100)
    (signed : Envelope 100 → Prop) (digest : Nat → Nat) :
    let V := castDecl 2 fun i : Fin 100 =>
      if i.val < 50 then {(⟨1, .full⟩ : Node)} else if i.val < 75 then {⟨1, .full⟩, ⟨1, .empty⟩}
      else {⟨1, .empty⟩}
    (Confirmation.actual (single B1) V ⟨1, .full⟩).card = 75 ∧
      ForkChoice.olderStatus (single B1) V B1 (fun _ => True) = .full ∧
      chooseStatus (single B1) ⟨1, .pending⟩ 3 B1 V ptc (fun _ => True) signed digest =
        .full := by
  intro V
  have h : ForkChoice.olderStatus (single B1) V B1 (fun _ => True) = .full := by
    simp only [ForkChoice.olderStatus, single_nonviable_parent, extends_full_B1,
      extends_empty_B1, V,
      castDecl_score_dec, castDecl_participants, ↓reduceIte]
    decide
  refine ⟨?_, h, by simp [chooseStatus, h, B1_slot]⟩
  simp only [V]
  rw [actual_single_castDecl B1 1 rfl .full (by decide)]
  decide

end Consensus.EpbsGoldilocks.Test

end
