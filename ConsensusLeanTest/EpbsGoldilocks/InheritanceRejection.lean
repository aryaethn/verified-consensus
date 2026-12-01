module
public import ConsensusLeanTest.EpbsGoldilocks.ViewRejection

@[expose] public section

/-! # Rejections of status inheritance from slot `s+2`

Rejection tests of `ForkChoice.olderStatus` (`spec.tex` §Fork choice). The unwaived traces
use a frame with a viable beacon parent. The anchor has not crossed either status edge.

* `symmetric_rule_takes_full_26_25_49` and `older_stops_pending_26_25_49` (B8/V1): 26 votes for
  `(B, FULL)`, 25 for `(B, EMPTY)`, 49 elsewhere. The symmetric rule with the FULL tie-break
  takes FULL; neither child has a strict majority and the walk stops PENDING.
* `older_stops_pending_30_40_30` (V1): 30 honest EMPTY, 40 on the parent, 30 faulty FULL. The
  statuses tie, but neither child qualifies and the walk stops PENDING.
* `waiver_admits_full_zero_votes`: the waiver allows a sampled FULL but not an unsampled FULL.
* `stale_origin_40_10_50` (Trace A): a node that reads 40 honest and 10 faulty PTC YES votes and
  a late joiner that reads none disagree on the direct tally, so a rule that rereads the origin's
  tally after slot `s+1` splits honest nodes. From slot `s+2` `chooseStatus` reads only the merged
  HEAD view, so both nodes choose the same status.
* `root_restart_ambiguous` (B16): `(B, FULL)` and `(B, EMPTY)` share their root but neither
  extends the other, so a lock or record keyed by root cannot say which status was confirmed.
  The restart of `epbsAC` keeps the Node-keyed locks and record verbatim. -/

namespace Consensus.EpbsGoldilocks.Test

open Finset

variable {n : Nat}

/-- The symmetric rule with Gloas's FULL tie-break: FULL unless EMPTY scores strictly higher. -/
def symmetricSelectsFull (Φ : Frame n) (anchor : Node) (V : Declaration n Node) (B : Beacon n)
    (viable : Node → Prop) : Prop :=
  let F : Node := ⟨B.root, .full⟩
  let E : Node := ⟨B.root, .empty⟩
  viable F ∧ (¬viable E ∨ Extends Φ F anchor ∨
    V.score (Extends Φ E) true ≤ V.score (Extends Φ F) true)

/-- The shared beacon: root 1, slot 1, parent root 0. -/
abbrev B1 : Beacon 100 := beacon 100 1 1 0 1 7 (parent := some 0)

theorem B1_slot : B1.slot = 1 := rfl

@[simp] theorem single_nonviable_parent : ¬ ForkChoice.parentViable (single B1) B1 := by
  simp [ForkChoice.parentViable, single]

abbrev parent0 : Beacon 100 := beacon 100 0 0 0 0 0

def parentFrame : Frame 100 := ⟨{parent0, B1}, parent0, {parent0, B1}⟩

theorem parentViable_B1 : ForkChoice.parentViable parentFrame B1 :=
  ⟨parent0, by simp [parentFrame], rfl⟩

theorem parentFrame_status (s : Status) (hs : s ≠ .pending) :
    Extends parentFrame ⟨B1.root, s⟩ = (· = ⟨B1.root, s⟩) := by
  funext x; apply propext; constructor
  · intro h; induction h with
    | refl => rfl
    | tail _ h ih =>
      rw [ih] at h
      obtain ⟨B, hb, hr, h | ⟨_, C, hc, _, bind⟩⟩ := h
      · exact (hs h.1).elim
      · simp only [parentFrame, Set.mem_insert_iff, Set.mem_singleton_iff] at hb hc
        rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> first
          | exact False.elim ((by decide : parent0.root ≠ B1.root) hr)
          | exact False.elim ((by decide : ¬ B1.slot < parent0.slot) bind.2.1)
          | exact False.elim ((lt_irrefl _) bind.2.1)
  · rintro rfl; exact .refl

theorem extends_full_B1 : Extends (single B1) ⟨B1.root, .full⟩ = (· = ⟨B1.root, .full⟩) :=
  funext fun x => propext (extends_status_iff B1 (by decide) x)

theorem extends_empty_B1 : Extends (single B1) ⟨B1.root, .empty⟩ = (· = ⟨B1.root, .empty⟩) :=
  funext fun x => propext (extends_status_iff B1 (by decide) x)

theorem extends_full_one : Extends (single B1) ⟨1, .full⟩ = (· = ⟨1, .full⟩) := extends_full_B1

theorem extends_empty_one : Extends (single B1) ⟨1, .empty⟩ = (· = ⟨1, .empty⟩) := extends_empty_B1

theorem extends_full_B1_iff (x : Node) :
    Extends (single B1) ⟨B1.root, .full⟩ x ↔ x = ⟨B1.root, .full⟩ :=
  extends_status_iff B1 (by decide) x

/-- B8/V1. 26 FULL, 25 EMPTY, 49 on the parent: the symmetric rule takes FULL. -/
theorem symmetric_rule_takes_full_26_25_49 :
    let V := castDecl 2 fun i : Fin 100 =>
      if i.val < 26 then {(⟨1, .full⟩ : Node)} else if i.val < 51 then {⟨1, .empty⟩}
      else {⟨0, .pending⟩}
    symmetricSelectsFull (single B1) ⟨1, .pending⟩ V B1 (fun _ => True) := by
  intro V
  simp only [symmetricSelectsFull, extends_full_B1, extends_empty_B1, extends_full_B1_iff, V,
    castDecl_score_dec]
  decide

/-- B8/V1. Neither status has a strict majority, so slot 3 stops PENDING. -/
theorem older_stops_pending_26_25_49 (ptc : PtcDeclaration 100) (signed : Envelope 100 → Prop)
    (digest : Nat → Nat) :
    let V := castDecl 2 fun i : Fin 100 =>
      if i.val < 26 then {(⟨1, .full⟩ : Node)} else if i.val < 51 then {⟨1, .empty⟩}
      else {⟨0, .pending⟩}
    ForkChoice.olderStatus parentFrame V B1 (fun _ => True) = .pending ∧
      chooseStatus parentFrame ⟨1, .pending⟩ 3 B1 V ptc (fun _ => True) signed digest =
        .pending := by
  intro V
  have h : ForkChoice.olderStatus parentFrame V B1 (fun _ => True) = .pending := by
    simp only [ForkChoice.olderStatus, parentFrame_status .full (by decide),
      parentFrame_status .empty (by decide), parentViable_B1, V,
      castDecl_score_dec,
      castDecl_participants]
    decide
  refine ⟨h, ?_⟩
  simp [chooseStatus, h, B1_slot]

/-- V1. 30 honest EMPTY, 40 on the parent, 30 faulty FULL: the symmetric rule takes FULL on the
tie but the unwaived walk stops PENDING. -/
theorem older_stops_pending_30_40_30 (ptc : PtcDeclaration 100) (signed : Envelope 100 → Prop)
    (digest : Nat → Nat) :
    let V := castDecl 2 fun i : Fin 100 =>
      if i.val < 30 then {(⟨1, .empty⟩ : Node)} else if i.val < 70 then {⟨0, .pending⟩}
      else {⟨1, .full⟩}
    symmetricSelectsFull (single B1) ⟨1, .pending⟩ V B1 (fun _ => True) ∧
      ForkChoice.olderStatus parentFrame V B1 (fun _ => True) = .pending ∧
      chooseStatus parentFrame ⟨1, .pending⟩ 3 B1 V ptc (fun _ => True) signed digest =
        .pending := by
  intro V
  have h : ForkChoice.olderStatus parentFrame V B1 (fun _ => True) = .pending := by
    simp only [ForkChoice.olderStatus, parentFrame_status .full (by decide),
      parentFrame_status .empty (by decide), parentViable_B1, V,
      castDecl_score_dec,
      castDecl_participants]
    decide
  refine ⟨?_, h, by simp [chooseStatus, h, B1_slot]⟩
  simp only [symmetricSelectsFull, extends_full_B1, extends_empty_B1, extends_full_B1_iff, V,
    castDecl_score_dec]
  decide

open Classical in
/-- A viable beacon with a nonviable beacon parent uses the waiver, but still needs the
exact sampled envelope. The public domain admits EMPTY in either case. -/
theorem waiver_admits_full_zero_votes :
    ∀ (sp : Goldilocks.AC.ACParams) (B : Beacon sp.n) (A : State sp.n), B.parent ≠ some B.root →
    let Φ : Frame sp.n := ⟨{B}, B, {B}⟩
    chooseStatus Φ ⟨B.root,.pending⟩ (B.slot + 2) B ⟨∅,∅⟩ ⟨∅,∅⟩
      (AC.domain sp A Φ Φ.tree) A.holds id =
      (if ReadyPayload B A.holds A.sampled id then .full else .empty) := by
  classical
  intro sp B A hp Φ
  have hv : B ∈ Φ.viableTree Φ.tree := ⟨by simp [Φ], .refl, B, by simp [Φ], by simp [Φ], .refl⟩
  have hf : AC.domain sp A Φ Φ.tree ⟨B.root,.full⟩ ↔ ReadyPayload B A.holds A.sampled id := by
    constructor
    · rintro ⟨C,hC,_,hor⟩; obtain rfl : C = B := Set.mem_singleton_iff.mp hC.1
      exact (hor.resolve_left (by simp)).1 rfl
    · intro h; exact ⟨B,hv,rfl,Or.inr ⟨fun _ => h,Or.inl (by simp [Φ])⟩⟩
  have he : AC.domain sp A Φ Φ.tree ⟨B.root,.empty⟩ :=
    ⟨B,hv,rfl,Or.inr ⟨by simp,Or.inl (by simp [Φ])⟩⟩
  have hn : ¬ ForkChoice.parentViable Φ B := by simpa [ForkChoice.parentViable, Φ] using hp
  simp [chooseStatus, ForkChoice.olderStatus, hf, he, hn, Declaration.score,
    Declaration.participants]

/-- Changing only the selected declaration reverses a fresh older split. -/
theorem older_uses_selected_batch :
    let F := castDecl 2 fun _ : Fin 100 => {(⟨1,.full⟩ : Node)}
    let E := castDecl 3 fun _ : Fin 100 => {(⟨1,.empty⟩ : Node)}
    let pick := fun votes => chooseStatus parentFrame ⟨1,.pending⟩ 3 B1 F ⟨∅,∅⟩
      (fun _ => True) (fun _ => True) id votes
    pick F = .full ∧ pick E = .empty := by
  dsimp only
  simp only [chooseStatus, B1_slot, ForkChoice.olderStatus, parentViable_B1,
    parentFrame_status .full (by decide), parentFrame_status .empty (by decide),
    castDecl_participants, castDecl_score_dec]
  decide

/-- Without a waiver, a sole in-domain child still needs support. The raw tip stops
before the EMPTY edge; presentation changes its status only outside the walk. -/
theorem sole_unsupported_stops_pending (keep : Status) :
    let H := headWalk parentFrame ⟨1,.pending⟩ 3 ⟨∅,∅⟩ ⟨∅,∅⟩ ⟨∅,∅⟩
      (fun x => x.status = keep) (fun _ => True) id 1 B1 .pending
    H = ⟨1,.pending⟩ ∧ AC.present H = ⟨1,.empty⟩ ∧ AC.present H true = H := by
  have noChild {C : Beacon 100} : ¬ ChildBinds B1 C .pending := fun h => h.2.2
  simp [headWalk, chooseStatus, B1_slot, ForkChoice.olderStatus, parentViable_B1,
    Declaration.score, Declaration.participants, noChild, AC.present]
  rfl

/-- Trace A. An external `B` (proposer 0, builder 1). One node holds 40 honest and 10 faulty PTC
YES votes, a late joiner holds none: the direct tallies disagree. At any slot from `B.slot + 2`
on, `chooseStatus` reads neither tally. -/
theorem stale_origin_40_10_50 (Φ : Frame 100) (anchor : Node) (heads : Declaration 100 Node)
    (viable : Node → Prop) (signed : Envelope 100 → Prop) (digest : Nat → Nat) (slot : Nat)
    (hslot : 3 ≤ slot) :
    let ready := castDecl 1 fun i : Fin 100 =>
      if i.val < 50 then {(⟨1, 7, true⟩ : Sample)} else ∅
    let late := castDecl 1 fun _ : Fin 100 => (∅ : Finset Sample)
    directMajority B1 ready ∧ ¬ directMajority B1 late ∧
      chooseStatus Φ anchor slot B1 heads ready viable signed digest =
        chooseStatus Φ anchor slot B1 heads late viable signed digest := by
  intro ready late
  refine ⟨?_, ?_, ?_⟩
  · simp only [directMajority, ready, castDecl_participants, castDecl_score_dec]
    decide
  · simp only [directMajority, late, castDecl_participants, castDecl_score_dec]
    decide
  · rw [chooseStatus_of_two_le (by simp only [B1_slot]; omega),
      chooseStatus_of_two_le (by simp only [B1_slot]; omega)]

/-- B16. The two status nodes of `B` share a root and are incomparable, and the restart of
`epbsAC` keeps the Node-keyed locks and confirmed record. -/
theorem root_restart_ambiguous (sp : Goldilocks.AC.ACParams) (B : Beacon sp.n) (i : Fin sp.n)
    (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    let F : Node := ⟨B.root, .full⟩
    let E : Node := ⟨B.root, .empty⟩
    F.root = E.root ∧ F ≠ E ∧ Extends (single B) ⟨B.root, .pending⟩ F ∧
      Extends (single B) ⟨B.root, .pending⟩ E ∧
      ¬ Extends (single B) F E ∧ ¬ Extends (single B) E F ∧
      ((epbsAC sp).restart i A Φ t).1.locks = A.locks ∧
      ((epbsAC sp).restart i A Φ t).1.latestConfirmed = A.latestConfirmed := by
  intro F E
  have edge (s : Status) (hs : s ≠ .pending) : Extends (single B) ⟨B.root, .pending⟩ ⟨B.root, s⟩ :=
    Relation.ReflTransGen.single ⟨B, rfl, rfl, Or.inl ⟨rfl, rfl, hs⟩⟩
  refine ⟨rfl, by simp [F, E], edge _ (by decide), edge _ (by decide), ?_, ?_, rfl, rfl⟩
  · rw [extends_status_iff B (by decide)]
    simp [E]
  · rw [extends_status_iff B (by decide)]
    simp [F]

end Consensus.EpbsGoldilocks.Test

end
