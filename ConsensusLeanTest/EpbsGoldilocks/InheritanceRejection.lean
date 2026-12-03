module
public import ConsensusLeanTest.EpbsGoldilocks.ViewRejection

@[expose] public section

/-! # Rejections of status inheritance from slot `s+2`

Rejection tests of `ForkChoice.olderStatus` (`spec.tex` §Fork choice). The unwaived traces
use a frame with a viable beacon parent. The anchor has not crossed either status edge.

* `symmetric_rule_takes_full_26_25_49` and `older_defaults_empty_26_25_49` (B8/V1): 26 votes for
  `(B, FULL)`, 25 for `(B, EMPTY)`, 49 elsewhere. The symmetric rule with the FULL tie-break
  takes FULL; FULL has no strict majority, so the walk takes the guaranteed EMPTY.
* `older_defaults_empty_30_40_30` (V1): 30 honest EMPTY, 40 on the parent, 30 faulty FULL. The
  statuses tie, but FULL does not qualify and the walk takes EMPTY.
* `older_split_descends_to_current_child`: a 2/2 split at an older `B` with a viable parent. The
  walk takes EMPTY and reaches the current-slot child binding it, instead of orphaning it.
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

/-- B8/V1. FULL has no strict majority, so slot 3 takes the guaranteed EMPTY. -/
theorem older_defaults_empty_26_25_49 (ptc : PtcCount 100) (signed : Envelope 100 → Prop)
    (digest : Nat → Nat) :
    let V := castDecl 2 fun i : Fin 100 =>
      if i.val < 26 then {(⟨1, .full⟩ : Node)} else if i.val < 51 then {⟨1, .empty⟩}
      else {⟨0, .pending⟩}
    ForkChoice.olderStatus parentFrame V B1 (fun _ => True) = .empty ∧
      chooseStatus parentFrame ⟨1, .pending⟩ 3 B1 V ptc (fun _ => True) signed digest =
        .empty := by
  intro V
  have h : ForkChoice.olderStatus parentFrame V B1 (fun _ => True) = .empty := by
    simp only [ForkChoice.olderStatus, parentFrame_status .full (by decide),
      parentFrame_status .empty (by decide), parentViable_B1, V,
      castDecl_score_dec, castDecl_participants, ↓reduceIte]
    decide
  refine ⟨h, ?_⟩
  simp [chooseStatus, h, B1_slot]

/-- V1. 30 honest EMPTY, 40 on the parent, 30 faulty FULL: the symmetric rule takes FULL on the
tie but the unwaived walk takes EMPTY. -/
theorem older_defaults_empty_30_40_30 (ptc : PtcCount 100) (signed : Envelope 100 → Prop)
    (digest : Nat → Nat) :
    let V := castDecl 2 fun i : Fin 100 =>
      if i.val < 30 then {(⟨1, .empty⟩ : Node)} else if i.val < 70 then {⟨0, .pending⟩}
      else {⟨1, .full⟩}
    symmetricSelectsFull (single B1) ⟨1, .pending⟩ V B1 (fun _ => True) ∧
      ForkChoice.olderStatus parentFrame V B1 (fun _ => True) = .empty ∧
      chooseStatus parentFrame ⟨1, .pending⟩ 3 B1 V ptc (fun _ => True) signed digest =
        .empty := by
  intro V
  have h : ForkChoice.olderStatus parentFrame V B1 (fun _ => True) = .empty := by
    simp only [ForkChoice.olderStatus, parentFrame_status .full (by decide),
      parentFrame_status .empty (by decide), parentViable_B1, V,
      castDecl_score_dec, castDecl_participants, ↓reduceIte]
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
    chooseStatus Φ ⟨B.root,.pending⟩ (B.slot + 2) B ⟨∅,∅⟩ (emptyCount B)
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
    let pick := fun votes => chooseStatus parentFrame ⟨1,.pending⟩ 3 B1 F (emptyCount B1)
      (fun _ => True) (fun _ => True) id votes
    pick F = .full ∧ pick E = .empty := by
  dsimp only
  simp only [chooseStatus, B1_slot, ForkChoice.olderStatus, parentViable_B1,
    parentFrame_status .full (by decide), parentFrame_status .empty (by decide),
    castDecl_participants, castDecl_score_dec, ↓reduceIte]
  decide

/-- Without a waiver, a sole in-domain EMPTY needs no support and the walk takes it. A sole
in-domain FULL still needs a strict majority: the raw tip stops before the FULL edge, and
presentation changes its status only outside the walk. -/
theorem sole_unsupported_full_defaults_empty :
    let walk (keep : Status) := headWalk parentFrame ⟨1,.pending⟩ 3 ⟨∅,∅⟩ emptyCount ⟨∅,∅⟩
      (fun x => x.status = keep) (fun _ => True) id 1 B1 .pending
    walk .empty = ⟨1,.empty⟩ ∧ walk .full = ⟨1,.pending⟩ ∧
      AC.present (walk .full) = ⟨1,.empty⟩ ∧ AC.present (walk .full) true = walk .full := by
  have noChild {C : Beacon 100} : ¬ ChildBinds B1 C .pending := fun h => h.2.2
  simp [headWalk, chooseStatus, B1_slot, ForkChoice.olderStatus, parentViable_B1,
    Declaration.score, Declaration.participants, noChild, AC.present]
  rfl

/-- The current-slot child of an older `B`, binding `(B, EMPTY)`. -/
abbrev C2 : Beacon 100 := beacon 100 2 3 0 0 0 (parent := some 1)

/-- The parent of `B` is a viable head; `C2` arrives at slot 3. -/
def orphanFrame : Frame 100 := ⟨{parent0, B1, C2}, parent0, {parent0, B1, C2}⟩

private theorem orphan_parent_eq {D : Beacon 100} (hD : D ∈ orphanFrame.tree) {r : Nat}
    (h : D.parent = some r) : (r = 0 ∧ D = B1) ∨ (r = 1 ∧ D = C2) := by
  simp only [orphanFrame, Set.mem_insert_iff, Set.mem_singleton_iff] at hD
  rcases hD with rfl | rfl | rfl
  · cases h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · cases h; exact .inr ⟨rfl, rfl⟩

/-- From a status of `B`, the walk reaches only that status and nodes of `C2`. -/
private theorem orphan_extends {s : Status} (hs : s ≠ .pending) {x : Node}
    (h : Extends orphanFrame ⟨B1.root, s⟩ x) : x = ⟨B1.root, s⟩ ∨ x.root = C2.root := by
  induction h with
  | refl => exact .inl rfl
  | tail _ e ih =>
    obtain ⟨B, hB, hr, hc | ⟨-, C, hC, hCr, hbind⟩⟩ := e
    · rcases ih with rfl | ih
      · exact (hs hc.1).elim
      · exact .inr (hc.2.1.trans (hr.trans ih))
    · rcases orphan_parent_eq hC hbind.1 with ⟨hr', rfl⟩ | ⟨-, rfl⟩
      · rcases ih with rfl | ih
        · exact absurd (show (1 : Nat) = 0 from hr.symm.trans hr') (by decide)
        · exact absurd (show (2 : Nat) = 0 from ih.symm.trans (hr.symm.trans hr')) (by decide)
      · exact .inr hCr.symm

private theorem orphan_extends_status (s s' : Status) (hs : s ≠ .pending) :
    Extends orphanFrame ⟨B1.root, s⟩ ⟨1, s'⟩ ↔ s = s' := by
  constructor
  · intro h
    rcases orphan_extends hs h with h | h
    · cases h; rfl
    · exact absurd (show (1 : Nat) = 2 from h) (by decide)
  · rintro rfl; exact .refl

/-- Four voters split 2/2 at the older `B` whose parent is viable. The walk takes the
guaranteed EMPTY and reaches the current-slot proposal `C2` binding it. A rule that also
required a strict majority for EMPTY would stop at `⟨B, PENDING⟩` and orphan `C2`. -/
theorem older_split_descends_to_current_child :
    let V := castDecl 2 fun i : Fin 100 =>
      if i.val < 2 then {(⟨1, .full⟩ : Node)} else if i.val < 4 then {⟨1, .empty⟩} else ∅
    headWalk orphanFrame ⟨1, .pending⟩ 3 V emptyCount V (fun _ => True) (fun _ => True) id 2 B1
      .pending = ⟨C2.root, .pending⟩ := by
  intro V
  have hpv : ForkChoice.parentViable orphanFrame B1 := ⟨parent0, by simp [orphanFrame], rfl⟩
  have score (s : Status) (hs : s ≠ .pending) :
      V.score (Extends orphanFrame ⟨B1.root, s⟩) true = (univ.filter fun i : Fin 100 =>
        if i.val < 2 then s = .full else i.val < 4 ∧ s = .empty).card := by
    rw [castDecl_score]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    split_ifs <;> simp_all [orphan_extends_status s _ hs]
  have hStatus : chooseStatus orphanFrame ⟨1, .pending⟩ 3 B1 V (emptyCount B1) (fun _ => True)
      (fun _ => True) id = .empty := by
    rw [chooseStatus_of_two_le (by decide)]
    simp only [ForkChoice.olderStatus, score .full (by decide), score .empty (by decide), hpv,
      V, castDecl_participants, ↓reduceIte]
    decide
  have only {D : Beacon 100} (hD : D ∈ orphanFrame.tree) (hb : ChildBinds B1 D .empty) :
      D = C2 := by
    rcases orphan_parent_eq hD hb.1 with ⟨h, -⟩ | ⟨-, rfl⟩
    · exact absurd (show (1 : Nat) = 0 from h) (by decide)
    · rfl
  have noChild {C : Beacon 100} : ¬ ChildBinds C2 C .pending := fun h => h.2.2
  have hC2slot : C2.slot = 3 := rfl
  have hst : (if Status.pending = Status.pending then chooseStatus orphanFrame ⟨1, .pending⟩ 3 B1
      V (emptyCount B1) (fun _ => True) (fun _ => True) id else Status.pending) = .empty := by
    rw [ite_eq_left rfl, hStatus]
  rw [headWalk, dite_eq_left ?hex]
  case hex =>
    refine ⟨C2, ⟨by simp [orphanFrame], trivial, ?_, .inr (.inl rfl)⟩, fun D hD => ?_⟩
    · rw [hst]; exact ⟨rfl, by decide, rfl⟩
    · obtain rfl := only hD.1 (hst ▸ hD.2.2.1)
      exact .inr ⟨rfl, le_rfl⟩
  generalize_proofs h
  rw [show h.choose = C2 from only h.choose_spec.1.1 (hst ▸ h.choose_spec.1.2.2.1)]
  simp [headWalk, chooseStatus, hC2slot, noChild]

/-- Trace A. An external `B` (proposer 0, builder 1). One node holds 40 honest and 10 faulty PTC
YES votes, a late joiner holds none: the direct tallies disagree. At any slot from `B.slot + 2`
on, `chooseStatus` reads neither tally. -/
theorem stale_origin_40_10_50 (Φ : Frame 100) (anchor : Node) (heads : Declaration 100 Node)
    (viable : Node → Prop) (signed : Envelope 100 → Prop) (digest : Nat → Nat) (slot : Nat)
    (hslot : 3 ≤ slot) :
    let pool : PtcPool 100 := (List.finRange 50).map fun i =>
      (⟨i.castLE (by decide), 1, ⟨1, 7, true⟩⟩, 0)
    let ready := ptcCount pool 1 ⟨1, 7, true⟩ 1 false false
    let late := emptyCount B1
    directMajority B1 ready ∧ ¬ directMajority B1 late ∧
      chooseStatus Φ anchor slot B1 heads ready viable signed digest =
        chooseStatus Φ anchor slot B1 heads late viable signed digest := by
  intro pool ready late
  refine ⟨?_, ?_, ?_⟩
  · simp only [directMajority, ready, pool, PtcCount.score, ite_eq_left (show
      ready.target = ⟨B1.root, B1.acPayload.bid.digest, true⟩ by rfl)]
    decide +revert
  · simp [directMajority, late, emptyCount, PtcCount.score]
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
