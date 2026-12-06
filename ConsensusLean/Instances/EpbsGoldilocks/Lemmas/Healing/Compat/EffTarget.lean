module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain

/-! # The effective target of a written lock

A regular or optimistic confirmation can name `⟨B, EMPTY⟩` only because honest casters presented
a walk that stopped at `⟨B, PENDING⟩` (`present` exposes a stopped PENDING tip as EMPTY; adv6
§50). Such a target is not in those casters' walk domains, and later honest ballots need not
extend it. The effective target `effTarget r l` keeps the raw target unless it is an EMPTY node
named exactly by some honest ballot of the lock's slot, none of which had it in its recorded walk
domain; then it is demoted to `⟨B, PENDING⟩` (adv6 §54). Presentation changes only a final
PENDING to EMPTY at the same root, so these are the only two cases.

Properties here: the effective target is the raw target or its root's PENDING node
(`effTarget_cases`), with the raw root (`effTarget_root`), below the raw target
(`effTarget_extends`, `effTarget_runExtends`), equal to it when some such ballot chose it or
none exists (`effTarget_eq_of_chosen`), and comparable with any node below the raw target, e.g.
a reader's live clip (`effTarget_comparable`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- An honest HEAD of the lock's slot naming exactly the lock's target, cast by tally `q` of `y`
at event `j`. -/
def ExactTargetBallot (r : (epbsSystem ep V).Run) (l : Lock) (y : V) (j : Nat)
    (q : Tally (Fintype.card V)) (a : HeadVote (Fintype.card V)) : Prop :=
  q ∈ Reads.talliesAt r y j ∧ q.emittedHead = some a ∧ r.2.point.HonestAt y q.time ∧
    a.slot = l.slot ∧ a.target = l.target

theorem exactTargetBallot_iff {r : (epbsSystem ep V).Run} {l : Lock} {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)} :
    ExactTargetBallot r l y j q a ↔ q ∈ Reads.talliesAt r y j ∧ q.emittedHead = some a ∧
      r.2.point.HonestAt y q.time ∧ a.slot = l.slot ∧ a.target = l.target := Iff.rfl

/-- **Some honest exact-target ballot chose the lock's EMPTY target, or none exists**: when the
raw target is EMPTY, either an honest HEAD of the lock's slot naming exactly that target had it in
its recorded walk domain or as its walk anchor (the caster's own live lock), or no honest HEAD of
that slot names exactly that target (the honest supporters crossed its EMPTY edge). Vacuous for a
raw target that is not EMPTY. -/
def SupportersChoseTarget (r : (epbsSystem ep V).Run) (l : Lock) : Prop :=
  l.target.status = .empty →
    (∃ y j q a aq dq, ExactTargetBallot r l y j q a ∧ q.walkDomain = some (aq, dq) ∧
      (dq l.target ∨ aq = l.target)) ∨ ¬ ∃ y j q a, ExactTargetBallot r l y j q a

theorem supportersChoseTarget_iff {r : (epbsSystem ep V).Run} {l : Lock} :
    SupportersChoseTarget r l ↔ (l.target.status = .empty →
      (∃ y j q a aq dq, ExactTargetBallot r l y j q a ∧ q.walkDomain = some (aq, dq) ∧
        (dq l.target ∨ aq = l.target)) ∨ ¬ ∃ y j q a, ExactTargetBallot r l y j q a) := Iff.rfl

open Classical in
/-- **The effective target of a lock**: the raw target when some honest exact-target ballot of
its slot chose it or none exists (`SupportersChoseTarget`), else the PENDING node of its root. -/
noncomputable def effTarget (r : (epbsSystem ep V).Run) (l : Lock) : Node :=
  if SupportersChoseTarget r l then l.target else ⟨l.target.root, .pending⟩

open Classical in
theorem effTarget_def {r : (epbsSystem ep V).Run} {l : Lock} :
    effTarget r l = if SupportersChoseTarget r l then l.target else ⟨l.target.root, .pending⟩ := by
  unfold effTarget; rfl

variable {r : (epbsSystem ep V).Run} {l : Lock}

/-- **E2: the effective target is the raw target when some such ballot chose it.** -/
theorem effTarget_eq_of_chosen (h : SupportersChoseTarget r l) : effTarget r l = l.target := by
  classical
  rw [effTarget_def, ite_eq_left_iff.mpr (fun hn => (hn h).elim)]

/-- A raw target that is not EMPTY is its own effective target. -/
theorem effTarget_eq_of_status (h : l.target.status ≠ .empty) : effTarget r l = l.target :=
  effTarget_eq_of_chosen fun he => (h he).elim

/-- **E1: the effective target is the raw target, or the PENDING node of an EMPTY raw target.** -/
theorem effTarget_cases : effTarget r l = l.target ∨
    (effTarget r l = ⟨l.target.root, .pending⟩ ∧ l.target.status = .empty) := by
  classical
  by_cases h : SupportersChoseTarget r l
  · exact Or.inl (effTarget_eq_of_chosen h)
  · refine Or.inr ⟨by rw [effTarget_def, ite_eq_right_iff.mpr (fun hp => (h hp).elim)], ?_⟩
    by_contra hs
    exact h fun he => (hs he).elim

/-- **E1a: the effective target has the raw target's root.** -/
theorem effTarget_root : (effTarget r l).root = l.target.root := by
  rcases effTarget_cases (r := r) (l := l) with h | ⟨h, -⟩ <;> rw [h]

/-- **E1b: the effective target is below the raw target** in any frame naming its root. -/
theorem effTarget_extends {n : Nat} {Φ : Frame n} {B : Beacon n} (hB : B ∈ Φ.tree)
    (hBr : B.root = l.target.root) : Extends Φ (effTarget r l) l.target := by
  rcases effTarget_cases (r := r) (l := l) with h | ⟨h, -⟩
  · rw [h]
  · rw [h]
    have hx := split_extends hB .pending l.target.status (fun h => (h rfl).elim)
    rw [hBr] at hx
    exact hx

/-- **E1b, run form: the effective target is below the raw target among the honest blocks.** -/
theorem effTarget_runExtends {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r)
    (hBr : B.root = l.target.root) : RunExtends r (effTarget r l) l.target :=
  runExtends_iff.mpr ⟨B, hB, effTarget_extends (Φ := ⟨HonestBlocks r, B, ∅⟩) hB hBr⟩

/-- **E4: a node below the raw target is comparable with the effective target** (both lie below
the raw target, which a coherent frame orders linearly; e.g. a reader's live clip). -/
theorem effTarget_comparable {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {B : Beacon n} (hB : B ∈ Φ.tree)
    (hBr : B.root = l.target.root) {x : Node} (hx : Extends Φ x l.target) :
    Extends Φ x (effTarget r l) ∨ Extends Φ (effTarget r l) x :=
  extends_total hRoot hx (effTarget_extends hB hBr)

/-- **E3b: the PENDING node of the lock's root is below an honest supporter's walk head.** For a
ballot target `t` above the raw target that presents a walk head `H` (`t = present H b`), the raw
root's PENDING node is below `H` among the honest blocks. -/
theorem effTarget_pending_below_head (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {R : Beacon (Fintype.card V)} (hR : R ∈ HonestBlocks r)
    (hRr : R.root = l.target.root) {t H : Node} {b : Bool} (hsup : RunExtends r l.target t)
    (hpres : t = AC.present H b) : RunExtends r ⟨l.target.root, .pending⟩ H := by
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  obtain ⟨B, -, hext⟩ := runExtends_iff.mp hsup
  have hext' : Extends ⟨HonestBlocks r, B, ∅⟩ ⟨R.root, l.target.status⟩ t := by
    rw [hRr]; exact hext
  obtain ⟨T, hT, hTr, hRT⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B, ∅⟩) hinj hR hext'
  have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT H.status
  have hHr : T.root = H.root := by rw [hTr, hpres]; rfl
  rw [hRr, hHr] at h
  exact h

/-- **E3a: the effective target is below an honest supporter's walk head, unless the supporter
presented a PENDING stop at the raw EMPTY target that another honest exact-target ballot chose.**
For an honest HEAD `a` of the lock's slot whose target is above the raw target and presents the
walk head `H` (`a.target = present H b`): either the effective target is below `H`, or `H` is the
raw root's PENDING node, the effective target is the raw target, and some honest exact-target
ballot had the raw target in its recorded walk domain or as its anchor (`SupportersChoseTarget`
keeps the raw target in the mixed case). -/
theorem effTarget_below_head (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {R : Beacon (Fintype.card V)} (hR : R ∈ HonestBlocks r)
    (hRr : R.root = l.target.root) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    {a : HeadVote (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    (hqa : q.emittedHead = some a) (hy : r.2.point.HonestAt y q.time) (hs : a.slot = l.slot)
    {H : Node} {b : Bool} (hsup : RunExtends r l.target a.target)
    (hpres : a.target = AC.present H b) :
    RunExtends r (effTarget r l) H ∨
      (H = ⟨l.target.root, .pending⟩ ∧ effTarget r l = l.target ∧
        ∃ y j q a aq dq, ExactTargetBallot r l y j q a ∧ q.walkDomain = some (aq, dq) ∧
          (dq l.target ∨ aq = l.target)) := by
  rcases effTarget_cases (r := r) (l := l) with he | ⟨he, -⟩
  · by_cases hp : H.status = .pending ∧ b = false
    · have ht : a.target = ⟨H.root, .empty⟩ := by
        rw [hpres]; unfold AC.present; simp [hp.1, hp.2]
      obtain ⟨B, hB, hext⟩ := runExtends_iff.mp hsup
      rw [ht] at hext
      rcases hext.cases_tail with heq | ⟨z, hz, hedge⟩
      · -- the supporter names the raw EMPTY target itself
        right
        have hHr : H.root = l.target.root := by rw [← heq]
        refine ⟨?_, he, ?_⟩
        · cases H; simp only at hp hHr; rw [hp.1, hHr]
        · have hst : l.target.status = .empty := by rw [← heq]
          have hsct : SupportersChoseTarget r l := by
            classical
            by_contra hn
            have := he
            simp only [effTarget_def, hn, ↓reduceIte] at this
            rw [← this] at hst
            simp at hst
          rcases hsct hst with hc | hno
          · exact hc
          · exact (hno ⟨y, j, q, a, hq, hqa, hy, hs, ht.trans heq⟩).elim
      · -- the last edge is the status edge out of `⟨H.root, PENDING⟩ = H`
        left
        obtain ⟨B', -, hB'r, ⟨hzs, hdr, -⟩ | ⟨hbad, -⟩⟩ := hedge
        · have hz' : z = H := by
            cases z; cases H
            simp only at hzs hdr hB'r hp ⊢
            rw [hzs, hp.1, ← hB'r, hdr]
          rw [he, ← hz']
          exact ⟨B, hB, hz⟩
        · simp at hbad
    · left
      have hpH : a.target = H := by
        rw [hpres]; unfold AC.present
        cases H with
        | mk hr hs' =>
          simp only at hp ⊢
          cases hs' <;> cases b <;> simp_all
      rw [he, ← hpH]
      exact hsup
  · left
    rw [he]
    exact effTarget_pending_below_head hv hnc hR hRr hsup hpres

end Consensus.EpbsGoldilocks

end
