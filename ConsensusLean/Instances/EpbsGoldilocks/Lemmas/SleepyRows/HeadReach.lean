module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Confirmation
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks

/-! # The head walk reaches a node whose path it follows

A head walk started at or above the anchor-side of a PENDING node `b` ends at or above `b` when,
at every beacon `B` of the refined path from the walk's start to `b`, the walk takes `b`'s
branch: the status it chooses at `B` is the status `b`'s path leaves `B` with, and the child
`C` of `B` on that path is eligible and strictly outscores every other eligible child
(`headWalk_reaches`). `outputHead_extends_of_path` is the instance at the output head, started
at the anchor.

These per-step conditions are what an honest majority above `b` in the reader's view supplies:
votes decide FULL against EMPTY (the PTC count only breaks ties) and the child scores, so the
remaining facts are the reader's domain (viability; FULL needs the payload) and `FullHeld`. -/

public section

namespace Consensus.EpbsGoldilocks

section Walk

variable {n : Nat} {Φ : Frame n}

/-- The beacons whose PENDING node is at or below `x`. -/
private def ancOf (Φ : Frame n) (x : Node) : Set (Beacon n) :=
  {D ∈ Φ.tree | Extends Φ ⟨D.root, .pending⟩ x}

private theorem ancOf_mono {x y : Node} (h : Extends Φ x y) : ancOf Φ x ⊆ ancOf Φ y :=
  fun _ hD => ⟨hD.1, hD.2.trans h⟩

/-- **The first child step of a refined path** from a beacon `B` to a PENDING node of another
root: the status the path leaves `B` with (the start's own status when it is not PENDING), and
the child of `B` on the path. -/
private theorem child_on_path (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {B : Beacon n} (hB : B ∈ Φ.tree) {i : Status} {b : Node} (hb : b.status = .pending)
    (h : Extends Φ ⟨B.root, i⟩ b) (hne : B.root ≠ b.root) :
    ∃ st C, C ∈ Φ.tree ∧ ChildBinds B C st ∧ (i ≠ .pending → st = i) ∧
      Extends Φ ⟨B.root, i⟩ ⟨B.root, st⟩ ∧ Extends Φ ⟨C.root, .pending⟩ b := by
  rcases Relation.ReflTransGen.cases_head h with heq | ⟨y, e, hy⟩
  · exact (hne (congrArg Node.root heq)).elim
  obtain ⟨B', hB', hB'r, e | ⟨hyp, C, hC, hCr, hbind⟩⟩ := e
  · obtain rfl := hRoot hB' hB hB'r
    obtain ⟨hi, hyr, hys⟩ := e
    have hyeq : y = ⟨B'.root, y.status⟩ := by
      obtain ⟨yr, ys⟩ := y; simp only at hyr; subst hyr; rfl
    rcases Relation.ReflTransGen.cases_head hy with heq | ⟨z, e', hz⟩
    · exact (hys (heq ▸ hb)).elim
    obtain ⟨B'', hB'', hB''r, e' | ⟨hzp, C, hC, hCr, hbind⟩⟩ := e'
    · exact (hys e'.1).elim
    · obtain rfl := hRoot hB'' hB' (hB''r.trans hyr)
      have hzeq : z = ⟨C.root, .pending⟩ := by
        obtain ⟨zr, zs⟩ := z; simp only at hzp hCr; subst hzp hCr; rfl
      refine ⟨y.status, C, hC, hbind, fun h' => (h' hi).elim, ?_, hzeq ▸ hz⟩
      rw [← hyeq]
      exact .single ⟨B'', hB, rfl, Or.inl ⟨hi, hyr, hys⟩⟩
  · obtain rfl := hRoot hB' hB hB'r
    have hyeq : y = ⟨C.root, .pending⟩ := by
      obtain ⟨yr, ys⟩ := y; simp only at hyp hCr; subst hyp hCr; rfl
    exact ⟨i, C, hC, hbind, fun _ => rfl, .refl, hyeq ▸ hy⟩

/-- **The head walk reaches `b`**: from a beacon `B` (at status `i`) at or above `b`, with fuel
covering the beacons between them, the walk ends at or above `b` when, at every beacon of the
path from the walk's anchor `a` to `b`, it chooses the path's status (`hStatus`, needed only
where the walk arrives PENDING) and the path's child is eligible and strictly outscores every
other eligible child (`hWin`). -/
private theorem headWalk_reaches (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) (a : Node) (s : Nat)
    (H V : Declaration n Node) (P : Beacon n → PtcCount n) (dom : Node → Prop)
    (held : Envelope n → Prop) {b : Node} (hb : b.status = .pending)
    (hStatus : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ b → Extends Φ a ⟨B.root, .pending⟩ →
      chooseStatus Φ a s B H (P B) dom held id V = st)
    (hWin : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ b → Extends Φ a ⟨B.root, st⟩ →
      dom ⟨C.root, .pending⟩ ∧ (B ∉ Φ.viableHeads ∨ C.slot = s ∨
        V.participants.card < 2 * V.score (Extends Φ ⟨C.root, .pending⟩) true) ∧
      ∀ D ∈ Φ.tree, D ≠ C → dom ⟨D.root, .pending⟩ → ChildBinds B D st →
        (B ∉ Φ.viableHeads ∨ D.slot = s ∨
          V.participants.card < 2 * V.score (Extends Φ ⟨D.root, .pending⟩) true) →
        V.score (Extends Φ ⟨D.root, .pending⟩) true <
          V.score (Extends Φ ⟨C.root, .pending⟩) true) :
    ∀ (fuel : Nat) (B : Beacon n) (i : Status), B ∈ Φ.tree → Extends Φ a ⟨B.root, i⟩ →
      Extends Φ ⟨B.root, i⟩ b → (ancOf Φ b).ncard ≤ fuel + (ancOf Φ ⟨B.root, i⟩).ncard →
      Extends Φ b (headWalk Φ a s H P V dom held id fuel B i) := by
  classical
  intro fuel
  induction fuel with
  | zero => ?_
  | succ k ih => ?_
  all_goals
    intro B i hB haB hBb hcount
    by_cases hr : B.root = b.root
    · have hbe : b = ⟨B.root, .pending⟩ := by
        obtain ⟨br, bs⟩ := b; simp only at hb hr; subst hb hr; rfl
      refine (hbe ▸ split_extends hB .pending i (fun h => (h rfl).elim) :
        Extends Φ b ⟨B.root, i⟩).trans (headWalk_extends a s H V P dom held _ B i hB)
    obtain ⟨st, C, hC, hbind, hst_i, hBst, hCb⟩ := child_on_path hRoot hB hb hBb hr
    have hBC : Extends Φ ⟨B.root, i⟩ ⟨C.root, .pending⟩ :=
      hBst.tail ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩
    have hFin : (ancOf Φ b).Finite := hTree.subset Set.inter_subset_left
    have hlt : (ancOf Φ ⟨B.root, i⟩).ncard < (ancOf Φ ⟨C.root, .pending⟩).ncard := by
      refine Set.ncard_lt_ncard (Set.ssubset_iff_exists.mpr ⟨ancOf_mono hBC, C,
        ⟨hC, .refl⟩, fun hCB => ?_⟩) (hFin.subset (ancOf_mono hCb))
      obtain ⟨D, hD, hDr, hle⟩ := slot_le_of_extends hRoot hCB.2 hC rfl
      obtain rfl := hRoot hD hB hDr
      exact absurd hbind.2.1 (not_lt_of_ge hle)
    have hle : (ancOf Φ ⟨C.root, .pending⟩).ncard ≤ (ancOf Φ b).ncard :=
      Set.ncard_le_ncard (ancOf_mono hCb) hFin
  · omega
  · let status := if i = .pending then chooseStatus Φ a s B H (P B) dom held id V else i
    have hstatus : status = st := by
      by_cases hi : i = .pending
      · subst hi
        simp only [status, ite_true]
        exact hStatus B hB C hC st hbind hCb haB
      · simp only [status, hi, ite_false]
        exact (hst_i hi).symm
    obtain ⟨hdom, hvia, hbeat⟩ := hWin B hB C hC st hbind hCb (haB.trans hBst)
    let score (C : Beacon n) := V.score (Extends Φ ⟨C.root, .pending⟩) true
    let eligible (C : Beacon n) := C ∈ Φ.tree ∧ dom ⟨C.root, .pending⟩ ∧
      ChildBinds B C status ∧ (B ∉ Φ.viableHeads ∨ C.slot = s ∨ V.participants.card < 2 * score C)
    rw [headWalk]
    change Extends Φ b
      (if h : ∃ C, eligible C ∧ ∀ D, eligible D → score D < score C ∨
          (score D = score C ∧ C.root ≤ D.root) then
        headWalk Φ a s H P V dom held id k h.choose .pending else ⟨B.root, status⟩)
    have hCel : eligible C := ⟨hC, hdom, hstatus ▸ hbind, hvia⟩
    have hwin : ∀ D, eligible D → D ≠ C → score D < score C := fun D hD hne =>
      hbeat D hD.1 hne hD.2.1 (hstatus ▸ hD.2.2.1) hD.2.2.2
    have hex : ∃ C, eligible C ∧ ∀ D, eligible D → score D < score C ∨
        (score D = score C ∧ C.root ≤ D.root) := by
      refine ⟨C, hCel, fun D hD => ?_⟩
      by_cases hDC : D = C
      · subst hDC; exact Or.inr ⟨rfl, le_rfl⟩
      · exact Or.inl (hwin D hD hDC)
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hch : hex.choose = C := by
      by_contra hne
      have hs := hex.choose_spec
      have h1 := hwin _ hs.1 hne
      rcases hs.2 C hCel with h2 | ⟨h2, -⟩ <;> omega
    rw [hch]
    exact ih C .pending hC ((haB.trans hBC)) hCb (by omega)

end Walk

/-- **The output head is at or above a PENDING node above the anchor** when the output walk
takes the node's branch at every beacon of the path from the anchor (`headWalk_reaches` with
the output walk's parameters). -/
theorem outputHead_extends_of_path {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree) {b : Node}
    (hb : b.status = .pending) (hab : Extends Φ (AC.anchor sp A Φ t) b)
    (hStatus : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ b → Extends Φ (AC.anchor sp A Φ t) ⟨B.root, .pending⟩ →
      chooseStatus Φ (AC.anchor sp A Φ t) (sp.slot t) B (AC.views sp A Φ t false)
        (AC.splitCount sp A Φ (sp.slot t) false B) (AC.domain sp A Φ Φ.tree) A.holds id
        (if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
          else AC.views sp A Φ t true) = st)
    (hWin : let W := if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
        else AC.views sp A Φ t true
      ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ b → Extends Φ (AC.anchor sp A Φ t) ⟨B.root, st⟩ →
      AC.domain sp A Φ Φ.tree ⟨C.root, .pending⟩ ∧ (B ∉ Φ.viableHeads ∨ C.slot = sp.slot t ∨
        W.participants.card < 2 * W.score (Extends Φ ⟨C.root, .pending⟩) true) ∧
      ∀ D ∈ Φ.tree, D ≠ C → AC.domain sp A Φ Φ.tree ⟨D.root, .pending⟩ → ChildBinds B D st →
        (B ∉ Φ.viableHeads ∨ D.slot = sp.slot t ∨
          W.participants.card < 2 * W.score (Extends Φ ⟨D.root, .pending⟩) true) →
        W.score (Extends Φ ⟨D.root, .pending⟩) true <
          W.score (Extends Φ ⟨C.root, .pending⟩) true) :
    Extends Φ b (AC.outputHead sp A Φ t) := by
  classical
  let a := AC.anchor sp A Φ t
  have ha : ∃ B ∈ Φ.tree, B.root = a.root := by
    rcases AC.anchor_cases (sp := sp) (A := A) (Φ := Φ) (t := t) with h | ⟨l, hl, h⟩
    · exact ⟨Φ.F, hF, by rw [show a = _ from h]⟩
    · obtain ⟨B, hB, hBr⟩ := AC.live_root hl
      exact ⟨B, hB, hBr.trans (congrArg Node.root h)⟩
  have hB : AC.beacon sp Φ a ∈ Φ.tree := by
    simp only [AC.beacon, dite_eq_left ha]
    exact ha.choose_spec.1
  have hr : (AC.beacon sp Φ a).root = a.root := by
    simp only [AC.beacon, dite_eq_left ha]
    exact ha.choose_spec.2
  have he : (⟨(AC.beacon sp Φ a).root, a.status⟩ : Node) = a := by
    rw [hr]
  have hw := headWalk_reaches hTree hRoot a (sp.slot t) (AC.views sp A Φ t false)
    (if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
      else (AC.views sp A Φ t true)) (AC.splitCount sp A Φ (sp.slot t) false)
    (AC.domain sp A Φ Φ.tree) A.holds hb hStatus hWin Φ.tree.ncard (AC.beacon sp Φ a) a.status hB
    (by rw [he]) (by rw [he]; exact hab)
    (le_add_right (Set.ncard_le_ncard Set.inter_subset_left hTree))
  exact hw

/-- **The output head is at or above a PENDING node comparable with the anchor**: below the
anchor it is below the output head (`outputHead_extends_anchor`); above the anchor the walk
conditions carry the output walk to it (`outputHead_extends_of_path`). -/
theorem outputHead_extends_of_comparable {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree) {b : Node}
    (hb : b.status = .pending)
    (hcmp : Extends Φ b (AC.anchor sp A Φ t) ∨ Extends Φ (AC.anchor sp A Φ t) b)
    (hStatus : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ b → Extends Φ (AC.anchor sp A Φ t) ⟨B.root, .pending⟩ →
      chooseStatus Φ (AC.anchor sp A Φ t) (sp.slot t) B (AC.views sp A Φ t false)
        (AC.splitCount sp A Φ (sp.slot t) false B) (AC.domain sp A Φ Φ.tree) A.holds id
        (if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
          else AC.views sp A Φ t true) = st)
    (hWin : let W := if sp.ts (sp.slot t) + 2 * sp.Δ ≤ t then A.headView Φ (sp.slot t) ⊤
        else AC.views sp A Φ t true
      ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st →
      Extends Φ ⟨C.root, .pending⟩ b → Extends Φ (AC.anchor sp A Φ t) ⟨B.root, st⟩ →
      AC.domain sp A Φ Φ.tree ⟨C.root, .pending⟩ ∧ (B ∉ Φ.viableHeads ∨ C.slot = sp.slot t ∨
        W.participants.card < 2 * W.score (Extends Φ ⟨C.root, .pending⟩) true) ∧
      ∀ D ∈ Φ.tree, D ≠ C → AC.domain sp A Φ Φ.tree ⟨D.root, .pending⟩ → ChildBinds B D st →
        (B ∉ Φ.viableHeads ∨ D.slot = sp.slot t ∨
          W.participants.card < 2 * W.score (Extends Φ ⟨D.root, .pending⟩) true) →
        W.score (Extends Φ ⟨D.root, .pending⟩) true <
          W.score (Extends Φ ⟨C.root, .pending⟩) true) :
    Extends Φ b (AC.outputHead sp A Φ t) :=
  hcmp.elim (fun h => h.trans (outputHead_extends_anchor hF))
    (fun h => outputHead_extends_of_path hTree hRoot hF hb h hStatus hWin)

end Consensus.EpbsGoldilocks

end
