module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks

/-! # The cast anchor below a node, from effective lock targets

`extends_anchor_unlock_below` asks every unexpired rooted stored lock's raw target to lie below
`y`. The anchor only reads the locks' live clips (`live`: the deepest walk-domain node below the
raw target), so it suffices that every such clip lies below `y`
(`extends_anchor_unlock_below_of_clip`). For the effective target (`effTarget`): a clip below an
EMPTY raw target `⟨B, EMPTY⟩` is that target or lies below `⟨B, PENDING⟩`
(`extends_split_cases`), so the effective target below `y`, together with the raw target below
`y` whenever the raw target is itself in the walk domain, gives every clip below `y`
(`extends_anchor_unlock_below_eff`, and its cast form `walk_anchor_below_eff`). The second
conjunct is needed: a demoted lock's raw target can be in a later caster's walk domain, and then
the live clip keeps it. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- A node below a split node `⟨R, s⟩` (`s` not PENDING) is that node or lies below
`⟨R, PENDING⟩`. -/
theorem extends_split_cases {n : Nat} {Φ : Frame n} {x : Node} {R : Nat} {s : Status}
    (hs : s ≠ .pending) (h : Extends Φ x ⟨R, s⟩) :
    x = ⟨R, s⟩ ∨ Extends Φ x ⟨R, .pending⟩ := by
  rcases Relation.ReflTransGen.cases_tail h with he | ⟨c, hxc, hc⟩
  · exact Or.inl he.symm
  obtain ⟨B, -, hBc, hcase⟩ := hc
  rcases hcase with ⟨hcp, hR, -⟩ | ⟨hp, -⟩
  · right
    have : c = ⟨R, .pending⟩ := by
      cases c
      simp only at hcp hBc hR
      simp only [Node.mk.injEq]
      exact ⟨hBc.symm.trans hR.symm, hcp⟩
    rw [← this]; exact hxc
  · exact (hs hp).elim

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- **The anchor after `unlock` is below `y` when every live clip of a stored lock is**: every
walk-domain node below an unexpired rooted stored lock's target is below `y`. -/
theorem extends_anchor_unlock_below_of_clip {V : Declaration sp.n Node} {batch : Nat} {y : Node}
    (hFy : Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (hlocks : ∀ l ∈ A.locks, sp.slot t ≤ l.expiry → (∃ B ∈ Φ.tree, B.root = l.target.root) →
      ∀ x, domain sp A Φ Φ.tree x → Extends Φ x l.target → Extends Φ x y) :
    Extends Φ (anchor sp (unlock sp A Φ t V batch) Φ t) y := by
  rcases anchor_cases (sp := sp) (A := unlock sp A Φ t V batch) (Φ := Φ) (t := t) with
    ha | ⟨k, hk, ha⟩
  · rw [ha]; exact hFy
  rw [← ha]
  obtain ⟨k₀, hk₀, -, -, -, -, -, -, hkk₀⟩ := mem_live hk
  obtain ⟨k₁, hk₁, -, -, -, hsame, hmove⟩ := unlock_locks hk₀
  obtain ⟨l, hl, he, hr, -, -, -, hdom, hk₁l⟩ := mem_live hk₁
  have h₁ : Extends Φ k₁.target y := hlocks l hl he hr _ hdom hk₁l
  have h₀ : Extends Φ k₀.target y := by
    by_cases hs : batch ≤ k₁.slot
    · rw [hsame hs]; exact h₁
    · rcases hmove (by omega) with h | ⟨x, hx, -, hxk, -⟩
      · rw [h]; exact hFy
      · rw [hx]; exact hxk.trans h₁
  exact hkk₀.trans h₀

end AC

variable {r : (epbsSystem ep V).Run}

/-- **Live clips below `y` from effective targets**: a walk-domain node below a lock's raw
target is below `y` when the effective target is, and the raw target is whenever it is in the
walk domain. -/
theorem clip_below_of_eff {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n}
    {l : Lock} {y : Node} (heff : Extends Φ (effTarget r l) y)
    (hraw : AC.domain sp A Φ Φ.tree l.target → Extends Φ l.target y) {x : Node}
    (hx : AC.domain sp A Φ Φ.tree x) (hxl : Extends Φ x l.target) : Extends Φ x y := by
  rcases effTarget_cases (r := r) (l := l) with h | ⟨h, hs⟩
  · rw [h] at heff; exact hxl.trans heff
  have ht : l.target = ⟨l.target.root, .empty⟩ := by rw [← hs]
  have hxl' : Extends Φ x ⟨l.target.root, .empty⟩ := ht ▸ hxl
  rcases extends_split_cases (by decide) hxl' with hxe | hxp
  · rw [hxe, ← ht]
    exact hraw (by rw [ht, ← hxe]; exact hx)
  · rw [h] at heff; exact hxp.trans heff

/-- **The anchor after `unlock` is below `y`, from effective targets** (`clip_below_of_eff`). -/
theorem extends_anchor_unlock_below_eff {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {D : Declaration sp.n Node} {batch : Nat} {y : Node}
    (hFy : Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (hlocks : ∀ l ∈ A.locks, sp.slot t ≤ l.expiry → (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ (effTarget r l) y ∧ (AC.domain sp A Φ Φ.tree l.target → Extends Φ l.target y)) :
    Extends Φ (AC.anchor sp (AC.unlock sp A Φ t D batch) Φ t) y :=
  AC.extends_anchor_unlock_below_of_clip hFy fun l hl he hr _ hx hxl =>
    clip_below_of_eff (hlocks l hl he hr).1 (hlocks l hl he hr).2 hx hxl

/-- **The recorded cast anchor is below `y`, from effective targets** (`walk_anchor_below` with
`extends_anchor_unlock_below_eff`). -/
theorem walk_anchor_below_eff {sp : Goldilocks.AC.ACParams} {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hq : q.walkDomain = some (aq, dq)) {y : Node}
    (hFy : Extends q.frame ⟨q.frame.F.root, .pending⟩ y)
    (hlocks : ∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry →
      (∃ B ∈ q.frame.tree, B.root = l.target.root) →
      Extends q.frame (effTarget r l) y ∧
        (AC.domain sp A q.frame q.frame.tree l.target → Extends q.frame l.target y)) :
    Extends q.frame aq y := by
  rw [walkInput_anchor hA hq]
  exact extends_anchor_unlock_below_eff hFy hlocks

end Consensus.EpbsGoldilocks

end
