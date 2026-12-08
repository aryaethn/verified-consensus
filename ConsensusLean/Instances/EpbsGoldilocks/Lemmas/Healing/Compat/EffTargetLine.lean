module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # Effective lock targets along raw ancestry

A node below a split node `⟨R, s⟩` (`s` not PENDING) is that node or lies below `⟨R, PENDING⟩`
(`extends_split_cases`). The effective target reads only the lock's slot and target
(`effTarget_congr`), so it moves down with the raw target among locks of one slot
(`effTarget_extends_of_below`). -/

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

variable {r : (epbsSystem ep V).Run}

/-- The effective target reads only the lock's slot and target. -/
theorem effTarget_congr {l l' : Lock} (hs : l.slot = l'.slot) (ht : l.target = l'.target) :
    effTarget r l = effTarget r l' := by
  classical
  have h : SupportersChoseTarget r l ↔ SupportersChoseTarget r l' := by
    simp only [supportersChoseTarget_iff, exactTargetBallot_iff, hs, ht]
  simp only [effTarget_def, h, ht]

/-- **Effective targets move down with raw targets of the same slot**: if `l`'s raw target is
below `l₁`'s, of the same slot, every node above `l₁`'s effective target is above `l`'s. When
`l₁` is demoted to `⟨B, PENDING⟩`, `l`'s raw target is `⟨B, EMPTY⟩` itself (then `l` is demoted
the same way, `effTarget_congr`) or below `⟨B, PENDING⟩` (`extends_split_cases`). -/
theorem effTarget_extends_of_below {n : Nat} {Φ : Frame n} {l l₁ : Lock}
    (hs : l.slot = l₁.slot) (hll : Extends Φ l.target l₁.target)
    (hR : ∃ B ∈ Φ.tree, B.root = l₁.target.root) {z : Node}
    (h : Extends Φ (effTarget r l₁) z) : Extends Φ (effTarget r l) z := by
  obtain ⟨B, hB, hBr⟩ := root_of_extends_left hR hll
  have hl := effTarget_extends (r := r) (l := l) hB hBr
  rcases effTarget_cases (r := r) (l := l₁) with h1 | ⟨h1, hst⟩
  · rw [h1] at h; exact hl.trans (hll.trans h)
  have ht : l₁.target = ⟨l₁.target.root, .empty⟩ := by rw [← hst]
  have hll' : Extends Φ l.target ⟨l₁.target.root, .empty⟩ := ht ▸ hll
  rcases extends_split_cases (by decide) hll' with he | hp
  · rw [effTarget_congr hs (he.trans ht.symm)]; exact h
  · rw [h1] at h; exact hl.trans (hp.trans h)


end Consensus.EpbsGoldilocks

end
