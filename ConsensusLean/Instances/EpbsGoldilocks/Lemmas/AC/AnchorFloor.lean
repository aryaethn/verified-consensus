module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks

/-! # Provenance of the post-unlock voter anchor -/

public section

namespace Consensus.EpbsGoldilocks

/-- Trace the voter anchor through re-clipping, unlock and the initial clipping
to its actual stored lock. Unlock can also move the lock to the finalized floor. -/
theorem opening_anchor_floor_or_source {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time}
    (hfloor : ∀ x : Node, (∃ B ∈ Φ.tree, B.root = x.root) →
      Extends Φ ⟨Φ.F.root, .pending⟩ x) :
    let a := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t false)) Φ t
    a = ⟨Φ.F.root, .pending⟩ ∨ ∃ l ∈ A.locks, sp.slot t ≤ l.expiry ∧ Extends Φ a l.target := by
  intro a
  rcases AC.anchor_cases (A := AC.unlock sp A Φ t (AC.views sp A Φ t false)) with ha | ⟨l, hl, ha⟩
  · exact Or.inl ha
  obtain ⟨m, hm, -, -, -, -, -, -, hlm⟩ := AC.mem_live hl
  obtain ⟨k, hk, hmk⟩ := AC.unlock_target hm
  obtain ⟨l₀, hl₀, hle, -, -, -, -, -, hkl⟩ := AC.mem_live hk
  rw [ha] at hlm
  refine Or.inr ⟨l₀, hl₀, hle, hlm.trans (?_ : Extends Φ m.target k.target) |>.trans hkl⟩
  exact hmk.elim (fun h => h ▸ hfloor k.target (AC.live_root hk)) id

end Consensus.EpbsGoldilocks

end
