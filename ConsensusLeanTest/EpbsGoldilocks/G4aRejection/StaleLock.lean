module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC

@[expose] public section

/-! # X4 (iii): a pre-GST optimistic lock cannot reach the stock heal point

Every lock the AC writes at slot `s` (optimistic `fastExpiry`, regular fast `fastExpiry`, regular
non-fast `s + k`) expires by slot `s + k` (`fastExpiry_le`), and `live` drops every lock whose
expiry is before the current slot (`live_eq_nil`), so the anchor returns to `(F, PENDING)`
(`anchor_eq_root`). A lock written before GST is therefore gone by
`GST + 4(k+1)Δ`, below the stock heal point `GST + (40k + 28·timeout + 44X + 75)Δ`.

Restarts keep locks, but `live` reads the expiry, not the restart. A FULL lock whose payload the
reader does not hold is retargeted by `live` to an ancestor in the domain (the status is never
kept without the payload), so it does not outlive its expiry either. Locks renewed after GST need
post-GST batches; that is the reset obligation (HR-a), not a stale lock. -/

namespace Consensus.EpbsGoldilocks.Test.G4aRejection.StaleLock

open Goldilocks.AC (ACParams)

variable (sp : ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time)

/-- A fast lock written at slot `s` expires by `s + k`. -/
theorem fastExpiry_le (s : Nat) : AC.fastExpiry sp A Φ t s ≤ s + sp.k :=
  min_le_left _ _

/-- After every stored expiry, no lock is live. -/
theorem live_eq_nil (h : ∀ l ∈ A.locks, l.expiry < sp.slot t) : AC.live sp A Φ t = [] := by
  unfold AC.live
  rw [List.filterMap_eq_nil_iff]
  intro l hl
  simp [Nat.not_le.2 (h l hl)]

/-- Without a live lock the anchor is the finalized root, whatever records the node holds. -/
theorem anchor_eq_root (h : ∀ l ∈ A.locks, l.expiry < sp.slot t) :
    AC.anchor sp A Φ t = ⟨Φ.F.root, .pending⟩ := by
  unfold AC.anchor
  rw [live_eq_nil sp A Φ t h]
  simp [Confirmation.deepest]

end Consensus.EpbsGoldilocks.Test.G4aRejection.StaleLock

end
