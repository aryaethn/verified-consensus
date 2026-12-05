module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # Live locks are stable under re-application

Moving stored locks to their deepest domain ancestors (`AC.live`) is idempotent: a live target is
already in the domain and is the deepest domain node below itself. The anchor reads only the set
of live targets. So re-running an AC step that rewrites the locks as `x :: live` leaves the set of
live locks, and hence the anchor, unchanged. Used for the final own-record suffix of an event. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {Φ : Frame sp.n} {t : Time}

/-- The anchor reads only which nodes are live targets. -/
theorem anchor_congr {A B : State sp.n}
    (h : ∀ x, (∃ l ∈ live sp A Φ t, l.target = x) ↔ (∃ l ∈ live sp B Φ t, l.target = x)) :
    anchor sp A Φ t = anchor sp B Φ t := by
  unfold anchor
  congr 2
  funext x
  exact propext (h x)

/-- Live locks read the stored locks and the held envelopes and samples, but nothing else. -/
theorem live_congr {A B : State sp.n} (hl : B.locks = A.locks) (hh : B.holds = A.holds)
    (hs : B.sampled = A.sampled) : live sp B Φ t = live sp A Φ t := by
  have hd : domain sp B Φ Φ.tree = domain sp A Φ Φ.tree := by
    funext x
    unfold domain
    rw [hh, hs]
  unfold live
  rw [hl, hd]

variable (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
include hTree hRoot

/-- **Live locks are fixed by `live`.** Re-moving the live locks of a state (with the same held
envelopes and samples) gives the same locks. -/
theorem live_of_live {A B : State sp.n} (hl : B.locks = live sp A Φ t) (hh : B.holds = A.holds)
    (hs : B.sampled = A.sampled) : live sp B Φ t = live sp A Φ t := by
  classical
  have hd : domain sp B Φ Φ.tree = domain sp A Φ Φ.tree := by
    funext x
    unfold domain
    rw [hh, hs]
  have hfix : ∀ l ∈ live sp A Φ t,
      Confirmation.deepest Φ (fun x => domain sp A Φ Φ.tree x ∧ Extends Φ x l.target) =
        some l.target := by
    intro l hl'
    obtain ⟨-, -, -, -, -, -, -, hdom, -⟩ := mem_live hl'
    refine Confirmation.deepest_eq_of_top hTree hRoot ⟨hdom, .refl⟩ (fun y hy => hy.2) ?_
    rintro y ⟨⟨C, hC, hr, -⟩, -⟩
    exact ⟨C, hC.1, hr⟩
  have hmem : ∀ l ∈ live sp A Φ t, sp.slot t ≤ l.expiry ∧ ∃ C ∈ Φ.tree, C.root = l.target.root :=
    fun l hl' => ⟨by obtain ⟨l₀, -, he, -, -, -, hx, -⟩ := mem_live hl'; rw [hx]; exact he,
      live_root hl'⟩
  have key : ∀ (F : Lock → Option Lock) (L : List Lock), (∀ l ∈ L, F l = some l) →
      L.filterMap F = L := by
    intro F L hF
    induction L with
    | nil => rfl
    | cons l ls ih =>
      rw [List.filterMap_cons, hF l List.mem_cons_self]
      exact congrArg _ (ih fun l h => hF l (List.mem_cons_of_mem _ h))
  conv_lhs => unfold live; rw [hl, hd]
  apply key
  intro l hl'
  rw [ite_eq_left_of_eq_true _ _ (eq_true (hmem l hl')), hfix l hl']
  rfl

end Consensus.EpbsGoldilocks.AC

end
