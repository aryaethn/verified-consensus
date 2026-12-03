module
public import ConsensusLean.Init
public import Mathlib.Order.Basic
import ConsensusLean.Lemmas.Tactic.Linarith

@[expose] public section

/-! # X4: conflicting honest locks after GST under (a′)

With fix (a′) (the optimistic 3/4 test counts resolved support only), the routes by which a
conflicting honest lock could persist after GST reduce to these counting and timing facts. The
X4 report has the stock Goldilocks comparison for each route.

* `relay_before_freeze`: an optimistic lock is written at `t < ts s + 2Δ`. Its resolved
  supporters, and the envelopes that resolve FULL targets, reach every honest node by
  `t + Δ − 1 < ts s + 3Δ = freeze (s+1)`. So the next unlock counts them
  (`CacWindow.unlock_dest_below` with `optimistic_supporters`).
* `no_conflicting_majorities`: two regular confirmations on conflicting targets at honest
  nodes would need disjoint supporter sets inside the votes both hold by the regular read
  (relay), each a strict majority of a participant count at least that common count. They cannot
  coexist.
* `fast_regular_cuts`: a regular fast lock (`c ≤ 2·score`) is a cutting set for the next unlock,
  as an optimistic one is. -/

namespace Consensus.EpbsGoldilocks.Test.G4aRejection.G4aPersistence

theorem relay_before_freeze (Δ ts t : Int) (ht : t < ts + 2 * Δ) :
    t + Δ - 1 < ts + 3 * Δ := by linarith

theorem no_conflicting_majorities (sx sy common pP pQ : Nat) (hdisj : sx + sy ≤ common)
    (hP : common ≤ pP) (hQ : common ≤ pQ) (hx : pP < 2 * sx) (hy : pQ < 2 * sy) : False := by
  omega

theorem fast_regular_cuts (c score : Nat) (h : c ≤ 2 * score) : ¬ 2 * score < c := by omega

end Consensus.EpbsGoldilocks.Test.G4aRejection.G4aPersistence

end
