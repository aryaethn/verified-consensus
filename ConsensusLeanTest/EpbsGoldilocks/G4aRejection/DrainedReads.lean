module
public import ConsensusLeanTest.EpbsGoldilocks.G4aRejection.FGWithhold

@[expose] public section

/-! # X4: FGWithhold at the G1/G3 read points under H4

H4 adds `FGDrained (s+1) u` to the G1 (`⟨B, FULL⟩`) and G3 (honest carrier `⟨C, PENDING⟩`)
persistence reads. These facts pin down what the drain leaves of the FGWithhold mechanisms.

* `drained_gap`: the reset lies after `resetCut = ts(slot(g)+3)` (F3, Goldilocks
  `cutZ_lt_reset_of_snapshot_at`), and `drainTime a ≤ s+1`, so `s ≥ slot(g) + 2k + 7`.
  `fgwithhold_not_drained`: FGWithhold's run (GST in slot 8, `s = 10`, `k = 2`) satisfies no
  drain premise, so its G1/G3 reads are outside H4's scope.
* `transition_h_le` (the no-rise step): one block raises the FG height by at most one. A sibling
  chain started from pre-reset blocks (height `≤ H_z`, F1) reaches `H_z + 1` only through a quorum
  at height `H_z + 1`, which needs honest targets for the sibling entry.
* `viable_of_height`: a line at height `≥ hmax` is viable whatever `J` is. With the held
  witness `W` (the reset signer's lock target, `σ.h = H_z + 1`) below `B` and `C`, a stale sibling
  capped at `H_z + 1` cannot evict either line.

The step left open is the sibling quorum at `H_z + 1`. It is excluded exactly when post-reset
honest targets at `H_z + 1` agree, which is (C-AC). (C-AC) currently fails through the
unresolved-FULL-vote gap (`CacWindow`, section `Camps`), so G1/G3 under H4 fall with it until the
gap is fixed. -/

namespace Consensus.EpbsGoldilocks.Test.G4aRejection.DrainedReads

open Goldilocks Goldilocks.FG

/-- The drain's slot order: reset after the snapshot, read slot after the drain time. -/
theorem drained_gap (sg sa s k : Nat) (hreset : sg + 3 ≤ sa) (hdrain : sa + 2 * k + 5 ≤ s + 1) :
    sg + 2 * k + 7 ≤ s := by omega

/-- FGWithhold's run (GST `35Δ`, in slot 8; `s = 10`; `k = 2`) admits no drain premise. -/
theorem fgwithhold_not_drained (sa : Nat) : ¬(8 + 3 ≤ sa ∧ sa + 2 * 2 + 5 ≤ 10 + 1) := by omega

variable {n : Nat}

theorem foldl_processAtt_h (σ : ChainState n) (l : List (Att n)) :
    (l.foldl ChainState.processAtt σ).h = σ.h := by
  induction l generalizing σ with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    unfold ChainState.processAtt
    dsimp only
    split <;> (try split) <;> (try split) <;> rfl

theorem finalizePrune_h (gp : FGParams) (σ : ChainState gp.n) : (gp.finalizePrune σ).h = σ.h := by
  unfold FGParams.finalizePrune
  dsimp only
  split <;> rfl

theorem heightEvents_h_le (gp : FGParams) (σ : ChainState gp.n) :
    (gp.heightEvents σ).h ≤ σ.h + 1 := by
  unfold FGParams.heightEvents
  dsimp only
  have := finalizePrune_h gp σ
  split
  · simp only [ChainState.advance]; omega
  · split
    · simp only [ChainState.advance]; omega
    · omega

/-- **No rise.** A block raises the FG height of its chain by at most one. -/
theorem transition_h_le (gp : FGParams) {σ σ' : ChainState gp.n} {B : FGBlock gp.n}
    (h : gp.stateTransition σ B = some σ') : σ'.h ≤ σ.h + 1 := by
  unfold FGParams.stateTransition at h
  split_ifs at h
  cases h
  have := heightEvents_h_le gp {B.atts.foldl ChainState.processAtt { σ with s := B.slot } with
    L := B.root}
  simpa [foldl_processAtt_h] using this

/-- A line at the store's top height is viable whatever the justification. -/
theorem viable_of_height {P : Params} {ACP : Type} (st : Store P ACP) (X : NodeBlock P ACP)
    (h : st.hmax ≤ (st.σ X.root).h) : st.IsViable X := Or.inl h

/-- The cap: a stale sibling at height `≤ H + 1` against a read line at height `≥ H + 1` leaves
the line viable, whatever `J` the sibling installs. -/
theorem stale_capped {P : Params} {ACP : Type} (st : Store P ACP) (X : NodeBlock P ACP) (H : Nat)
    (hmax : st.hmax ≤ H + 1) (hX : H + 1 ≤ (st.σ X.root).h) : st.IsViable X :=
  viable_of_height st X (hmax.trans hX)

end Consensus.EpbsGoldilocks.Test.G4aRejection.DrainedReads

end
