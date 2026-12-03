module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel

/-! # Refined provenance of honest fast locks (`RefinedCountedBefore`)

The refined form of `FastLockCounted` (OnCarrier.lean), for the lock family `HonestFastLock r σ`
of Joint.lean: a fast lock held by an honest node at cut `n` has an honest block at its root and
an honest counted ballot of its slot, emitted at an event before `n`, whose target refines the
lock's target (`RunExtends`, statuses kept).

Route, as `countedAt_atCut` (OnCarrier.lean) with refined ancestry in the node's store tree in
place of beacon ancestry:

* one event (`fast_lock_step_refined`): a fast lock after the event is an old fast lock of the
  same slot moved to a refined ancestor (`live`, `unlock`; the `⟨F, PENDING⟩` fallback included,
  since `unlock` moves live locks only), or a new write whose counted signers are half of the
  slot's committee, each with a pool ballot of the slot whose target refines the lock's target
  (`Confirmation.actual` counts ballots extending the selected node);
* a pool ballot of a signer honest at the cut was emitted by its signer at an earlier event
  (`emittedBefore_of_pool`, the indexed form of `pool_ballot_honest`);
* refined ancestry in a store moves to later stores and to the honest blocks (`extends_mono`:
  `RefinedEdge` reads only tree membership);
* the committee fault bound (`CommitteeHonestHalf`) leaves an honest counted signer. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Refined ancestry grows with the tree. -/
theorem extends_mono {n : Nat} {Φ Ψ : Frame n} (h : Φ.tree ⊆ Ψ.tree) {x y : Node}
    (hx : Extends Φ x y) : Extends Ψ x y := by
  induction hx with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨B, hB, hBr, he⟩ := he
    refine ih.tail ⟨B, h hB, hBr, ?_⟩
    rcases he with he | ⟨hp, C, hC, hCr, hb⟩
    · exact Or.inl he
    · exact Or.inr ⟨hp, C, h hC, hCr, hb⟩

/-- Refined ancestry in the store of `v` at cut `i`. -/
def StoreExtends (r : (epbsSystem ep V).Run) (v : V) (i : Nat) (x y : Node) : Prop :=
  let st := (Reads.atCut r v i).node.fg
  Extends ⟨st.tree, st.F, ∅⟩ x y

theorem storeExtends_iff {v : V} {i : Nat} {x y : Node} :
    StoreExtends r v i x y ↔ Extends ⟨(Reads.atCut r v i).node.fg.tree,
      (Reads.atCut r v i).node.fg.F, ∅⟩ x y := Iff.rfl

/- `fast_lock_step_refined` plan: as `fast_lock_step` (OnCarrier.lean), by `nodeStepOn_succ`
(guard `True`), with refined `Extends` in the erased frame read back into the store tree instead of
beacon ancestry. Old locks: `live` takes the deepest domain node extending the old target, `unlock`
the deepest node extending it (or `⟨F, PENDING⟩`, an ancestor of every live target in the frame).
New locks: `optimistic` counts `Confirmation.actual Φ V x`, ballots of the headView extending `x`
(3c ≤ 4|S|); `regular`'s `f` counts `V.score (Extends Φ y)` (c ≤ 2|S|). -/

/-- **One event's fast locks, refined.** After event `j`, a fast lock of `v` has a store block at
its root, and is an old fast lock of the same slot moved to a refined ancestor, or a new write
whose counted signers are half of the slot's committee, each holding a pool ballot of the slot
whose target refines the lock's target. -/
theorem fast_lock_step_refined (hv : (epbsSystem ep V).Valid r) (v : V) {j : Nat}
    (hj : j < r.2.events.length) {l : Lock}
    (hl : l ∈ (Reads.atCut r v (j + 1)).node.ac.locks) (hf : l.fast = true) :
    (∃ R ∈ (Reads.atCut r v (j + 1)).node.fg.tree, R.root = l.target.root) ∧
    ((∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.fast = true ∧ l₀.slot = l.slot ∧
      StoreExtends r v (j + 1) l.target l₀.target) ∨
    ∃ S : Finset (Fin (Fintype.card V)), S ⊆ r.2.sel (.c1 l.slot) ∧
      min (Fintype.card V) ep.headSeats ≤ 2 * S.card ∧
      ∀ k ∈ S, ∃ a : HeadVote (Fintype.card V), ∃ u, a.signer = k ∧ a.slot = l.slot ∧
        (a, u) ∈ (Reads.atCut r v (j + 1)).node.ac.heads ∧
        StoreExtends r v (j + 1) l.target a.target) := by
  sorry

/- `emittedBefore_of_pool` plan: the indexed form of `pool_ballot_honest` (OnCarrier.lean). A
foreign pool ballot is backed by a signed object released by its honest signer at an event before
the cut (`signed_part_released`), whose outbox entry came from a `tryHead` emission at or before
that event (the relation `E` of `honestBallot_of_releasedOrOwn`'s plan, with its event index); an
own pool ballot entered the pool from `tryHead` at an event before the cut. -/

/-- **A pool ballot of a signer honest at the cut was emitted before the cut.** -/
theorem emittedBefore_of_pool (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat}
    (hi : i ≤ r.2.events.length) {a : HeadVote (Fintype.card V)} {u : Time}
    (ha : (a, u) ∈ (Reads.atCut r v i).node.ac.heads)
    (hk : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime i)) :
    ∃ j < i, EmittedAt r a j := by
  sorry

/-- Store-level refined provenance of a lock at cut `i`. -/
private def RefinedCountedAt (r : (epbsSystem ep V).Run) (v : V) (i : Nat) (l : Lock) : Prop :=
  (∃ R ∈ (Reads.atCut r v i).node.fg.tree, R.root = l.target.root) ∧
  ∃ τ, ∃ S : Finset (Fin (Fintype.card V)), S ⊆ r.2.sel (.c1 l.slot) ∧
    min (Fintype.card V) ep.headSeats ≤ 2 * S.card ∧
    ∀ k ∈ S, r.2.point.HonestAt (r.2.key k) τ →
      ∃ a j, j < i ∧ EmittedAt r a j ∧ a.signer = k ∧ a.slot = l.slot ∧
        StoreExtends r v i l.target a.target

private theorem storeExtends_succ (v : V) {j : Nat} (hj : j < r.2.events.length) {x y : Node}
    (h : StoreExtends r v j x y) : StoreExtends r v (j + 1) x y :=
  extends_mono (store_tree_mono_atCut r v hj) h

private theorem refinedCountedAt_atCut (hv : (epbsSystem ep V).Valid r) (v : V) :
    ∀ i, i ≤ r.2.events.length → ∀ l ∈ (Reads.atCut r v i).node.ac.locks,
      l.fast = true → RefinedCountedAt r v i l := by
  intro i
  induction i with
  | zero =>
    intro _ l hl
    have h0 : (Reads.atCut r v 0).node.ac.locks = [] := rfl
    rw [h0] at hl
    cases hl
  | succ j ih =>
    intro hj l hl hf
    have hjl : j < r.2.events.length := hj
    obtain ⟨hroot, hstep⟩ := fast_lock_step_refined hv v hjl hl hf
    refine ⟨hroot, ?_⟩
    rcases hstep with ⟨l₀, hl₀, hf₀, hs₀, hll₀⟩ | ⟨S, hSK, hc, hS⟩
    · obtain ⟨-, τ, S, hSK, hc, hS⟩ := ih hjl.le l₀ hl₀ hf₀
      refine ⟨τ, S, hs₀ ▸ hSK, hc, fun k hk hkh => ?_⟩
      obtain ⟨a, j', hj', ha, has, hasl, hext⟩ := hS k hk hkh
      exact ⟨a, j', by omega, ha, has, hasl.trans hs₀,
        Relation.ReflTransGen.trans hll₀ (storeExtends_succ v hjl hext)⟩
    · refine ⟨r.2.cutTime (j + 1), S, hSK, hc, fun k hk hkh => ?_⟩
      obtain ⟨a, u, rfl, has, ha, hext⟩ := hS k hk
      obtain ⟨j', hj', he⟩ := emittedBefore_of_pool hv hj ha hkh
      exact ⟨a, j', hj', he, rfl, has, hext⟩

/-- **`RefinedCountedBefore` for the honest fast locks**, from the committee fault bound. -/
theorem refinedCountedBefore_of_run (hv : (epbsSystem ep V).Valid r) {σ : Nat}
    (hF : CommitteeHonestHalf r σ) : RefinedCountedBefore r (HonestFastLock r σ) := by
  rw [refinedCountedBefore_iff]
  intro l n hln
  obtain ⟨hn, v, hvn, hl, hf, hσ⟩ := honestFastLock_iff.mp hln
  obtain ⟨⟨R, hR, hRr⟩, τ, S, hSK, hc, hS⟩ := refinedCountedAt_atCut hv v n hn l hl hf
  have hsub := store_subset_honestBlocks hv hn hvn
  classical
  have hF' : 2 * (r.2.sel (.c1 l.slot) ∩ (r.2.sel (.c1 l.slot)).filter
      (fun k => ¬ r.2.point.HonestAt (r.2.key k) τ)).card <
      min (Fintype.card V) ep.headSeats := by
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    exact committeeHonestHalf_iff.mp hF l.slot hσ _
  obtain ⟨k₀, hk₀, hk₀F⟩ := Compat.half_quorum_honest hSK hc hF'
  have hkh : r.2.point.HonestAt (r.2.key k₀) τ := by
    by_contra h
    exact hk₀F (Finset.mem_filter.mpr ⟨hSK hk₀, h⟩)
  obtain ⟨a, j, hj, ha, -, has, hext⟩ := hS k₀ hk₀ hkh
  exact ⟨⟨R, hsub hR, hRr⟩, a, j, hj, ha, has, R, hsub hR,
    extends_mono (Ψ := ⟨HonestBlocks r, R, ∅⟩) hsub hext⟩

end Consensus.EpbsGoldilocks

end
