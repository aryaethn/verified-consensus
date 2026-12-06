module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares

/-! # The domain input of an optimistic write (`WriteDomain`)

Before its HEAD deadline, a node outside the slot's committee clips its locks to its domain
(`AC.tryHead`'s `¬ mayHead` branch). An optimistic selection `x` made strictly before the
deadline is below a current-slot block `C` named by an honest early ballot; if `C` is in the
call's viable tree, then so are `x`'s block and the child binding `x`'s status on the way to
`C`, so `x` is in the domain (`AC.domain_of_viable_above`), given the sample of a FULL `x`. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n}

/-- **A node below a viable block is in the domain.** In a frame whose tree lies above the
finalized block, a node `x` below the PENDING node of a block `C` of the viable tree is in the
domain: its block is in the viable tree, and a non-PENDING `x` continues to a child on the way
to `C` that binds its status. A FULL `x` needs its block's payload ready. -/
theorem domain_of_viable_above (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hanch : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B) {C : Beacon sp.n} (hC : C ∈ Φ.viableTree Φ.tree)
    {x : Node} (hxC : Extends Φ x ⟨C.root, .pending⟩)
    (hready : x.status = .full → ∀ B ∈ Φ.tree, B.root = x.root →
      ReadyPayload B A.holds A.sampled id) :
    domain sp A Φ Φ.tree x := by
  obtain ⟨hCt, -, W, hWt, hW, hCW⟩ := hC
  -- a block of the tree below `C` is in the viable tree
  have below {X : Beacon sp.n} (hX : X ∈ Φ.tree) {i : Status}
      (hXC : Extends Φ ⟨X.root, i⟩ ⟨C.root, .pending⟩) : X ∈ Φ.viableTree Φ.tree := by
    obtain ⟨C', hC', hC'r, hXC'⟩ := anc_of_extends hRoot hX hXC
    obtain rfl : C' = C := hRoot hC' hCt hC'r
    exact ⟨hX, hanch X hX, W, hWt, hW, hXC'.trans hCW⟩
  -- `x`'s block
  have hxroot : ∃ B ∈ Φ.tree, B.root = x.root := by
    rcases hxC.cases_head with h | ⟨w, ⟨B, hB, hBr, -⟩, -⟩
    · exact ⟨C, hCt, by rw [h]⟩
    · exact ⟨B, hB, hBr⟩
  obtain ⟨B, hB, hBr⟩ := hxroot
  have hxe : x = ⟨B.root, x.status⟩ := by
    cases x; simp only [Node.mk.injEq, and_true]; exact hBr.symm
  have hBv : B ∈ Φ.viableTree Φ.tree := below hB (hxe ▸ hxC)
  by_cases hp : x.status = .pending
  · exact ⟨B, hBv, hBr, Or.inl hp⟩
  refine ⟨B, hBv, hBr, Or.inr ⟨fun hf => hready hf B hB hBr, ?_⟩⟩
  -- a non-PENDING `x` steps to a child binding its status, on the way to `C`
  rcases hxC.cases_head with h | ⟨w, ⟨B₀, hB₀, hB₀r, h1 | ⟨hwp, C₁, hC₁, hC₁r, hbind⟩⟩, hwC⟩
  · exact (hp (by rw [h])).elim
  · exact (hp h1.1).elim
  obtain rfl : B₀ = B := hRoot hB₀ hB (hB₀r.trans hBr.symm)
  have hwe : w = ⟨C₁.root, .pending⟩ := by
    cases w; simp only [Node.mk.injEq]; exact ⟨hC₁r.symm, hwp⟩
  exact Or.inr ⟨C₁, below hC₁ (hwe ▸ hwC), hbind⟩

end Consensus.EpbsGoldilocks.AC


namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input (P2): the write's node sees `x` below a viable block.** In `v`'s event `a`,
from the AC entry `p` on, every entry whose node may not HEAD in the slot, strictly before the
HEAD deadline and before its vote, has `x` below the PENDING node of a block of its erased
frame's viable tree. -/
def WriteLineViable (r : (epbsSystem ep V).Run) (v : V) (a p : Nat) (x : Node) : Prop :=
  ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
    (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
    (∃ X ∈ (eraseFrame ℓ'.frame).tree,
      (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧ X.root = x.root) →
    ¬ e'.acPre.mayHead ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) →
    AC.joined (Family.params (Reads.atCut r v a)) (eraseState e'.acPre) (evtTime r a) →
    evtTime r a < (Family.params (Reads.atCut r v a)).ts
      ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
      (Family.params (Reads.atCut r v a)).Δ →
    e'.acPre.voted ≠ (Family.params (Reads.atCut r v a)).slot (evtTime r a) →
    ∃ C ∈ (eraseFrame ℓ'.frame).viableTree (eraseFrame ℓ'.frame).tree,
      Extends (eraseFrame ℓ'.frame) x ⟨C.root, .pending⟩

theorem writeLineViable_iff {v : V} {a p : Nat} {x : Node} : WriteLineViable r v a p x ↔
    ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
      (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
      (∃ X ∈ (eraseFrame ℓ'.frame).tree,
        (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F X ∧ X.root = x.root) →
      ¬ e'.acPre.mayHead ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) →
      AC.joined (Family.params (Reads.atCut r v a)) (eraseState e'.acPre) (evtTime r a) →
      evtTime r a < (Family.params (Reads.atCut r v a)).ts
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
        (Family.params (Reads.atCut r v a)).Δ →
      e'.acPre.voted ≠ (Family.params (Reads.atCut r v a)).slot (evtTime r a) →
      ∃ C ∈ (eraseFrame ℓ'.frame).viableTree (eraseFrame ℓ'.frame).tree,
        Extends (eraseFrame ℓ'.frame) x ⟨C.root, .pending⟩ :=
  Iff.rfl

/-- **`WriteDomain` from the viable line.** At each such entry, `x` is below a viable block of
the call frame, so it is in the domain (`AC.domain_of_viable_above`). A FULL `x` strictly below
that block's PENDING node leaves by a FULL edge of the replayed store, so its payload is ready
in the call's pre-state (`armed_call_ready_below`), and in every payload-grown state. -/
theorem writeDomain_of_lineViable (hv : (epbsSystem ep V).Valid r) {v : V} {a p : Nat}
    {x : Node} (hL : WriteLineViable r v a p x) : WriteDomain r v a p x := by
  rw [writeDomain_iff]
  intro p' e' ℓ' hpp he hc hX hm hj hlt hvot A' hA'
  obtain ⟨C, hC, hxC⟩ := hL p' e' ℓ' hpp he hc hX hm hj hlt hvot
  have hr := reachable_fgBeforeCall (r := r) v a p'
  have hf : ℓ'.frame = (fgBeforeCall r v a p').toFrame := acCall_frame_eq_replay he hc
  have hRoot : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root)
      (eraseFrame ℓ'.frame).tree := by
    rw [hf]; exact AC.erase_injOn hr
  have hanch : ∀ B ∈ (eraseFrame ℓ'.frame).tree,
      (eraseFrame ℓ'.frame).Anc (eraseFrame ℓ'.frame).F B := by
    rw [hf]
    rintro _ ⟨X, hX, rfl⟩
    exact anc_erase (Goldilocks.Anc.restrict .refl hX.2)
  refine AC.domain_of_viable_above hRoot hanch hC hxC fun hfull B hB hBr => ?_
  have hne : x ≠ ⟨C.root, .pending⟩ := fun h => by rw [h] at hfull; cases hfull
  have hxe : (⟨B.root, .full⟩ : Node) = x := by
    cases x; simp only [Node.mk.injEq] at hfull ⊢; exact ⟨hBr, hfull.symm⟩
  have hready := armed_call_ready_below hv he hc hxC hne B hB (hxe ▸ .refl)
  exact readyPayload_mono hready (AC.growsPayload_iff.mp hA').1 (AC.growsPayload_iff.mp hA').2


/-- **Named input (P2, viability): the early-voted block stays viable at the write's node.** In
`v`'s event `a`, from the AC entry `p` on, every entry whose node may not HEAD in the slot,
joined, strictly before the HEAD deadline and before its vote, has a block of root `C.root` in
its erased frame's viable tree, and `x`'s block in that frame. -/
def WriteBlockViable (r : (epbsSystem ep V).Run) (v : V) (a p : Nat) (x : Node)
    (C : Beacon (Fintype.card V)) : Prop :=
  ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
    (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
    ¬ e'.acPre.mayHead ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) →
    AC.joined (Family.params (Reads.atCut r v a)) (eraseState e'.acPre) (evtTime r a) →
    evtTime r a < (Family.params (Reads.atCut r v a)).ts
      ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
      (Family.params (Reads.atCut r v a)).Δ →
    e'.acPre.voted ≠ (Family.params (Reads.atCut r v a)).slot (evtTime r a) →
    (∃ D ∈ (eraseFrame ℓ'.frame).viableTree (eraseFrame ℓ'.frame).tree, D.root = C.root) ∧
      ∃ X ∈ (eraseFrame ℓ'.frame).tree, X.root = x.root

theorem writeBlockViable_iff {v : V} {a p : Nat} {x : Node} {C : Beacon (Fintype.card V)} :
    WriteBlockViable r v a p x C ↔
    ∀ p' (e' : LogEntry (Family.params (Reads.atCut r v a))) ℓ', p ≤ p' →
      (eventLog r v a)[p']? = some e' → e'.cut = .ac ℓ' →
      ¬ e'.acPre.mayHead ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) →
      AC.joined (Family.params (Reads.atCut r v a)) (eraseState e'.acPre) (evtTime r a) →
      evtTime r a < (Family.params (Reads.atCut r v a)).ts
        ((Family.params (Reads.atCut r v a)).slot (evtTime r a)) +
        (Family.params (Reads.atCut r v a)).Δ →
      e'.acPre.voted ≠ (Family.params (Reads.atCut r v a)).slot (evtTime r a) →
      (∃ D ∈ (eraseFrame ℓ'.frame).viableTree (eraseFrame ℓ'.frame).tree, D.root = C.root) ∧
        ∃ X ∈ (eraseFrame ℓ'.frame).tree, X.root = x.root :=
  Iff.rfl

/-- **`WriteLineViable` from the early-voted block.** If `x` is run-below the PENDING node of a
block `C` (`hxC`, from an honest early ballot of the slot), and at each such entry `C` is viable
and `x`'s block is held (`WriteBlockViable`), the run path lies in the call frame
(`frame_extends_of_runExtends`), so `x` is below a viable block there. -/
theorem writeLineViable_of_block (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v : V} {a p : Nat} {x : Node}
    (ha : a < r.2.events.length) (hon : r.2.point.HonestAt v (evtTime r a))
    {C : Beacon (Fintype.card V)} (hxC : RunExtends r x ⟨C.root, .pending⟩)
    (hB : WriteBlockViable r v a p x C) : WriteLineViable r v a p x := by
  rw [writeLineViable_iff]
  intro p' e' ℓ' hpp he hc _ hm hj hlt hvot
  obtain ⟨⟨D, hD, hDr⟩, hX⟩ := hB p' e' ℓ' hpp he hc hm hj hlt hvot
  have hr := reachable_fgBeforeCall (r := r) v a p'
  have hf : ℓ'.frame = (fgBeforeCall r v a p').toFrame := acCall_frame_eq_replay he hc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  refine ⟨D, hD, ?_⟩
  have hDr' : (⟨D.root, .pending⟩ : Node) = ⟨C.root, .pending⟩ := by rw [hDr]
  rw [hDr']
  rw [hf] at hX hD ⊢
  exact frame_extends_of_runExtends hinj hr (fgBeforeCall_honestBlocks hv ha hon) hX
    ⟨D, hD.1, hDr⟩ hxC

end Consensus.EpbsGoldilocks

end
