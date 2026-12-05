module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport

/-! # The record's block is held; the record or finality covers a node across cuts

`record_held_atCut`: a node's confirmed record has its block in the node's store at every cut,
since every write selects a candidate of the call's frame (`recPres_atCut`, `acSelect_candidate`)
and the initial record is genesis. With it, a node below the record or below the finalized
block's PENDING node stays so across later cuts whose confirmed events are comparable with it
(`recordOrF_mono_of_compat`, from `recordCover_run_compat`). -/

public section

namespace Consensus.EpbsGoldilocks

open Compat

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The record's block is held at every cut.** -/
theorem record_held_atCut (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    ∃ C ∈ (Reads.atCut r y i).node.fg.tree,
      C.root = (Reads.atCut r y i).node.ac.latestConfirmed.root := by
  induction i with
  | zero =>
    have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y 0)).1
    exact ⟨_, (Goldilocks.Store.accepted_tree _ _ _ _ hR).2.2.1, rfl⟩
  | succ k ih =>
    refine recPres_iff.mp (recPres_atCut r hv y k) (storeOk_atCut y k)
      (fun S c => ∃ C ∈ S, C.root = c.root)
      (fun S S' c hS ⟨C, hC, hCr⟩ => ⟨C, hS hC, hCr⟩)
      (fun e he ℓ hℓ st hf hst hok x hx cur hcur hn => ?_) ih
    obtain ⟨s, B, hB, -, hBr, -⟩ := acSelect_candidate hx
    rw [hf] at hB
    obtain ⟨B', ⟨hB', -⟩, rfl⟩ := hB
    exact ⟨B', hB', hBr⟩

/-- **The record or finality covers a node across cuts with comparable events.** If `a` is below
`y`'s record or below its finalized block's PENDING node at cut `k`, and every confirmed event of
`y` in the events `k, …, j - 1` is comparable with `a`, then the same holds at the honest cut
`j ≥ k`. -/
theorem recordOrF_mono_of_compat (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {y : V} {a : Node} {k j : Nat} (hk : k ≤ j)
    (hy : HonestCut r y j)
    (h0 : RunExtends r a (Reads.atCut r y k).node.ac.latestConfirmed ∨
      RunExtends r a ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩)
    (hcmp : ∀ k', k ≤ k' → k' < j → ∀ p x, ConfirmedEvent r y k' p x → NodesComparable r a x) :
    RunExtends r a (Reads.atCut r y j).node.ac.latestConfirmed ∨
      RunExtends r a ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ := by
  have hc : RunExtends r a ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ ∨
      RecordCover r a (Reads.atCut r y k).node.fg.tree
        (Reads.atCut r y k).node.ac.latestConfirmed := by
    rcases h0 with h | h
    · exact Or.inr (recordCover_iff.mpr ⟨h, record_held_atCut hv y k⟩)
    · exact Or.inl h
  rcases recordCover_run_compat hv hnc hk hy hc hcmp with h | h
  · exact Or.inr h
  · exact Or.inl (recordCover_iff.mp h).1

end Consensus.EpbsGoldilocks

end
