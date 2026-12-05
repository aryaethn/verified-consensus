module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath

/-! # The reader's domain on the path to a node below an honest event

At an honest cut `j`, every beacon edge `B → C` of the frame on the path to a node `b` below
an honest event within `j` is in the viable tree at both ends (`walkPath_viable`): `C` and every
event are comparable, so the anchored frames place `C` in the viable tree (it cannot be at or
below the finalized block, which is at or below its parent `B`), and `B` is on the frame path to
`C`. The walk's domain then holds `⟨C, PENDING⟩` and `⟨B, st⟩`, given the reader's payload for
`B` on FULL edges at or above the walk's start `a` (`walkPath_domain`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The path to a node below an honest event is in the viable tree.** -/
theorem walkPath_viable (hrun : SleepyRun r) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    {y : V} {j : Nat} (hj : HonestCut r y j) {b z : Node} (hzE : EventWithin r j z)
    (hbz : RunExtends r b z) :
    let Φ := Goldilocks.Node.frame (Reads.atCut r y j).node
    ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st → Extends Φ ⟨C.root, .pending⟩ b →
      B ∈ Φ.viableTree Φ.tree ∧ C ∈ Φ.viableTree Φ.tree := by
  intro Φ B hB C hC st hbind hCb
  have hv := hrun.1.1
  have hnc := hrun.1.2
  let S := (Reads.atCut r y j).node.fg
  obtain ⟨hR, hBound, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) S.tree :=
    (Goldilocks.Store.accepted_tree _ _ _ _ hR).2.1.1
  have hFm : Φ.F ∈ Φ.tree := ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hR).1, .refl⟩
  -- `C` is below `z` in the run, so comparable with every event within `j`
  have hCz : RunExtends r ⟨C.root, .pending⟩ z :=
    runExtends_trans ⟨Φ.F, honestBlocks_of_cut hv hj hFm.1,
      extends_mono (Ψ := ⟨HonestBlocks r, Φ.F, ∅⟩)
        (fun X (hX : X ∈ Φ.tree) => honestBlocks_of_cut hv hj hX.1) hCb⟩ hbz
  have hcmp : ∀ x, EventWithin r j x → CompatibleNodes r ⟨C.root, .pending⟩ x := by
    intro x hx
    rcases hsafe j z x hj.1 hzE hx with hzx | hxz
    · exact Or.inl (runExtends_trans hCz hzx)
    · exact nodesComparable_iff.mp (nodesComparable_of_common hv hnc hCz hxz)
  have hBC := hbind.2.1
  have hCv : C ∈ Φ.viableTree Φ.tree := by
    rcases (hfr y j hj).2.2 (hsafe j · · hj.1) C hC hcmp with hCF | hCv
    · exfalso
      have hCF' : S.Anc C S.F := Goldilocks.Anc.mono (fun _ h => h.1) hCF
      have hFB : S.Anc S.F B := hB.2
      have h1 := AC.slot_lt_of_store_anc hBound hCF'
      have h2 := AC.slot_lt_of_store_anc hBound hFB
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [← h1] at h2; rw [h2] at hBC; omega
      · rw [← h1] at h2; omega
      · rw [h2] at h1; omega
      · omega
    · exact hCv
  obtain ⟨-, hFC, W, hW, hWv, hCW⟩ := hCv
  -- `C ≠ F`, so the frame path from `F` to `C` ends with the edge from `C`'s parent `B`
  rcases Relation.ReflTransGen.cases_tail hFC with hFC | ⟨P, hFP, hP, -, hPC⟩
  · exfalso
    have hFC' : S.F = C := hFC.symm
    have hFB : S.Anc S.F B := hB.2
    rcases AC.slot_lt_of_store_anc hBound hFB with h2 | h2
    · rw [← h2] at hBC; rw [hFC'] at hBC; omega
    · rw [hFC'] at h2; omega
  have hPB : P = B := hinj hP.1 hB.1 (Option.some.inj (hPC.symm.trans hbind.1))
  subst hPB
  exact ⟨⟨hB, hFP, W, hW, hWv, hCW.head ⟨hB, hC, hbind.1⟩⟩, ⟨hC, hFC, W, hW, hWv, hCW⟩⟩

/-- **The reader's domain on the path from `a`**, given its payload for the parent of every FULL
edge at or above `a`. -/
theorem walkPath_domain (hrun : SleepyRun r) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    {y : V} {j : Nat} (hj : HonestCut r y j) {b z : Node} (hzE : EventWithin r j z)
    (hbz : RunExtends r b z)
    (a : Node)
    (hready : let L := Reads.atCut r y j
      let Φ := Goldilocks.Node.frame L.node
      ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ChildBinds B C .full → Extends Φ ⟨C.root, .pending⟩ b →
        Extends Φ a ⟨B.root, .full⟩ → ReadyPayload B L.node.ac.holds L.node.ac.sampled id) :
    let L := Reads.atCut r y j
    let Φ := Goldilocks.Node.frame L.node
    ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, ∀ st, ChildBinds B C st → Extends Φ ⟨C.root, .pending⟩ b →
      Extends Φ a ⟨B.root, st⟩ → AC.domain (Family.params L) L.node.ac Φ Φ.tree ⟨B.root, st⟩ ∧
        AC.domain (Family.params L) L.node.ac Φ Φ.tree ⟨C.root, .pending⟩ := by
  intro L Φ B hB C hC st hbind hCb haB
  obtain ⟨hBv, hCv⟩ := walkPath_viable hrun hfr hsafe hj hzE hbz B hB C hC st hbind hCb
  refine ⟨⟨B, hBv, rfl, Or.inr ⟨fun hf => ?_, Or.inr ⟨C, hCv, hbind⟩⟩⟩, ⟨C, hCv, rfl, Or.inl rfl⟩⟩
  change st = .full at hf
  subst hf
  exact hready B hB C hC hbind hCb haB

end Consensus.EpbsGoldilocks

end
