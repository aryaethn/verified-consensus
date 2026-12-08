module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

private theorem confirmed_tip_geometry (r : (epbsSystem ep V).Run) (y : V) (i : Nat) :
    let Φ := Goldilocks.Node.frame (Reads.atCut r y i).node
    let c := confirmedReadAtCut r y i
    (∃ B ∈ Φ.tree, B.root = c.root) ∧ Extends Φ ⟨Φ.F.root, .pending⟩ c ∧
      Extends Φ c (headReadAtCut r y i) := by
  intro Φ c
  let L := Reads.atCut r y i
  let H := headReadAtCut r y i
  obtain ⟨hr, hb, _, _⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)
  have hF : Φ.F ∈ Φ.tree := ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hr).1, .refl⟩
  change (∃ B ∈ Φ.tree, B.root = c.root) ∧ Extends Φ ⟨Φ.F.root, .pending⟩ c ∧ Extends Φ c H
  simp only [c, confirmedReadAtCut, AC.refinedTip, Confirmation.deepest]
  split
  · rename_i hex
    have h := hex.choose_spec.1
    refine ⟨?_, h.1, h.2.2⟩
    rcases h.1.cases_tail with he | ⟨_, _, B, hB, _, hs | ⟨_, C, hC, hCr, _⟩⟩
    · exact ⟨Φ.F, hF, congrArg Node.root he.symm⟩
    · exact ⟨B, hB, hs.2.1.symm⟩
    · exact ⟨C, hC, hCr⟩
  · refine ⟨⟨Φ.F, hF, rfl⟩, .refl, ?_⟩
    have ha := AC.anchor_root (A := L.node.ac) (t := L.time) hF
    have hrooted : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B :=
      fun _ hB => Goldilocks.Anc.restrict .refl hB.2
    have hbound : BoundTree Φ.tree :=
      boundTree_iff.mpr fun C hC P hP => boundTree_iff.mp hb C hC.1 P hP.1
    exact (anchored_of_bound hrooted hbound ha).trans (outputHead_extends_anchor hF)

/-- Both parts of the read contract follow from local frame geometry, including the
fallback to the finalized PENDING node when no deepest candidate is selected. -/
theorem localReadPoint : LocalReadPoint ep V where
  tips r _ y i _ := confirmed_tip_geometry r y i
  held r _ y i _ := by
    obtain ⟨⟨B, hB, hr⟩, _, _⟩ := confirmed_tip_geometry r y i
    exact ⟨B, hB.1, hr⟩

end Consensus.EpbsGoldilocks

end
