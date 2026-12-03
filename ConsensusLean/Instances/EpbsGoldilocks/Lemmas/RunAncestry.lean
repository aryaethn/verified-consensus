module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Lemmas.Model.Laws

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

theorem honestBlocks_of_cut {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {v : V} {i : Nat} (hi : HonestCut r v i) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r v i).node.fg.tree) : B ∈ HonestBlocks r := by
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  refine ⟨v, i, r.2.cutTime i, hi.1, ?_, ?_, hi.2, hB⟩
  · exact hl.cutTime_mono 0 i (Nat.zero_le i) hi.1
  · intro j hj
    exact hl.cutTime_mono (j+1) i (Nat.succ_le_of_lt hj) hi.1

theorem honestBlocks_same_header {r : (epbsSystem ep V).Run}
    (hv : (epbsSystem ep V).Valid r) (hc : ¬ (epbsSystem ep V).Excuse r)
    {B C : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r) (hC : C ∈ HonestBlocks r)
    (hr : B.root = C.root) : eraseBlock B = eraseBlock C := by
  obtain ⟨v, j, _, _, _, _, _, hB⟩ := hB
  obtain ⟨w, k, _, _, _, _, _, hC⟩ := hC
  by_cases hg : B.root = ep.genesisRoot
  · have eq_genesis (v : V) (j : Nat) (D : Beacon (Fintype.card V))
        (hD : D ∈ (Reads.atCut r v j).node.fg.tree) (hDg : D.root = ep.genesisRoot) :
        D = (Family.params (Reads.atCut r v j)).toParams.genesisBlock
          (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload := by
      have h := Goldilocks.Store.accepted_tree _ _ _ _
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v j)).1
      exact h.2.1.1 hD h.2.2.1 hDg
    rw [eq_genesis v j B hB hg, eq_genesis w k C hC (hr.symm.trans hg)]
  · exact Family.wire_proposal_unique r hv hc (fg_wireProposal r v j ⟨B, hB, rfl⟩ hg)
      (fg_wireProposal r w k ⟨C, hC, rfl⟩ (fun he => hg (hr.trans he))) hr

/-- Refined ancestors of a common descendant in a clean run are comparable.



Only the erased child header is needed to identify the incoming edge. -/
theorem run_extends_total {r : (epbsSystem ep V).Run} {a b c : Node}
    (clean : CleanRun r)
    (ha : RunExtends r a c) (hb : RunExtends r b c) : CompatibleNodes r a b := by
  obtain ⟨B, hB, ha⟩ := ha
  obtain ⟨C, _, hb⟩ := hb
  let Φ : Frame (Fintype.card V) := ⟨HonestBlocks r, B, ∅⟩
  have unique : Relator.RightUnique (Function.swap (RefinedEdge Φ)) := by
    intro x u v hu hv
    obtain ⟨U, hU, hUr, hu | hu⟩ := hu
    · obtain ⟨W, _, hWr, hv | hv⟩ := hv
      · exact (Node.mk.injEq ..).mpr ⟨hUr.symm.trans (hu.2.1.symm.trans (hv.2.1.trans hWr)),
          hu.1.trans hv.1.symm⟩
      · exact (hu.2.2 hv.1).elim
    · obtain ⟨W, hW, hWr, hv | hv⟩ := hv
      · exact (hv.2.2 hu.1).elim
      · obtain ⟨_, X, hX, hXr, hUX⟩ := hu
        obtain ⟨_, Y, hY, hYr, hWY⟩ := hv
        have hpar : X.parent = Y.parent := congrArg (·.parent)
          (honestBlocks_same_header clean.1 clean.2 hX hY (hXr.trans hYr.symm))
        have hpay : X.acPayload.parentPayload = Y.acPayload.parentPayload := congrArg
          (fun D => D.acPayload.parentPayload)
          (honestBlocks_same_header clean.1 clean.2 hX hY (hXr.trans hYr.symm))
        have hr := Option.some.inj (hUX.1.symm.trans (hpar.trans hWY.1))
        have hs : u.status = v.status := by
          have hu := hUX.2.2
          have hv := hWY.2.2
          cases hsu : u.status <;> cases hsv : v.status <;> simp_all
        cases u; cases v
        exact (Node.mk.injEq ..).mpr ⟨hUr.symm.trans (hr.trans hWr), hs⟩
  have ht := (Relation.reflTransGen_swap.mpr (show Extends Φ a c from ha)).total_of_right_unique
    unique (Relation.reflTransGen_swap.mpr (show Extends Φ b c from hb))
  exact ht.elim (fun h => Or.inr ⟨B, hB, Relation.reflTransGen_swap.mp h⟩)
    (fun h => Or.inl ⟨B, hB, Relation.reflTransGen_swap.mp h⟩)

end Consensus.EpbsGoldilocks

end
