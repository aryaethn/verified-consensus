module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined

/-! # The honest proposal extends its proposer's finalized beacon

A shared leaf for the slow proposal carry and the older fast-lock run, which both use it.
-/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The honest proposal extends the finalized beacon of its pre-event store. In particular,
a source already carried into finality need not still be in the proposer's erased frame. -/
theorem finalized_runExtends_proposal (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot) (hCH : C ∈ HonestBlocks r)
    (hcut : HonestCut r (r.2.key C.proposer) i) :
    RunExtends r ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩
      ⟨C.root, .pending⟩ := by
  let t := slotStart r C.slot
  let L := proposalRead ep r i (r.2.key C.proposer) t
  let st := (Reads.atCut r (r.2.key C.proposer) i).node.fg
  have hfg : L.node.fg = st := by
    have h := proposalRead_fg_eq_atCut r (r.2.key C.proposer) i (C.slot - 1)
    rw [show C.slot - 1 + 1 = C.slot by omega] at h
    exact h
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  have hΦ : Φ = eraseFrame st.toFrame := by
    change eraseFrame L.node.fg.toFrame = _
    rw [hfg]
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r (r.2.key C.proposer) i)
  have hF : Φ.F ∈ Φ.tree := hΦ ▸ AC.erase_F_mem hr
  have hFr : Φ.F.root = st.F.root := by rw [hΦ]; rfl
  let w := (AC.walk (Family.params L) (eraseState L.node.ac) Φ t true).2.1
  have hw : ∃ B ∈ Φ.tree, B.root = w.root := walk_root_mem _ _ _ hF true
  apply proposed_runExtends_of_walk hv hnc hC hpos hCH hcut ⟨Φ.F, hF, hFr⟩
  change Extends Φ ⟨st.F.root, .pending⟩ w
  rw [← hFr, hΦ] at ⊢
  exact AC.erase_anchored hb w (hΦ ▸ hw)

end Consensus.EpbsGoldilocks

end
