module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.AfterReset
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The finalized floor can only advance for one reader. A source already
covered by that floor stays covered, without a new record or live lock. -/
theorem floor_coverage_mono (hclean : CleanRun r) {y : V} {j k : Nat}
    (hjk : j ≤ k) (hk : HonestCut r y k) {x : Node}
    (hx : RunExtends r x ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩) :
    RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ := by
  let F := (Reads.atCut r y j).node.fg.F
  have hsub := store_subset_honestBlocks hclean.1 hk.1 hk.2
  have hF : F ∈ (Reads.atCut r y k).node.fg.tree :=
    Family.fg_blocks_mono hclean.1 y hjk
      (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y j)).2.2.2
  exact runExtends_trans hx (runExtends_pending_of_anc (honestChildBinds hclean.1 hclean.2)
    (hsub hF) ((Family.F_anc_le hclean.1 y hjk).mono hsub) .pending)

/-- Only non-floor reads need a live forward transfer. In particular a
finalized read can cross a restart without replaying its old confirmation. -/
theorem confirmed_forward_of_nonfloor (hclean : CleanRun r) {y : V} {j k : Nat}
    (hjk : j ≤ k) (hk : HonestCut r y k)
    (live : let L := Reads.atCut r y k
      let Φ := Goldilocks.Node.frame L.node
      let x := confirmedReadAtCut r y j
      x ≠ ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ →
      RunExtends r x ⟨Φ.F.root, .pending⟩ ∨
        Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
          Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time)) :
    RunExtends r (confirmedReadAtCut r y j) (confirmedReadAtCut r y k) := by
  apply source_extends_confirmed_of_honestCut hclean.1 hk
  by_cases h : confirmedReadAtCut r y j = ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩
  · have hF := store_subset_honestBlocks hclean.1 hk.1 hk.2
      ((blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).2.2.2)
    exact Or.inl (floor_coverage_mono hclean hjk hk (h ▸ ⟨_, hF, .refl⟩))
  · exact live h

/-- Carry protection of the exact refined read node, not just its root.
Only effective record writes need a record-coverage witness; if the record is
unchanged, its old path is transported into the new frame. -/
theorem confirmed_forward_of_anchor_and_writes (hclean : CleanRun r) {y : V} {j k : Nat}
    (hjk : j ≤ k) (hk : HonestCut r y k)
    (initial : ProtectedPrefixAt r y j (confirmedReadAtCut r y j))
    (advance : ∀ i, j ≤ i → i < k →
      let L := Reads.atCut r y i
      let U := Reads.atCut r y (i + 1)
      let Ψ := Goldilocks.Node.frame U.node
      let x := confirmedReadAtCut r y j
      RunExtends r x ⟨Ψ.F.root, .pending⟩ ∨
        (Extends Ψ x (AC.anchor (Family.params U) U.node.ac Ψ U.time) ∧
          ∀ (p : Nat) (e : LogEntry (Family.params L))
            (ℓ : Goldilocks.ACLabel (epbsAC (Family.params L))),
            (eventLog r y i)[p]? = some e → e.cut = .ac ℓ →
            Compat.RecordWrite e ℓ (evtTime r i) U.node.ac.latestConfirmed →
            Extends Ψ x U.node.ac.latestConfirmed)) :
    RunExtends r (confirmedReadAtCut r y j) (confirmedReadAtCut r y k) :=
  ProtectedPrefixAt.runExtends_read_of_honest hclean.1 hk
    (ProtectedPrefixAt.interval_of_lastWrite hclean.1 hjk hk.1 hk.2 initial advance)

end Consensus.EpbsGoldilocks

end
