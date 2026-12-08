module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- **Named input: slot and terminal evidence for an earlier healed read tip.** At a later
ready cut in the healed window, a stored beacon for the earlier non-floor confirmed tip is not
from a future slot. A terminal tip is strictly older; a FULL tip has the payload evidence needed
at the immediate successor slot and whenever its beacon is a viable head. -/
def HealedTipTerminal (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) (z : Time) :
    Prop :=
  ∀ y j k, j ≤ k → slotStart r B.slot + 6 * r.1.ΔAC < r.2.cutTime j → r.2.cutTime k ≤ z →
    ReadyCut r y j → ReadyCut r y k →
    confirmedReadAtCut r y j ≠ ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ →
    let L := Reads.atCut r y k
    let sp := Family.params L
    let Φ := Goldilocks.Node.frame L.node
    let x := confirmedReadAtCut r y j
    ∀ X ∈ L.node.fg.tree, X.root = x.root →
      X.slot ≤ sp.slot L.time ∧
      (x.status ≠ .pending → X.slot < sp.slot L.time ∧
        (sp.slot L.time = X.slot + 1 → x.status = .full → FullHeld L.node.ac.holds id X)) ∧
      (x.status = .full → X ∈ Φ.viableHeads →
        ReadyPayload X L.node.ac.holds L.node.ac.sampled id)

theorem healedTipTerminal_iff {B : Beacon (Fintype.card V)} {z : Time} :
    HealedTipTerminal r B z ↔
    ∀ y j k, j ≤ k → slotStart r B.slot + 6 * r.1.ΔAC < r.2.cutTime j → r.2.cutTime k ≤ z →
      ReadyCut r y j → ReadyCut r y k →
      confirmedReadAtCut r y j ≠ ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩ →
      let L := Reads.atCut r y k
      let sp := Family.params L
      let Φ := Goldilocks.Node.frame L.node
      let x := confirmedReadAtCut r y j
      ∀ X ∈ L.node.fg.tree, X.root = x.root →
        X.slot ≤ sp.slot L.time ∧
        (x.status ≠ .pending → X.slot < sp.slot L.time ∧
          (sp.slot L.time = X.slot + 1 → x.status = .full → FullHeld L.node.ac.holds id X)) ∧
        (x.status = .full → X ∈ Φ.viableHeads →
          ReadyPayload X L.node.ac.holds L.node.ac.sampled id) := by
  rfl

end Consensus.EpbsGoldilocks

end
