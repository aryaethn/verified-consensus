module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service

@[expose] public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- Every engine cut has its own stored clock and state, even at equal timestamps. -/
noncomputable def confirmedReadAtCut (r : (epbsSystem ep V).Run) (y : V) (i : Nat) :=
  let L := Reads.atCut r y i
  AC.refinedTip (Family.params L) L.node.ac (Goldilocks.Node.frame L.node) L.time

noncomputable def headReadAtCut (r : (epbsSystem ep V).Run) (y : V) (i : Nat) :=
  let L := Reads.atCut r y i
  AC.outputHead (Family.params L) L.node.ac (Goldilocks.Node.frame L.node) L.time

noncomputable def confirmedRead (r : (epbsSystem ep V).Run) (y : V) (t : Time) :=
  confirmedReadAtCut r y (((epbsSystem ep V).trace r).endCut t)

def HonestCut (r : (epbsSystem ep V).Run) (y : V) (i : Nat) :=
  i ≤ r.2.events.length ∧ r.2.point.HonestAt y (r.2.cutTime i)

def ReadyCut (r : (epbsSystem ep V).Run) (y : V) (i : Nat) :=
  i ≤ r.2.events.length ∧ r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) y
    (r.2.cutTime i)

/-- `RefinedEdge` only inspects the tree; this is ancestry across honest frames, even
after a beacon was pruned. Sharing a root never identifies FULL with EMPTY. -/
def RunExtends (r : (epbsSystem ep V).Run) (a b : Node) : Prop :=
  ∃ B ∈ HonestBlocks r, Extends ⟨HonestBlocks r, B, ∅⟩ a b

/-- No synchrony, progress, availability or collision exception. Honest reads include
sleeping validators, not only ready readers. Exercise both fields at an honest read
with a non-genesis confirmed tip and a strict descendant head. -/
structure LocalReadPoint (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop where
  tips : ∀ (r : (epbsSystem ep V).Run), (epbsSystem ep V).Valid r → ∀ y i, HonestCut r y i →
    let Φ := Goldilocks.Node.frame (Reads.atCut r y i).node
    let c := confirmedReadAtCut r y i
    (∃ B ∈ Φ.tree, B.root = c.root) ∧ Extends Φ ⟨Φ.F.root,.pending⟩ c ∧
      Extends Φ c (headReadAtCut r y i)
  held : ∀ (r : (epbsSystem ep V).Run), (epbsSystem ep V).Valid r → ∀ y i, HonestCut r y i →
    ∃ B ∈ (Reads.atCut r y i).node.fg.tree, B.root = (confirmedReadAtCut r y i).root

/-- The ePBS run supplies the point and its binding definitionally, unlike the mapped
stock trace. Use exactly the L0 lag, budget, participation and two network intervals. -/
def OutagePolicy (r : (epbsSystem ep V).Run) (T b₀ b₁ : Time) : Prop :=
  (epbsSystem ep V).Outage (epbsProgress ep V).toExternal (epbsContract ep) T b₀ b₁ r

/-- At any post-recovery read the source's actual confirmed node, including its
status, is an ancestor. No Healthy reset or all-awake suffix is assumed. Witness
with a non-genesis source at `T` and a distinct ready reader after `b₁ + 9Δ`. -/
structure OutageReadPoint (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop where
  protection : ∀ (r : (epbsSystem ep V).Run) avail T b₀ b₁,
    (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r → Relayed r avail →
    OutagePolicy r T b₀ b₁ → ACServiceBefore r b₀ → PostStopService r b₁ →
    ∀ x, ReadyRead ep r x T → ∀ t, b₁ + 9*r.1.ΔAC ≤ t →
    ∀ y, ReadyRead ep r y t → RunExtends r (confirmedRead r x T) (confirmedRead r y t)

end Consensus.EpbsGoldilocks

end
