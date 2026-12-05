module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint

/-! # The older viable-head FULL rival at run level

Run-level inputs of `OlderHead.splitF_head_of_honest`.

`PostResetCoherent` (adversarial checks §19): above the reset height, every FG height step of a
block in an honest store, by justification or by timeout, needs a quorum of rows naming the
entry it leaves, hence an honest post-reset row, whose source lies under an honest post-reset high
fast lock. So the entry a high block `W` left lies under such a lock. The older-edge replay uses
it with `W` a witness of `hmax = h(P) + 2` and the entry `B`, the older viable head whose parent
`P` is not viable. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Named hypothesis: post-reset height steps are covered by honest high fast locks.** At every
cut `i` from the start of slot `u + 1` up to `z` of a node honest there, every block `W` of its FG
store at height at least `resetHeight + 2`, and every self-entry `X` (`σ[X].Th = X`) below `W`
one height lower (the entry `W`'s chain left, `entry_at_height`), there is an honest post-reset
high fast lock (`HighLock` from slot `slot(g) + 3`, above the reset height), held by cut `i`, of
slot below `W`'s, whose target beacon descends from `X` among the honest blocks. -/
def PostResetCoherent (r : (epbsSystem ep V).Run) (g z : Time) (u : Nat) : Prop :=
  ∀ y i, i ≤ r.2.events.length → 4 * r.1.ΔAC * ((u + 1 : Nat) : Int) ≤ r.2.cutTime i →
    r.2.cutTime i ≤ z → r.2.point.HonestAt y (r.2.cutTime i) →
    let st := (Reads.atCut r y i).node.fg
    ∀ W ∈ st.tree, resetHeight r g + 2 ≤ (st.σ W.root).h →
    ∀ X ∈ st.tree, st.Anc X W → (st.σ X.root).h + 1 = (st.σ W.root).h →
      (st.σ X.root).Th = X.root →
      ∃ l n, n ≤ i ∧ HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
        l.slot < W.slot ∧ ∃ Xh ∈ HonestBlocks r, Xh.root = X.root ∧
          ∃ L ∈ HonestBlocks r, L.root = l.target.root ∧ Goldilocks.Anc (HonestBlocks r) Xh L

theorem postResetCoherent_iff {r : (epbsSystem ep V).Run} {g z : Time} {u : Nat} :
    PostResetCoherent r g z u ↔
      ∀ y i, i ≤ r.2.events.length → 4 * r.1.ΔAC * ((u + 1 : Nat) : Int) ≤ r.2.cutTime i →
        r.2.cutTime i ≤ z → r.2.point.HonestAt y (r.2.cutTime i) →
        let st := (Reads.atCut r y i).node.fg
        ∀ W ∈ st.tree, resetHeight r g + 2 ≤ (st.σ W.root).h →
        ∀ X ∈ st.tree, st.Anc X W → (st.σ X.root).h + 1 = (st.σ W.root).h →
          (st.σ X.root).Th = X.root →
          ∃ l n, n ≤ i ∧ HighLock r ((g / (4 * r.1.ΔAC)).toNat + 3) (resetHeight r g) l n ∧
            l.slot < W.slot ∧ ∃ Xh ∈ HonestBlocks r, Xh.root = X.root ∧
              ∃ L ∈ HonestBlocks r, L.root = l.target.root ∧
                Goldilocks.Anc (HonestBlocks r) Xh L :=
  Iff.rfl

end Consensus.EpbsGoldilocks

end
