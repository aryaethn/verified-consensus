module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.WindowEntry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.Healed
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.OperationalReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchors

public section

/-! # Goldilocks Obligations: the first crossing after an anchor

The first crossing, structural part: `Store.first_crossing_of_anc`. On `A ⪯ B₃` with a higher
height at `B₃`, the first crossing `T_B` after `A` is held, `A ⪯ T_B ⪯ B₃`, it is at height
`σ[A].h + 1`, and it is its own entry block. So `A ⪯` the entry block of `T_B`
(`Store.entry_anc_of_self`). -/

namespace Consensus.Goldilocks

namespace Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- **The first crossing after `A` (structural part).** In a
reachable store, on a held `A ⪯ B` with `σ[A].h < σ[B].h`, a held `X` with `A ⪯ X ⪯ B` enters
height `σ[A].h + 1` and is its own entry block (`σ[X].Th = X.root`). -/
theorem first_crossing_of_anc (hr : st.Reachable acp₀) {A B : NodeBlock P ACP}
    (hAB : st.Anc A B) (hh : (st.σ A.root).h < (st.σ B.root).h) :
    ∃ X ∈ st.tree, st.Anc A X ∧ st.Anc X B ∧ (st.σ X.root).h = (st.σ A.root).h + 1 ∧
      (st.σ X.root).Th = X.root := by
  exact Consensus.ProtocolBlocks.first_crossing_of_anc hr hAB hh

/-- **The entry block of a self entry.** If `X` is its own entry block and `B₀ ⪯ X`, then
`B₀ ⪯ T` for every held `T` of root `σ[X].Th` (roots of held blocks are unique). This is the
premise `hB₀` of `finalized_covers_of_window''`. -/
theorem entry_anc_of_self (hr : st.Reachable acp₀) {B₀ X : NodeBlock P ACP} (hX : X ∈ st.tree)
    (hXT : (st.σ X.root).Th = X.root) (hB : st.Anc B₀ X) :
    ∀ T ∈ st.tree, T.root = (st.σ X.root).Th → st.Anc B₀ T := by
  exact Consensus.ProtocolBlocks.entry_anc_of_self hr hX hXT hB

end Store

namespace Obligations
open AsChainShape Simulation

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a : Time}

end Obligations

end Consensus.Goldilocks

end
