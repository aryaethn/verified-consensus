module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.FrameFrozen
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy`: the frozen witness

An honest head relayed before the freeze lies in the voter block tree. `Frame` supplies the
honest-store geometry; `FrameLabels` uses this witness for viability at votes. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-! ### The frozen witness: an honest head relayed before the freeze -/

/-- At an honest slot-`(s+1)` vote, the voter's restarts up to the vote were at or before `t_s`,
and the vote is cast from `t_{s+1} = t_s + 4Δ` on. -/
theorem honest_vote_restarts {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {s : Nat}
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ℓ e)
    (hs : e.msg.slot = s + 1) :
    (∀ c ≤ i, tr.projAC.RestartAt y c → tr.time c ≤ sp.ts s) ∧ sp.ts s + 4 * sp.Δ ≤ tr.time i :=
  Growing.SleepyKernel.honest_vote_restarts (goldilocks_ac_projection_from hrun hnc).localRun
    hy hc hs

/-- **The calls that cast an honest vote**: a tick at `t_σ + Δ`, a block or a message; never a
restart, `ac_proposal` or `ac_to_fg`. -/
theorem honest_vote_call {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n}
    (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ℓ e) :
    (ℓ.call = .tick → tr.time i = sp.ts (sp.slot (tr.time i)) + sp.Δ) ∧ ℓ.call ≠ .proposal ∧
      ℓ.call ≠ .toFG ∧ ℓ.call ≠ .restart :=
  Growing.SleepyKernel.honest_vote_call (goldilocks_ac_projection_from hrun hnc).localRun hy hc

/-- **A block accepted before the freeze is in the voter block tree** of an honest
slot-`(s+1)` vote whose `Σ.F` it extends: it is in the voter's frame, and its stamp at the read
point is below `t_s + 3Δ` (the voter's restarts were before, and this call does not receive
it). -/
theorem accepted_voter_tree {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {s : Nat} {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ℓ e)
    (hs : e.msg.slot = s + 1) {X : AC.Blk sp.n (List (FG.Att sp.n))}
    (hXU : X ∈ tr.HonestBlocks H) (hacc : AC.AcceptedBefore tr.projAC y X (sp.ts s + 3 * sp.Δ))
    (hFX : Anc (tr.HonestBlocks H) ℓ.frame.F X) :
    X ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1) :=
  Growing.SleepyKernel.accepted_voter_tree (goldilocks_ac_projection_from hrun hnc).localRun
    hrun.vstart hy hc hs hXU hacc hFX

end Consensus.Goldilocks.Compose

end
