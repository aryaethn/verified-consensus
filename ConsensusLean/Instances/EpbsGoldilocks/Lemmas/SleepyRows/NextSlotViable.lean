module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The FG fault bound of a Sleepy run

Sleepy participation at the horizon makes the ready validators more than the compromised ones
there, so fewer than half the validators are faulty at the horizon (`sleepy_faults_half`), hence
fewer than an FG quorum `⌈2n/3⌉`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Fewer than half the validators are faulty at the horizon of a Sleepy run.** -/
theorem sleepy_faults_half (hrun : SleepyRun r) (h0 : 0 ≤ r.2.horizon) :
    2 * r.2.point.faultCount r.2.horizon < Fintype.card V := by
  classical
  have hs := hrun.2.2.2.1 r.2.horizon h0 le_rfl
  let W := (epbsSystem ep V).aheadDur (epbsContract ep) r
  let q := r.2.point.retain (r.2.point.lookAhead W r.2.horizon)
  let c := (epbsSystem ep V).cDur (epbsContract ep) r
  change (1 / 2 : ℚ) * ((q.readyAt c r.2.horizon).card + q.faultCount r.2.horizon : ℚ) <
    (q.readyAt c r.2.horizon).card at hs
  have hW : (0 : Time) ≤ W := by
    change (0 : Time) ≤ ((5 : Nat) : Time) * r.1.ΔAC
    have := r.1.ΔAC_pos
    positivity
  have hd : r.2.point.lookAhead W r.2.horizon = r.2.horizon := by
    change min (r.2.horizon + W) r.2.point.horizon = r.2.horizon
    exact min_eq_right (by change r.2.horizon ≤ r.2.horizon + W; linarith)
  have hf : q.faultyAt r.2.horizon = r.2.point.faultyAt r.2.horizon := by
    change r.2.point.faultyAt (r.2.point.lookAhead W r.2.horizon) = _
    rw [hd]
  have hdisj : Disjoint (q.readyAt c r.2.horizon) (q.faultyAt r.2.horizon) := by
    rw [Finset.disjoint_left]
    intro v hv hvf
    exact (Finset.mem_filter.mp hv).2.1 hvf
  have hcard := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_univ (q.readyAt c r.2.horizon ∪ q.faultyAt r.2.horizon)
  have hfc : q.faultCount r.2.horizon = r.2.point.faultCount r.2.horizon := by
    change (q.faultyAt r.2.horizon).card = _
    rw [hf]; rfl
  rw [hfc] at hs
  have hR : (q.readyAt c r.2.horizon).card + r.2.point.faultCount r.2.horizon ≤
      Fintype.card V := by
    rw [← hfc]; change _ + (q.faultyAt r.2.horizon).card ≤ _; omega
  have h2 : r.2.point.faultCount r.2.horizon < (q.readyAt c r.2.horizon).card := by
    have : ((r.2.point.faultCount r.2.horizon : Nat) : ℚ) <
        ((q.readyAt c r.2.horizon).card : ℚ) := by linarith
    exact_mod_cast this
  omega

end Consensus.EpbsGoldilocks

end
