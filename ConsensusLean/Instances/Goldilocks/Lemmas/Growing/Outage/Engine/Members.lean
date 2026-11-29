module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Engine.Binding
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.CommitteeVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift

public section

/-! # The committee facts of a run

The gate `voteK_gate`, and, on a run record of the canonical growing trace, P
(`voteK_committeeP`: the pools and the optimistic-check states) hold for the run's dictionary
`voteK` (`GS/CommitteeVotes`, with `voteK_bindsSel`). With the committee size `voteK_ncard` they
are the committee facts `voteK_facts`. -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation Shape
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V]

section Run

variable (S : Setup) {E : Env V} (rho : Model.Run (compiled (goldilocks S)) E)
  (hn : 1 ≤ Fintype.card V)

/-- **The gate**: a node honest at `0` may vote in slot `s` iff it is in the run's committee of
`s`. -/
theorem voteK_gate (hv : rho.ExecutionValid) :
    ∀ x, x ∈ honestKeysAt S rho 0 → ∀ i s,
      ((simTraceAt S rho hn).state x i).ac.mayVote s = true ↔ x ∈ (voteK S rho).committee s :=
  simTraceAt_gate S rho hn hv (voteK_bindsSel S rho)

/-- **P**: the pools of a node honest at `t`, before every cut whose earlier cuts are at times
`≤ t`, and its optimistic-check states at the cuts at which it is honest, hold only votes of
members of their slots. The start's pools are empty (`simIni_voteStart`); a later pool is the
post-state of an honest call (`simTraceAt_pool_member`), and an optimistic-check pool is in the
call's post-state pool (`AC.optimisticPoint_pool_postU`). -/
theorem voteK_committeeP (hv : rho.ExecutionValid)
    (hnc : Compose.NoCollRun (digestOf S rho) (simTraceAt S rho hn)) {ini}
    (hrun : Growing.GoldilocksRun (runProposer S rho hn) (digestOf S rho) (honestKeysAt S rho)
      (simTraceAt S rho hn) ini) :
    AC.CommitteePAt (voteK S rho) (simTraceAt S rho hn).projAC (honestKeysAt S rho) := by
  have hpool := simTraceAt_pool_member S hrun hv (voteK_bindsSel S rho) hnc
  refine ⟨fun t y hy i hi s v hm => ?_, fun y i ℓ A hy hpt s v hm => ?_⟩
  · cases i with
    | zero =>
      have h0 : ((simTraceAt S rho hn).projAC.state y 0).pool s = [] := by
        change (((simTraceAt S rho hn).init y).ac).pool s = []
        rw [simTraceAt_eq, simTrace_init_eq]
        exact (simIni_voteStart S rho hn y).pool s
      rw [h0] at hm
      exact absurd hm List.not_mem_nil
    | succ i => exact hpool y i s (hrun.antitone (hi i (Nat.lt_succ_self i)) hy) v hm
  · have hm' := hrun.time_mono
    have hacr := Compose.Growing.acRun_upTo hrun hnc (hrun.time_nonneg i)
    have hsub := AC.optimisticPoint_pool_postU hacr.localRun.toU hy
      ((AC.upTo_optimisticPoint hm').mpr ⟨le_rfl, hpt⟩) s hm
    rw [Trace.upTo_state (simTraceAt S rho hn).projAC y
      fun k hk => hm' (Nat.lt_succ_iff.mp hk)] at hsub
    exact hpool y i s hy v hsub

/-- **The committee facts of a run**: size, P and the gate read at every read time
`t ≥ 0` (a node honest at `t` is honest at `0`). -/
theorem voteK_facts (hv : rho.ExecutionValid)
    (hnc : Compose.NoCollRun (digestOf S rho) (simTraceAt S rho hn)) {ini}
    (hrun : Growing.GoldilocksRun (runProposer S rho hn) (digestOf S rho) (honestKeysAt S rho)
      (simTraceAt S rho hn) ini) :
    Compose.Growing.CommitteeFacts (simTraceAt S rho hn) (honestKeysAt S rho) (voteK S rho) where
  hsize := voteK_ncard S rho hn hv
  hP := voteK_committeeP S rho hn hv hnc hrun
  hGate := fun _ ht x hx i _ s => voteK_gate S rho hn hv x (hrun.antitone ht hx) i s

end Run

end Consensus.Goldilocks.Obligations.Growing

end
