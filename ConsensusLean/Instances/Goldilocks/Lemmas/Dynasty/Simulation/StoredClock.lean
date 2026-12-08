module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeAcceptanceService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroProposer
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockValidity
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Stored blocks are not from the future

A non-genesis block held at an engine cut was accepted at an earlier native cut whose clock
is at most the cut time, and acceptance requires its slot to have started by then. -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- **Stored blocks are not from the future.** Every non-genesis block held by any node at
an engine cut has slot time at most the cut time. -/
theorem stored_slotTime_le_cutTime (hv : rho.ExecutionValid) (v : V) {i : Nat}
    (hi : i ≤ rho.events.length) {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ ((rho.stateBefore i v).st.1 hn).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    (S.params (pubOf E) hn).toParams.slotTime B.slot ≤ rho.cutTime i := by
  have hy : rho.key (rho.key.symm v) = v := rho.key.apply_symm_apply v
  have hb' : B ∈ ((nativeTrace S epochOf rho hn).state (rho.key.symm v)
      (nativeCutMap S epochOf rho hn i)).fg.tree := by
    rw [nativeTrace_state_boundary, hy]
    exact hb
  obtain ⟨j, hj, hc⟩ := nativeTrace_held_origin S epochOf rho hn _ _ hb' hg
  have hslot := (nativeTrace_accept_frame_step S epochOf rho hn hc).2
  obtain ⟨Pb, -, hPb, -⟩ := nativeTrace_accept_parent S epochOf rho hn hc
  cases i with
  | zero => simp [nativeCutMap_zero] at hj
  | succ i =>
    obtain ⟨e, he⟩ : ∃ e, rho.events[i]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have ht := nativeTrace_time_before_post_event S epochOf rho hn hv he hj
    have hcut : rho.cutTime (i + 1) = e.time := by simp [Model.Run.cutTime, he]
    rw [hcut]
    set t := (nativeTrace S epochOf rho hn).time j
    have hpos : (S.params (pubOf E) hn).toParams.slotOf t ≠ 0 := by omega
    have hspec : (S.params (pubOf E) hn).toParams.slotTime
        ((S.params (pubOf E) hn).toParams.slotOf t) ≤ t :=
      Nat.findGreatest_of_ne_zero rfl hpos
    have mono := (S.params (pubOf E) hn).toParams.slotTime_strictMono.monotone hslot
    linarith

end Consensus.Goldilocks.Dynasty.Simulation

end
