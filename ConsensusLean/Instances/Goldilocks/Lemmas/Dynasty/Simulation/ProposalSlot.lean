module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ProposalPrefixFG
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroProposer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedPhase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceInput

public section

/-! # Held blocks precede the scheduled proposal slot

The leading duties preserve the boundary FG tree. Non-genesis blocks in that
tree were accepted at an earlier event, strictly before this node's tick.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- No held parent can come from the proposal's own slot or a later slot. -/
theorem proposalPrefix_held_slot_lt (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ ((proposalPrefix S P rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.tree) :
    B.slot < s := by
  rw [proposalPrefix_fg S P rho hn hv] at hb
  by_cases hg : B.root = (S.params (pubOf E) hn).genesisRoot
  · rw [held_genesis_eq S P rho hn v i hb hg]
    exact hs
  · have hb' : B ∈ ((nativeTrace S P rho hn).state (rho.ownKey v)
        (nativeCutMap S P rho hn i)).fg.tree := by
      rw [nativeTrace_state_boundary]
      simpa only [Model.Run.ownKey, Equiv.apply_symm_apply,
        AsChainShape.State.node] using hb
    obtain ⟨j, hj, hc⟩ := nativeTrace_held_origin S P rho hn _ _ hb' hg
    have ht := nativeTrace_fg_before_tick S P rho hn hv he hc hj
    have hslot := (nativeTrace_accept_frame_step S P rho hn hc).2
    let gp := (S.params (pubOf E) hn).toParams
    have hstart : gp.slotTime (gp.slotOf ((nativeTrace S P rho hn).time j)) ≤
        (nativeTrace S P rho hn).time j :=
      Nat.findGreatest_spec (P := fun q => gp.slotTime q ≤ (nativeTrace S P rho hn).time j)
        (Nat.zero_le _) (by
          rw [gp.slotTime_zero]
          exact nativeTrace_time_nonneg S P rho hn hv j)
    have hlt : gp.slotTime B.slot < gp.slotTime s :=
      lt_of_le_of_lt ((gp.slotTime_strictMono.monotone hslot).trans hstart) ht
    exact gp.slotTime_strictMono.lt_iff_lt.mp hlt

end Consensus.Goldilocks.Dynasty.Simulation

end
