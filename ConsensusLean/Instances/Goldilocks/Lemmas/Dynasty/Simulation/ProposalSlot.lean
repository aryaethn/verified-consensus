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
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- No held parent can come from the proposal's own slot or a later slot. -/
theorem proposalPrefix_held_slot_lt (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.tree) :
    B.slot < s := by
  rw [proposalPrefix_fg S epochOf rho hn hv] at hb
  by_cases hg : B.root = (S.params (pubOf E) hn).genesisRoot
  · rw [held_genesis_eq S epochOf rho hn v i hb hg]
    exact hs
  · have hb' : B ∈ ((nativeTrace S epochOf rho hn).state (rho.ownKey v)
        (nativeCutMap S epochOf rho hn i)).fg.tree := by
      rw [nativeTrace_state_boundary]
      simpa only [Model.Run.ownKey, Equiv.apply_symm_apply,
        AsChainShape.State.node] using hb
    obtain ⟨j, hj, hc⟩ := nativeTrace_held_origin S epochOf rho hn _ _ hb' hg
    have ht := nativeTrace_fg_before_tick S epochOf rho hn hv he hc hj
    have hslot := (nativeTrace_accept_frame_step S epochOf rho hn hc).2
    let gp := (S.params (pubOf E) hn).toParams
    have hstart : gp.slotTime (gp.slotOf ((nativeTrace S epochOf rho hn).time j)) ≤
        (nativeTrace S epochOf rho hn).time j :=
      Nat.findGreatest_spec (P := fun q => gp.slotTime q ≤ (nativeTrace S epochOf rho hn).time j)
        (Nat.zero_le _) (by
          rw [gp.slotTime_zero]
          exact nativeTrace_time_nonneg S epochOf rho hn hv j)
    have hlt : gp.slotTime B.slot < gp.slotTime s :=
      lt_of_le_of_lt ((gp.slotTime_strictMono.monotone hslot).trans hstart) ht
    exact gp.slotTime_strictMono.lt_iff_lt.mp hlt

/-- An observed proposal in this slot cannot collide with an earlier held
block at its honest proposal prefix unless the run observes a hash collision. -/
theorem proposalPrefix_fresh (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {v : V} {i s : Nat} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hh : v ∉ rho.faultyAt ((S.params (pubOf E) hn).ts s))
    {B : Blk (S.params (pubOf E) hn)}
    (hB : blockObj (S.params (pubOf E) hn) B ∈ rho.Observed)
    (hroot : B.root = taggedRoot S.genesisRoot
      (rho.hash (headerOf (S.params (pubOf E) hn) B))) (hslot : B.slot = s) :
    ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.blocks
      B.root = none := by
  classical
  let pre := ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn)
  change pre.fg.blocks B.root = none
  cases hc : pre.fg.blocks B.root with
  | none => rfl
  | some C =>
    have reach : Store.Reachable AsChainShape.encodeAC
        (goldilocksNode (S.params (pubOf E) hn)).genesisPayload pre.fg := by
      rw [proposalPrefix_fg S epochOf rho hn hv]
      exact engine_reachable S epochOf rho hn v i
    have cr : C.root = B.root := Store.root_eq_key reach hc
    have cm : C ∈ pre.fg.tree := by change pre.fg.blocks C.root = some C; rwa [cr]
    have cs := proposalPrefix_held_slot_lt S epochOf rho hn hv hs he cm
    obtain ⟨k, l, _, _, time, state, _⟩ :=
      scheduled_proposal_native_call S epochOf rho hn hv hs he hsel
    have cm' : C ∈ ((nativeTrace S epochOf rho hn).state (rho.ownKey v) k).fg.tree := by
      rw [state]; exact cm
    have cg : C.root ≠ (S.params (pubOf E) hn).genesisRoot := by
      rw [cr, hroot]
      exact Goldilocks.Simulation.taggedRoot_ne _ _
    obtain ⟨auth, _, obs⟩ := nativeTrace_held_authenticated S epochOf rho hn hv _ k _
      (fun j hj => (nativeTrace_time_mono S epochOf rho hn hv hj.le).trans_eq time)
      (by simpa only [Model.Run.ownKey, Equiv.apply_symm_apply] using hh) cm' cg
    have eqhash := congrArg (rawRoot S.genesisRoot) (auth.symm.trans (cr.trans hroot))
    simp only [Goldilocks.Simulation.rawRoot_taggedRoot] at eqhash
    have eqheader : headerOf (S.params (pubOf E) hn) C =
        headerOf (S.params (pubOf E) hn) B := by
      by_contra ne
      exact hcol ⟨_, _, ne, ⟨_, obs, rfl⟩, ⟨_, hB, rfl⟩, eqhash⟩
    have eqslot := congrArg Blocks.Header.pos eqheader
    change C.slot = B.slot at eqslot
    omega

end Consensus.Goldilocks.Dynasty.Simulation

end
