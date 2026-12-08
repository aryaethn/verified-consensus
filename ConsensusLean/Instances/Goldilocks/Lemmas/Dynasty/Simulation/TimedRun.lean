module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedWire
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRunInit
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRunPhase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Goldilocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedGroupCredentials
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedOwnBlock
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCarriedOrder

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- The native dynasty history satisfies the growing-fault local contract,
with actual engine starts and the ordinary own-block origin. -/
theorem projectedTrace_localRun (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) :
    Growing.LocalRunWith
      (OnBlockLaw.dynasty (canonicalRegistry (Fintype.card V) epochOf)
        (AsChainShape.encodeAC (sp := S.params (pubOf E) hn)))
      (nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn)
        (NodeAsChainShape.CanonicalTrace.runProposer rho hn)
        (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot))
      (NodeAsChainShape.CanonicalTrace.runProposer rho hn)
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (fun t => {y | rho.key y ∉ rho.faultyAt t})
      (fun v : AC.Vote (Fintype.card V) => v.val) (projectedTrace S epochOf rho hn)
      (nativeACTrace S epochOf rho hn).init where
  antitone := by
    intro s t hst y hy hf
    exact hy (rho.faultyAt_mono hst hf)
  init := fun y _ => projectedTrace_init S epochOf rho hn y
  grouped := fun _ _ _ hc _ => projectedTrace_grouped S epochOf rho hn hv _ _ hc
  cutLaw := fun _ _ _ hc _ => projectedTrace_cutStepWith S epochOf rho hn hc
  wire := fun _ _ _ _ hy hg => projectedTrace_wire S epochOf rho hn hv hcol _ hy hg
  proposerCredential := fun _ _ _ _ hy hg =>
    projectedTrace_group_proposerCredential S epochOf rho hn hv _ hy hg
  time_nonneg := projectedTrace_time_nonneg S epochOf rho hn hv
  time_mono := projectedTrace_time_mono S epochOf rho hn hv
  finite := projectedTrace_finite S epochOf rho hn
  phase_order := fun _ _ _ _ _ _ _ _ _ hg hg' hj _ =>
    projectedTrace_phase_order S epochOf rho hn hv _ _ hg hg' hj
  tick_public := fun _ _ _ _ hg => projectedTrace_tick_public S epochOf rho hn hv _ _ hg
  tick_unique := fun _ _ _ _ _ hg hg' =>
    projectedTrace_tick_unique S epochOf rho hn hv _ _ hg hg'
  tick_of_awake := fun _ _ hy _ hp hw =>
    projectedTrace_tick_of_awake S epochOf rho hn hv _ _ hy hp hw
  awake_in_horizon := fun _ _ _ hw => projectedTrace_awake_in_horizon S epochOf rho hn hw
  awake_of_call := fun _ _ _ hc => projectedTrace_awake_of_call S epochOf rho hn hv hc
  restart_of_sleep := fun _ _ _ hy hc hu huk hs hp =>
    projectedTrace_restart_of_sleep S epochOf rho hn hv hy hc hu huk hs hp
  restart_at_wake := fun _ _ _ hy hu huv hs hw =>
    projectedTrace_restart_at_wake S epochOf rho hn hv hy hu huv hs hw
  sleep_of_restart := fun _ _ _ hr => projectedTrace_sleep_of_restart S epochOf rho hn hv hr
  block_unforgeable := fun _ _ _ hy hc hh =>
    projectedTrace_block_unforgeable S epochOf rho hn hv hcol hc hy hh
  att_unforgeable := fun _ _ _ _ hc hh =>
    projectedTrace_att_unforgeable S epochOf rho hn hv hc hh
  msg_unforgeable := fun _ _ _ _ hc hh =>
    projectedTrace_msg_unforgeable S epochOf rho hn hv hc hh

/-- The native run retains the engine's starts and ordinary own-block origin. -/
theorem projectedTrace_goldilocksRun (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) :
    Growing.GoldilocksRunWith
      (OnBlockLaw.dynasty (canonicalRegistry (Fintype.card V) epochOf)
        (AsChainShape.encodeAC (sp := S.params (pubOf E) hn)))
      (nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn)
        (NodeAsChainShape.CanonicalTrace.runProposer rho hn)
        (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot))
      (NodeAsChainShape.CanonicalTrace.runProposer rho hn)
      (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) (projectedTrace S epochOf rho hn)
      (nativeACTrace S epochOf rho hn).init where
  toLocalRun := projectedTrace_localRun S epochOf rho hn hv hcol
  genesis_root_ok := by
    simp only [Block.RootOk, Params.genesisBlock]
    rw (config := { transparency := .default }) [Goldilocks.Simulation.dgOf_eq]
  vstart := nativeACTrace_voteStart S epochOf rho hn

end Consensus.Goldilocks.Dynasty.Simulation
end
