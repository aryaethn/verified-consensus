import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Population
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingRounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.PSync
import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
open Consensus Goldilocks

section
variable (sp : AC.ACParams) (tr : RunTrace (EpbsGoldilocks.epbsAC sp))
-- U: generic over the AC and the trace: instantiates at epbsAC as is.
#check @Compose.Growing.outage_two_mul_opponents_lt sp (EpbsGoldilocks.epbsAC sp) tr
#check @Compose.Growing.outage_classify sp (EpbsGoldilocks.epbsAC sp) tr
#check @Generic.faults_lt_q
-- S/R: needs a Growing.LocalRun (or an ACRun whose run_local gives one) of the ePBS trace.
#check @Generic.round_of_warm_at_of_healing sp.toParams (EpbsGoldilocks.epbsAC sp)
end
-- R-gold: stated over GoldilocksTrace / the chain-shape canonical trace.
#check @Compose.Growing.outage_bounds
#check @Obligations.Growing.message_service_psync_at
