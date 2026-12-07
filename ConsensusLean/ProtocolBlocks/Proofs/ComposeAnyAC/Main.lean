module
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Node

public section

/-! # Goldilocks milestone Compose/AnyAC

The interface and node consequences hold for every protocol-specific viability predicate. -/

namespace Consensus.ProtocolBlocks.Compose

open Goldilocks Goldilocks.Compose

/-- **Compose/AnyAC, the interface.** -/
theorem compose_interface_statements (P : Goldilocks.Params) (FGP : Type) (A : ACInterface P FGP)
    (V : HeadViability P.n FGP A.Payload A.State A.Msg) : InterfaceStatements A V :=
  { tipsNested := tips_nested A
    proposalParentHeld := proposal_parent_held A
    sourceHeld := source_held A
    dutyHeadsHeld := duty_heads_held A }

/-- **Compose/AnyAC, the node.** -/
theorem compose_node_statements (P : Goldilocks.Params) (A : NodeAC P) (proposer : Nat → Fin P.n)
    (dg : Digest (List (FG.Att P.n)) A.Payload) (self : Fin P.n)
    (V : HeadViability P.n (List (FG.Att P.n)) A.Payload A.State A.Msg) :
    NodeStatements proposer dg self V :=
  { finalizedMonotone := finalized_monotone proposer dg self
    restartKeepsFG := restart_keeps_fg self
    honestBlockAccepted := honest_block_accepted proposer dg self
    tickOrder := tick_order proposer dg self
    signedOnlyInTicks := signed_only_in_ticks proposer dg self
    execIsCutChain := exec_is_cut_chain proposer dg self
    acStatesReachable := ac_states_reachable proposer dg self
    fgStatesReachable := fg_states_reachable proposer dg self
    recordIsClientRun := record_is_client_run proposer dg self
    sourcesHeld := sources_held proposer dg self
    acSeesAcceptedBlocks := ac_sees_accepted_blocks proposer dg self }

end Consensus.ProtocolBlocks.Compose

end
