module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Reach
public import ConsensusLean.ProtocolBlocks.Proofs.FGSafety.Main
public import ConsensusLean.ProtocolBlocks.Proofs.FGStore.Main
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable (ep : EpbsParams) (p : Model.Public) (hn : 0 < p.n)

/-- The ePBS clock uses the shared FG chain engine, including its accountable-safety result. -/
theorem fg_safety : FG.FGSafetyAt (clock ep p hn).toParams.fg :=
  ProtocolBlocks.FG.fg_safety _

/-- The shared single-store results specialize to the ePBS beacon payload. -/
theorem fg_store_local : Store.FGStoreLocalAt (clock ep p hn).toParams (Header p.n) :=
  ProtocolBlocks.Store.fg_store_local _ _

variable {ep p hn} {proposer : Nat → Fin p.n}
  {dg : Digest (List (FG.Att p.n)) (Header p.n)} {self : Fin p.n}
  {cfg : Node.Config (epbsAC (clock ep p hn))} {start : State p.n}

/-- FG reachability is independent of the AC start and the AC interface requirements. -/
theorem fg_reachable_of_node_reachable (h : Node.Reachable proposer dg self cfg start) :
    cfg.st.fg.Reachable (epbsAC (clock ep p hn)).genesisPayload := by
  induction h with
  | refl => exact .refl
  | @tail c c' _ hstep ih =>
    obtain ⟨e, t, _, _, _, hst, _, _⟩ := hstep
    rw [hst]
    exact (Compose.exec_fg (A := epbsAC (clock ep p hn)) proposer dg self c.st t e ih).1

/-- The ePBS node's frame is well formed at every reachable configuration. -/
theorem frame_ok_of_node_reachable (h : Node.Reachable proposer dg self cfg start) :
    FrameOK cfg.st.fg.toFrame :=
  (fg_store_local ep p hn).frameRealization _ _ (fg_reachable_of_node_reachable h)

/-- On a reachable ePBS node, ancestry between held frame endpoints agrees with ancestry in
its accepted FG tree. -/
theorem frame_anc_of_store_anc (h : Node.Reachable proposer dg self cfg start)
    {B C : NodeBlock (clock ep p hn).toParams (Header p.n)}
    (hB : B ∈ cfg.st.fg.toFrame.tree) (hC : C ∈ cfg.st.fg.toFrame.tree)
    (hBC : cfg.st.fg.Anc B C) : cfg.st.fg.toFrame.Anc B C :=
  ProtocolBlocks.Frame.anc_tree_of_anc_U
    (((fg_store_local ep p hn).acceptedTree _ _ (fg_reachable_of_node_reachable h)).2.1)
    (frame_ok_of_node_reachable h) (fun _ hx => hx.1) hB hBC hC

end Consensus.EpbsGoldilocks

end
