module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierEngineDecode
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierReceipt

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- A stored native carrier supplies its own recursive decoder and reachable
source witnesses. The receiver needs only the consumer universe, ancestry,
freshness and clock transport, not an independently assumed wire simulation. -/
theorem stored_carrier_visit_accepts (hv : rho.ExecutionValid)
    (v : V) (i : Nat) (root : Nat) (o : Wire (Fintype.card V) S.vote)
    (ho : (stateAt S P rho hn v i).envelope.wrappers root = some o)
    (st : AsChainShape.State (S.params (pubOf E) hn)
      (policyRegistry (P (Fintype.card V))) S.vote)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S P rho hn v i).fg.tree ⊆ U)
    (hr : Store.Reachable AsChainShape.encodeAC
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload st.fg)
    (hsub : (NodeAsChainShape.visit
      (wireCodec (S.params (pubOf E) hn) S.vote st.envelope.voteIO)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true))
      (Model.digests rho.hash o) st o).fg.tree ⊆ U)
    (htime : (stateAt S P rho hn v i).envelope.now ≤ st.envelope.now)
    (hanc : ∀ B ∈ (stateAt S P rho hn v i).fg.tree, B.root = root →
      Goldilocks.Anc U (NodeAsChainShape.visit
        (wireCodec (S.params (pubOf E) hn) S.vote st.envelope.voteIO)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true))
        (Model.digests rho.hash o) st o).fg.F B)
    (hfresh : ∀ B ∈ (stateAt S P rho hn v i).fg.tree, B.root = root → B ∉ st.fg.tree) :
    ∃ B, B.root = root ∧ B ∈ (stateAt S P rho hn v i).fg.tree ∧
      ∃ k : Nat, (visitCuts st.envelope.voteIO (Model.digests rho.hash o) st o)[k]? =
        some (.fg (.block B true)) := by
  obtain ⟨t, p, B, hd, hroot, ht⟩ :=
    (stateAt_wrappersDecoded S P rho hn hv v i).stored root o ho
  have hd' : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some ((stateAt S P rho hn v i).envelope.self, t, p, B) := hd
  have hb := stored_forward_mem S P rho hn v i root ho (Model.Obj.Contains.refl _) hd'
  refine ⟨B, hroot, hb, ?_⟩
  apply forward_visit_accepts st.envelope.voteIO _ hU B o st _ t p hd' hr hsub
    (hanc B hb hroot) (ht.trans htime) (hfresh B hb hroot)
  intro q tq pq C hq hqd
  exact ⟨(stateAt S P rho hn v i).fg, engine_reachable S P rho hn v i, hsrc,
    stored_forward_mem S P rho hn v i root ho hq hqd⟩

end Consensus.Goldilocks.Dynasty.Simulation
