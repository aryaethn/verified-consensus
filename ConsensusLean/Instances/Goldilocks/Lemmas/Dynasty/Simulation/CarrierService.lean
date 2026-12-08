module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierEngineDecode
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierReceipt

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A stored native carrier supplies its own recursive decoder and reachable
source witnesses. The receiver needs only the consumer universe, ancestry,
freshness and clock transport, not an independently assumed wire simulation. -/
theorem stored_carrier_visit_accepts (hv : rho.ExecutionValid)
    (v : V) (i : Nat) (root : Nat) (o : Wire (Fintype.card V) S.vote)
    (ho : (stateAt S epochOf rho hn v i).envelope.wrappers root = some o)
    (st : AsChainShape.State (S.params (pubOf E) hn)
      (canonicalRegistry (Fintype.card V) epochOf) S.vote)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v i).fg.tree ⊆ U)
    (hr : Store.Reachable AsChainShape.encodeAC
      (goldilocksNode (S.params (pubOf E) hn)).genesisPayload st.fg)
    (hsub : (NodeAsChainShape.visit
      (wireCodec (S.params (pubOf E) hn) S.vote st.envelope.voteIO)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true))
      (Model.digests rho.hash o) st o).fg.tree ⊆ U)
    (htime : (stateAt S epochOf rho hn v i).envelope.now ≤ st.envelope.now)
    (hanc : ∀ B ∈ (stateAt S epochOf rho hn v i).fg.tree, B.root = root →
      Goldilocks.Anc U (NodeAsChainShape.visit
        (wireCodec (S.params (pubOf E) hn) S.vote st.envelope.voteIO)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true))
        (Model.digests rho.hash o) st o).fg.F B)
    (hfresh : ∀ B ∈ (stateAt S epochOf rho hn v i).fg.tree, B.root = root → B ∉ st.fg.tree) :
    ∃ B, B.root = root ∧ B ∈ (stateAt S epochOf rho hn v i).fg.tree ∧
      ∃ k : Nat, (visitCuts st.envelope.voteIO (Model.digests rho.hash o) st o)[k]? =
        some (.fg (.block B true)) := by
  obtain ⟨t, p, B, hd, hroot, ht⟩ :=
    (stateAt_wrappersDecoded S epochOf rho hn hv v i).stored root o ho
  have hd' : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some ((stateAt S epochOf rho hn v i).envelope.self, t, p, B) := hd
  have hb := stored_forward_mem S epochOf rho hn v i root ho (Model.Obj.Contains.refl _) hd'
  refine ⟨B, hroot, hb, ?_⟩
  apply forward_visit_accepts st.envelope.voteIO _ hU B o st _ t p hd' hr hsub
    (hanc B hb hroot) (ht.trans htime) (hfresh B hb hroot)
  intro q tq pq C hq hqd
  exact ⟨(stateAt S epochOf rho hn v i).fg, engine_reachable S epochOf rho hn v i, hsrc,
    stored_forward_mem S epochOf rho hn v i root ho hq hqd⟩

/-- Delivery of a stored carrier supplies an indexed acceptance before a later
reader. An already-held child uses its earlier native acceptance; a fresh child
uses the actual recursive receipt. Neither case assumes freshness or a receiver
reachability witness from the caller. -/
theorem stored_carrier_delivered_before (hv : rho.ExecutionValid)
    (v : V) (i : Nat) (root : Nat) (o : Wire (Fintype.card V) S.vote)
    (ho : (stateAt S epochOf rho hn v i).envelope.wrappers root = some o)
    (hg : root ≠ (S.params (pubOf E) hn).genesisRoot)
    {w : V} {j r : Nat} {u d : Time}
    (he : rho.events[j]? = some (.deliver w o u)) (hjr : j < r) (hud : u < d)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v i).fg.tree ⊆ U)
    (hsub : (NodeAsChainShape.visit
      (wireCodec (S.params (pubOf E) hn) S.vote
        (stateAt S epochOf rho hn w j).envelope.voteIO)
      (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true))
      (Model.digests rho.hash o) (stateAt S epochOf rho hn w j) o).fg.tree ⊆ U)
    (htime : (stateAt S epochOf rho hn v i).envelope.now ≤
      (stateAt S epochOf rho hn w j).envelope.now)
    (hanc : ∀ B ∈ (stateAt S epochOf rho hn v i).fg.tree, B.root = root →
      Goldilocks.Anc U (NodeAsChainShape.visit
        (wireCodec (S.params (pubOf E) hn) S.vote
          (stateAt S epochOf rho hn w j).envelope.voteIO)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true))
        (Model.digests rho.hash o) (stateAt S epochOf rho hn w j) o).fg.F B) :
    ∃ B, B.root = root ∧ B ∈ (stateAt S epochOf rho hn v i).fg.tree ∧
      ∃ a < nativeCutMap S epochOf rho hn r,
        (nativeACTrace S epochOf rho hn).AcceptAt (rho.ownKey w) a B ∧
        (nativeACTrace S epochOf rho hn).time a < d := by
  classical
  obtain ⟨t, p, B, hd, hroot, _⟩ :=
    (stateAt_wrappersDecoded S epochOf rho hn hv v i).stored root o ho
  have hb := stored_forward_mem S epochOf rho hn v i root ho (Model.Obj.Contains.refl _) hd
  refine ⟨B, hroot, hb, ?_⟩
  by_cases hheld : B ∈ (stateAt S epochOf rho hn w j).fg.tree
  · obtain ⟨a, ha, hac, hat⟩ := held_nativeACTrace_before S epochOf rho hn hv he hud B
      (hroot ▸ hg) hheld
    exact ⟨a, ha.trans_le (nativeCutMap_mono S epochOf rho hn hjr.le), hac, hat⟩
  · have hfresh : ∀ C ∈ (stateAt S epochOf rho hn v i).fg.tree, C.root = root →
        C ∉ (stateAt S epochOf rho hn w j).fg.tree := by
      intro C hC hCr
      have hCB := hU.1 (hsrc hC) (hsrc hb) (hCr.trans hroot.symm)
      simpa only [hCB] using hheld
    obtain ⟨C, hCr, hC, hc⟩ := stored_carrier_visit_accepts S epochOf rho hn hv v i root o ho
      (stateAt S epochOf rho hn w j) hU hsrc (engine_reachable S epochOf rho hn w j) hsub htime
      hanc hfresh
    have hCB := hU.1 (hsrc hC) (hsrc hb) (hCr.trans hroot.symm)
    subst C
    exact delivered_carrier_accepts_before S epochOf rho hn he B hc hjr
      ((now_le_event S epochOf rho hn hv w he).trans_lt hud)

end Consensus.Goldilocks.Dynasty.Simulation
