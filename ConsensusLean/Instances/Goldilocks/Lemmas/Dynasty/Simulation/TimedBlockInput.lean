module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockOrigin
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ProposalPrefix

public section
namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

theorem engineTickCuts_block_payload_valid (hv : rho.ExecutionValid)
    (v : V) (i : Nat) (t : Time)
    (he : rho.events[i]? = some (.tick v t))
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hc : Cut.ac l ∈ engineTickCuts S epochOf rho hn v t (rho.stateBefore i v))
    (b : (goldilocksNode (S.params (pubOf E) hn)).Blk) (hb : l.call = .block b) :
    (goldilocksNode (S.params (pubOf E) hn)).validPayload b := by
  classical
  rw [engineTickCuts_eq] at hc
  split at hc
  · rw [dutiesGossipCuts_eq] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨pre, post, s, hs, hd, hsel, hr⟩ :=
        dutiesCuts_block_proposal_origin S epochOf rho hn v _ _ l hc b hb
      obtain ⟨hpre, ht⟩ := scheduled_proposal_prefix_unique S epochOf hn t
        (hv.in_horizon _ (List.mem_of_getElem? he)).1 pre post s hs hd
      subst pre
      rw [← proposalPrefix_eq] at hr
      have hts : t = (S.params (pubOf E) hn).ts s :=
        ht.trans ((S.params (pubOf E) hn).slotTime_eq s)
      have he' : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)) := hts ▸ he
      obtain ⟨k, _, _, _, _, ha⟩ := scheduled_proposal_call S epochOf rho hn hv hs he' hsel
      apply native_proposal_release_payload_valid S epochOf rho hn v
        (proposalPrefix S epochOf rho v i t) (rho.ownKey v) k s hs hsel
        (hts ▸ ha.symm) ((proposalPrefix_now S epochOf rho hn v i t).trans ht) l hr b hb
    · exact (releaseCuts_gossip_no_ac S epochOf rho hn _ _ _ _ l hc).elim
  · simp at hc

omit [DecidableEq V] in
theorem dutiesGossipCuts_nonproposal_no_block
    (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty)
    (hd : ∀ s hs, .propose s hs ∉ ds)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hc : Cut.ac l ∈ dutiesGossipCuts S epochOf rho hn v t nd ds)
    (b : (goldilocksNode (S.params (pubOf E) hn)).Blk) (hb : l.call = .block b) : False := by
  rw [dutiesGossipCuts_eq] at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨pre, post, s, hs, he, _, _⟩ :=
      dutiesCuts_block_proposal_origin S epochOf rho hn v nd ds l hc b hb
    apply hd s hs
    rw [he]
    exact List.mem_append_right _ List.mem_cons_self
  · exact releaseCuts_gossip_no_ac S epochOf rho hn _ _ _ _ l hc

theorem timedCutsAt_block_payload_valid (hv : rho.ExecutionValid)
    (v : V) (i : Nat) (t : Time)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hc : (t, Cut.ac l) ∈ timedCutsAt S epochOf rho hn v i)
    (b : (goldilocksNode (S.params (pubOf E) hn)).Blk) (hb : l.call = .block b) :
    (goldilocksNode (S.params (pubOf E) hn)).validPayload b := by
  classical
  cases he : rho.events[i]? with
  | none => rw [timedCutsAt_none S epochOf rho hn v he] at hc; simp at hc
  | some e =>
    by_cases hnode : e.node = v
    · cases e with
      | tick w x =>
        dsimp only [Model.Event.node] at hnode
        subst w
        rw [timedCutsAt_tick S epochOf rho hn v i x he] at hc
        obtain ⟨c, hc, heq⟩ := List.mem_map.mp hc
        cases Prod.mk.inj heq |>.2
        exact engineTickCuts_block_payload_valid S epochOf rho hn hv v i x he l hc b hb
      | deliver w o x =>
        dsimp only [Model.Event.node] at hnode
        subst w
        rw [timedCutsAt_deliver S epochOf rho hn v i x o he] at hc
        obtain ⟨c, hc, heq⟩ := List.mem_map.mp hc
        cases Prod.mk.inj heq |>.2
        rcases List.mem_append.mp hc with hc | hc
        · exact visitCuts_block_payload_valid _ _ _ o l hc b hb
        · apply (dutiesGossipCuts_nonproposal_no_block S epochOf rho hn v x _ _ _ l hc b hb).elim
          intro s hs hm
          have ht := (hv.in_horizon _ (List.mem_of_getElem? he)).1
          change ShapeDuty.propose s hs ∈ (skeleton (pubOf E) S.vote).deliverDuties x at hm
          have hd := Goldilocks.Simulation.deliverDuties_eq (E := E) S x ht
          change (skeleton (pubOf E) S.vote).deliverDuties x = _ at hd
          rw [hd] at hm
          change ShapeDuty.propose s hs ∈ ([.poll x.toNat] : List (ShapeDuty S.vote.Kind)) at hm
          simp only [List.mem_singleton, reduceCtorEq] at hm
      | restart w x =>
        dsimp only [Model.Event.node] at hnode
        subst w
        rw [timedCutsAt_restart S epochOf rho hn v i x he] at hc
        obtain ⟨c, hc, heq⟩ := List.mem_map.mp hc
        cases Prod.mk.inj heq |>.2
        rw [restartCuts_eq] at hc
        change Cut.ac l ∈ [(Node.acCall (rho.ownKey v)
          (stateAt S epochOf rho hn v i).node x .restart).2] at hc
        cases Cut.ac.inj (List.mem_singleton.mp hc)
        cases hb
    · rw [timedCutsAt_other S epochOf rho hn v e.node i e he rfl hnode] at hc
      simp at hc

theorem nativeACTrace_block_payload_valid (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S epochOf rho hn).CallAt y k l)
    (b : (goldilocksNode (S.params (pubOf E) hn)).Blk) (hb : l.call = .block b) :
    (goldilocksNode (S.params (pubOf E) hn)).validPayload b := by
  have hcn := (nativeACTrace_callAt S epochOf rho hn y k l).mp hc
  obtain ⟨i, j, e, _, hg, _, _⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  exact timedCutsAt_block_payload_valid S epochOf rho hn hv e.node i _ l
    (List.mem_of_getElem? hg) b hb

end Consensus.Goldilocks.Dynasty.Simulation
