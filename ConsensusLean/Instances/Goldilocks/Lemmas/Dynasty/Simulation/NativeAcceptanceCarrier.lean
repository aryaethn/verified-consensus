module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.OwnCarrier
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptCarrier
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockInput

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Every actual tick block call supplies its own post-event carrier. The
selected proposal and its successful recording are recovered from the call,
rather than supplied as a scheduled-proposal assumption. -/
private theorem tick_block_carrier_source (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t))
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : .ac l ∈ engineTickCuts S epochOf rho hn v t (rho.stateBefore i v))
    {B : Blk (S.params (pubOf E) hn)} (hb : l.call = .block B) :
    ∃ p : Option (Wire (Fintype.card V) S.vote),
      let c := forwardObj (S.params (pubOf E) hn) (rho.ownKey v) t p B
      rho.releases v c t ∧
        CarrierBlocks (stateAt S epochOf rho hn v (i + 1)).fg.tree c ∧
        decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash c) c =
          some (rho.ownKey v, t, p, B) := by
  classical
  rw [engineTickCuts_eq] at hc
  split at hc
  · rw [dutiesGossipCuts_eq] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨pre, post, s, hs, hd, hsel, hr⟩ :=
        dutiesCuts_block_proposal_origin S epochOf rho hn v _ _ l hc B hb
      obtain ⟨hpre, ht⟩ := scheduled_proposal_prefix_unique S epochOf hn t
        (hv.in_horizon _ (List.mem_of_getElem? he)).1 pre post s hs hd
      subst pre
      rw [← proposalPrefix_eq] at hr
      have hts : t = (S.params (pubOf E) hn).ts s :=
        ht.trans ((S.params (pubOf E) hn).slotTime_eq s)
      subst t
      let nd := proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)
      have hcan := proposal_candidates S epochOf rho hn v nd s hs hsel
      cases hp : (NodeAsChainShape.propose
          (wireCodec (S.params (pubOf E) hn) S.vote (nd.st.1 hn).envelope.voteIO)
          (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E))))
          (nd.st.1 hn) s |>.2 with
      | none =>
        rw [hp] at hcan
        rw (config := { transparency := .default }) [hcan, releaseCuts_nil] at hr
        cases hr
      | some q =>
        obtain ⟨par, info, cs⟩ := q
        rw [hp] at hcan
        simp only [Option.map_some, Option.toList_some] at hcan
        rw (config := { transparency := .default }) [hcan, releaseCuts_cons] at hr
        split at hr
        · rename_i hready
          have hready' := Bool.and_eq_true_iff.mp hready
          rcases List.mem_append.mp hr with hr | hr
          · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr
            obtain ⟨j, _, hj⟩ := Node.blockLaws_block_prev _ _ _ _ _
              (blockLaws_recordOwnCuts _ _ _) k l B hk hb
            exact scheduled_recording_carrier_source S epochOf rho hn hv hs he hsel
              _ B hcan hready'.1 hready'.2 (List.mem_of_getElem? hj)
          · rw [releaseCuts_nil] at hr
            cases hr
        · rw [releaseCuts_nil] at hr
          cases hr
    · exact (releaseCuts_gossip_no_ac S epochOf rho hn _ _ _ _ l hc).elim
  · cases hc

/-- Every native AC acceptance has a carrier released in its actual engine
event. Tick recording and receipt traversal share the post-event source
universe, and the carrier stamp is the acceptance clock. -/
theorem nativeACTrace_acceptance_carrier (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeACTrace S epochOf rho hn).AcceptAt y k B) :
    ∃ (i : Nat)
        (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object),
      rho.events[i]? = some e ∧ e.node = rho.key y ∧
      e.time = (nativeACTrace S epochOf rho hn).time k ∧
      ∃ p : Option (Wire (Fintype.card V) S.vote),
        let c := forwardObj (S.params (pubOf E) hn) y e.time p B
        rho.releases (rho.key y) c e.time ∧
          CarrierBlocks (stateAt S epochOf rho hn (rho.key y) (i + 1)).fg.tree c ∧
          decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash c) c =
            some (y, e.time, p, B) := by
  obtain ⟨l, hc, hb⟩ := hc
  have hcn := (nativeACTrace_callAt S epochOf rho hn y k l).mp hc
  obtain ⟨i, j, e, he, hg, _, hnode⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  have hkey : e.node = rho.key y := by
    have h := hnode.symm.trans hcn.1
    simpa only [Model.Run.ownKey, rho.key.apply_symm_apply] using congrArg rho.key h
  have htime : e.time = (nativeACTrace S epochOf rho hn).time k := by
    rw [nativeACTrace_time_eq]
    exact (timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hg)).symm
  refine ⟨i, e, he, hkey, htime, ?_⟩
  have hown : rho.ownKey e.node = y := hnode.symm.trans hcn.1
  have hm := List.mem_of_getElem? hg
  cases e with
  | tick v t =>
    dsimp only [Model.Event.node, Model.Event.time] at hm hkey hown ⊢
    rw [timedCutsAt_tick S epochOf rho hn v i t he] at hm
    obtain ⟨c, hm, heq⟩ := List.mem_map.mp hm
    cases Prod.mk.inj heq |>.2
    obtain ⟨p, hr, hh, hd⟩ := tick_block_carrier_source S epochOf rho hn hv he hm hb
    refine ⟨p, ?_⟩
    simpa only [Model.Event.node, Model.Event.time, ← hkey, ← hown,
      Model.Run.ownKey, rho.key.apply_symm_apply] using
      (show _ ∧ _ ∧ _ from ⟨hr, hh, hd⟩)
  | deliver v o t =>
    dsimp only [Model.Event.node, Model.Event.time] at hm hkey hown ⊢
    rw [timedCutsAt_deliver S epochOf rho hn v i t o he] at hm
    obtain ⟨c, hm, heq⟩ := List.mem_map.mp hm
    cases Prod.mk.inj heq |>.2
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hm
      obtain ⟨a, _, ha⟩ := Node.blockLaws_block_prev _ _ _ _ _
        (blockLaws_visitCuts _ _ _ _) q l B hq hb
      obtain ⟨p, hr, hh, hd⟩ := receipt_acceptance_carrier S epochOf rho hn hv v i o t he B
        (List.mem_of_getElem? ha)
      have hclock := engineEventClock_eq S epochOf rho hn hv he rfl
      dsimp only [Model.Event.node, Model.Event.time] at hclock
      rw [engineEventClock_deliver] at hclock
      change (stateAt S epochOf rho hn v i).envelope.now = t at hclock
      have hr' : rho.releases v (forwardObj (S.params (pubOf E) hn)
          (rho.ownKey v) (stateAt S epochOf rho hn v i).envelope.now p B) t :=
        ⟨i, Or.inr ⟨o, he⟩, hr⟩
      refine ⟨p, ?_⟩
      simpa only [Model.Event.node, Model.Event.time, ← hkey, ← hown, hclock,
        Model.Run.ownKey, rho.key.apply_symm_apply] using
        (show _ ∧ _ ∧ _ from ⟨hr', hh, hd⟩)
    · apply (dutiesGossipCuts_nonproposal_no_block S epochOf rho hn v t _ _ _ l hm B hb).elim
      intro s hs hm
      have ht := (hv.in_horizon _ (List.mem_of_getElem? he)).1
      change ShapeDuty.propose s hs ∈ (skeleton (pubOf E) S.vote).deliverDuties t at hm
      have hd := Goldilocks.Simulation.deliverDuties_eq (E := E) S t ht
      change (skeleton (pubOf E) S.vote).deliverDuties t = _ at hd
      rw [hd] at hm
      change ShapeDuty.propose s hs ∈ ([.poll t.toNat] : List (ShapeDuty S.vote.Kind)) at hm
      simp only [List.mem_singleton, reduceCtorEq] at hm
  | restart v t =>
    dsimp only [Model.Event.node, Model.Event.time] at hm
    rw [timedCutsAt_restart S epochOf rho hn v i t he] at hm
    obtain ⟨c, hm, heq⟩ := List.mem_map.mp hm
    cases Prod.mk.inj heq |>.2
    rw [restartCuts_eq] at hm
    change Cut.ac l ∈ [(Node.acCall (rho.ownKey v)
      (stateAt S epochOf rho hn v i).node t .restart).2] at hm
    cases Cut.ac.inj (List.mem_singleton.mp hm)
    cases hb

end Consensus.Goldilocks.Dynasty.Simulation

end
