module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierIndex
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceInput
public import ConsensusLean.Instances.Goldilocks.Results.Spec.NodeCanonicalTrace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroProposer

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Admission's parent is actually held before the native call, with a strictly
smaller slot. Registry replay, not stock store reachability, supplies the bound. -/
theorem nativeTrace_accept_parent {y : Fin (Fintype.card V)} {k : Nat}
    {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true))) :
    ∃ Pb, B.parent = some Pb.root ∧ Pb.slot < B.slot ∧
      Pb ∈ ((nativeTrace S epochOf rho hn).state y k).fg.tree := by
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hc.2
  obtain ⟨next, ha, _, _⟩ := timedMicroState_accept_next S epochOf rho hn e.node i j _ B hg
  obtain ⟨pr, cs, hp, _, hpr, _, ht, _⟩ := Store.onBlock_eq_some ha
  obtain ⟨Pb, hb⟩ := Option.isSome_iff_exists.mp hpr
  have hr := timedMicroState_reachable S epochOf rho hn e.node i j
  have hroot := Store.root_eq_key hr hb
  have hmem : Pb ∈ (timedMicroState S epochOf rho hn e.node i j).fg.tree := by
    change (timedMicroState S epochOf rho hn e.node i j).fg.blocks Pb.root = some Pb
    rwa [hroot]
  have hslot := (Store.stateTransition_slot ht).2.2
  change ((timedMicroState S epochOf rho hn e.node i j).fg.σ pr).s < B.slot at hslot
  rw [← hroot, Store.block_slot hr hmem] at hslot
  refine ⟨Pb, hp.trans (congrArg some hroot.symm), hslot, ?_⟩
  rw [← hc.1, hnode, hk, nativeTrace_state_at S epochOf rho hn he
    (List.getElem?_eq_some_iff.mp hg).1.le]
  exact hmem

/-- The block part of the driven AC contract uses actual earlier recipient
acceptances, including parents received earlier within the same engine event. -/
theorem nativeACTrace_blocks (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hh : rho.key y ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time k))
    (hc : (nativeACTrace S epochOf rho hn).AcceptAt y k B) :
    B.proposer = NodeAsChainShape.CanonicalTrace.runProposer rho hn B.slot ∧
      B.slot ≤ (S.params (pubOf E) hn).slot ((nativeACTrace S epochOf rho hn).time k) ∧
      ∃ Pb, B.parent = some Pb.root ∧ Pb.slot < B.slot ∧
        (Pb.root = (S.params (pubOf E) hn).genesisRoot ∨
          ∃ j < k, (nativeACTrace S epochOf rho hn).AcceptAt y j Pb) := by
  obtain ⟨l, hc, hl⟩ := hc
  have hcn := (nativeACTrace_callAt S epochOf rho hn y k l).mp hc
  obtain ⟨a, hk, ha⟩ := nativeTrace_block_prev S epochOf rho hn hcn hl
  obtain ⟨i, j, e, he, hg, hka, hnode⟩ := nativeTrace_origin S epochOf rho hn ha.2
  obtain ⟨_, htime, _⟩ := accepted_nativeACTrace_at S epochOf rho hn he hg
  have heq : (nativeTrace S epochOf rho hn).time a =
      (nativeACTrace S epochOf rho hn).time k := by
    rw [hk, hka, Nat.add_assoc]
    exact (nativeTrace_at S epochOf rho hn he hg).2.1.trans htime.symm
  have hcred := nativeTrace_block_proposer_credential S epochOf rho hn hv ha (heq ▸ hh)
  have hcard := hv.selValid (.proposer B.slot)
  change (rho.sel (.proposer B.slot)).card = min 1 (Fintype.card V) at hcard
  rw [min_eq_left hn] at hcard
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hprop : B.proposer = NodeAsChainShape.CanonicalTrace.runProposer rho hn B.slot := by
    rw [hp, Finset.mem_singleton] at hcred
    rw [NodeAsChainShape.CanonicalTrace.runProposer_eq, hp]
    simpa using hcred
  refine ⟨hprop, ?_, ?_⟩
  · have hs := (nativeTrace_accept_frame_step S epochOf rho hn ha).2
    simpa only [heq] using hs
  · obtain ⟨Pb, hpar, hslot, hmem⟩ := nativeTrace_accept_parent S epochOf rho hn ha
    refine ⟨Pb, hpar, hslot, ?_⟩
    by_cases hgen : Pb.root = (S.params (pubOf E) hn).genesisRoot
    · exact Or.inl hgen
    · obtain ⟨b, hb, hac⟩ := nativeTrace_held_origin S epochOf rho hn y a hmem hgen
      obtain ⟨l', hcall, hblock⟩ := nativeTrace_accept_next S epochOf rho hn hac
      exact Or.inr ⟨b + 1, by omega, l',
        (nativeACTrace_callAt S epochOf rho hn y (b + 1) l').mpr hcall, hblock⟩

/-- Dynamic honesty supplies precisely the block field consumed by driven
prefixes. No additional universe, collision or ancestry premise is required. -/
theorem projectedTrace_blocks (hv : rho.ExecutionValid)
    {H : Time → Set (Fin (Fintype.card V))}
    (hH : ∀ t y, y ∈ H t → rho.key y ∉ rho.faultyAt t)
    (y : Fin (Fintype.card V)) (k : Nat) (B : Blk (S.params (pubOf E) hn))
    (hh : y ∈ H ((projectedTrace S epochOf rho hn).projAC.time k))
    (hc : (projectedTrace S epochOf rho hn).projAC.AcceptAt y k B)
    (_hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    B.proposer = NodeAsChainShape.CanonicalTrace.runProposer rho hn B.slot ∧
      B.slot ≤ (S.params (pubOf E) hn).slot ((projectedTrace S epochOf rho hn).projAC.time k) ∧
      ∃ Pb, B.parent = some Pb.root ∧ Pb.slot < B.slot ∧
        (Pb.root = (S.params (pubOf E) hn).genesisRoot ∨
          ∃ j < k, (projectedTrace S epochOf rho hn).projAC.AcceptAt y j Pb) := by
  rw [projectedTrace_projAC] at hh hc ⊢
  exact nativeACTrace_blocks S epochOf rho hn hv (hH _ y hh) hc

end Consensus.Goldilocks.Dynasty.Simulation
