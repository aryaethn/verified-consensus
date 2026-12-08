module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Lemmas.Model.Credentials

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Source authentication and selection hold for refused native block
calls as well as accepted ones. -/
theorem nativeTrace_block_call_credentials (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : ∃ acc, (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B acc)))
    (hh : rho.key y ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k)) :
    B.RootOk (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) ∧
      B.parent ≠ none ∧ B.proposer ∈ rho.sel (.proposer B.slot) := by
  obtain ⟨acc, hc⟩ := hc
  obtain ⟨hb, hp, ho⟩ := nativeTrace_block_call_observed S epochOf rho hn hv hc hh
  refine ⟨?_, hp, ?_⟩
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hp
    change B.root = Goldilocks.Simulation.dgOf rho.hash S.genesisRoot
      B.parent B.slot B.input B.fgPayload B.acPayload
    rw (config := { transparency := .default }) [Goldilocks.Simulation.dgOf_eq, hr]
    simpa only [headerOf_eq, hr] using hb
  · apply rho.selected_of_observed hv ho (Model.Obj.Contains.refl _) rfl
    intro b hb
    cases hb

/-- Credentials belong to the actual accepted block, including a recursive
descendant of the delivered object, rather than only the event's outer block. -/
theorem nativeTrace_block_credentials (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true)))
    (hh : rho.key y ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k)) :
    B.RootOk (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) ∧
      B.parent ≠ none ∧ B.proposer ∈ rho.sel (.proposer B.slot) := by
  exact nativeTrace_block_call_credentials S epochOf rho hn hv ⟨true, hc⟩ hh

/-- Every native block call at an honest reader has the unique selected
slot proposer, including calls rejected by the finality gadget. -/
theorem projectedTrace_block_call_credentials (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (projectedTrace S epochOf rho hn).BlockCallAt y k B)
    (hh : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    B.RootOk (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) ∧
      B.parent ≠ none ∧
      B.proposer = NodeAsChainShape.CanonicalTrace.runProposer rho hn B.slot := by
  obtain ⟨acc, hc⟩ := hc
  obtain ⟨hr, hp, hs⟩ := nativeTrace_block_call_credentials S epochOf rho hn hv
    ⟨acc, (projectedTrace_callAt S epochOf rho hn _ _ _).mp hc⟩
    (by simpa only [projectedTrace_time] using hh)
  have hcard := hv.selValid (.proposer B.slot)
  change (rho.sel (.proposer B.slot)).card = min 1 (Fintype.card V) at hcard
  rw [min_eq_left hn] at hcard
  obtain ⟨p, he⟩ := Finset.card_eq_one.mp hcard
  rw [he, Finset.mem_singleton] at hs
  refine ⟨hr, hp, ?_⟩
  rw [NodeAsChainShape.CanonicalTrace.runProposer_eq, he]
  simpa using hs

end Consensus.Goldilocks.Dynasty.Simulation

end
