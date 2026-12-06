module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication
import ConsensusLean.Lemmas.Model.Credentials

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Credentials belong to the actual accepted block, including a recursive
descendant of the delivered object, rather than only the event's outer block. -/
theorem nativeTrace_block_credentials (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S P rho hn).CallAt y k (.fg (.block B true)))
    (hh : rho.key y ∉ rho.faultyAt ((nativeTrace S P rho hn).time k)) :
    B.RootOk (Goldilocks.Simulation.dgOf rho.hash S.genesisRoot) ∧
      B.parent ≠ none ∧ B.proposer ∈ rho.sel (.proposer B.slot) := by
  obtain ⟨hb, hp, ho⟩ := nativeTrace_block_observed S P rho hn hv hc hh
  refine ⟨?_, hp, ?_⟩
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hp
    change B.root = Goldilocks.Simulation.dgOf rho.hash S.genesisRoot
      B.parent B.slot B.input B.fgPayload B.acPayload
    rw (config := { transparency := .default }) [Goldilocks.Simulation.dgOf_eq, hr]
    simpa only [headerOf_eq, hr] using hb
  · apply rho.selected_of_observed hv ho (Model.Obj.Contains.refl _) rfl
    intro b hb
    cases hb

end Consensus.Goldilocks.Dynasty.Simulation

end
