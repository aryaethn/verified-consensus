module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptCarrier
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.PostCarrierDeadline

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
  (hn : 1 ≤ Fintype.card V)

/-- An actual receipt acceptance supplies its own receiver carrier and serves
a later native reader before the deadline. The source universe is post-event;
no later source event or proposer honesty is required. -/
theorem receipt_acceptance_ready_before_call (hv : rho.ExecutionValid)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    {v : V} {i : Nat} {o : Wire (Fintype.card V) S.vote} {t : Time}
    (he : rho.events[i]? = some (.deliver v o t))
    {B : Blk (S.params (pubOf E) hn)}
    (hc : .fg (.block B true) ∈ visitCuts (stateAt S P rho hn v i).envelope.voteIO
      (Model.digests rho.hash o) (stateAt S P rho hn v i) o)
    (hs : 0 < B.slot) {y : Fin (Fintype.card V)} {j : Nat} {D c : Time}
    (hsourceTime : t < D) (hhonest : rho.point.HonestAt v t)
    (hhor : D ≤ rho.horizon) (hdelay : E.ΔAC ≤ c + 1)
    (hτ : t ≤ D - E.ΔAC) (hstart : max 0 g + E.ΔAC ≤ D)
    (hready : rho.point.Ready c (rho.key y) D)
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcall : (nativeACTrace S P rho hn).CallAt y j l)
    (hread : D ≤ (nativeACTrace S P rho hn).time j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S P rho hn v (i + 1)).fg.tree ⊆ U)
    (hreader : ((nativeTrace S P rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S P rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S P rho hn).AcceptAt y k B ∧
      (nativeACTrace S P rho hn).time k < D := by
  obtain ⟨p, hrel, hheld, hd⟩ := receipt_acceptance_carrier S P rho hn hv v i o t he B hc
  have hr : rho.releases v (forwardObj (S.params (pubOf E) hn) (rho.ownKey v)
      (stateAt S P rho hn v i).envelope.now p B) t := ⟨i, Or.inr ⟨o, he⟩, hrel⟩
  have hstamp : v ∉ rho.faultyAt (stateAt S P rho hn v i).envelope.now :=
    fun hf => hhonest (rho.faultyAt_mono (now_le_event S P rho hn hv v he) hf)
  exact post_published_carrier_ready_before_call S P rho hn hv hnet v i he
    hsourceTime hheld hd hs hr hhonest hstamp hhor hdelay hτ hstart hready
    hcall hread hU hsrc hreader hFB

end Consensus.Goldilocks.Dynasty.Simulation

end
