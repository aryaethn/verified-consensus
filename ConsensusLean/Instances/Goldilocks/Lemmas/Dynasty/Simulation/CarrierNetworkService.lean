module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptService
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierService

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Network service for an actual stored native carrier. The network supplies
holding, not admission: the receipt's universe, ancestry and clock transport
remain explicit. A self-release uses its own earlier acceptance witness rather
than inventing a delivery event. Both branches return the exact source block. -/
theorem publication_carrier_accepted_before (hv : rho.ExecutionValid)
    (v : V) (i : Nat) (B : Blk (S.params (pubOf E) hn))
    (hb : B ∈ (stateAt S epochOf rho hn v i).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot)
    (o : Wire (Fintype.card V) S.vote)
    (ho : (stateAt S epochOf rho hn v i).envelope.wrappers B.root = some o)
    {dl dlF : Time → Time} {cut : Time}
    (hnet : rho.log.Delivers rho.point dl dlF cut)
    {s b d : Time} (hrel : rho.releases v o s)
    (hs : rho.point.HonestAt v s) (hrow : ¬ rho.log.fgAtt o)
    {w : V} (hsb : s ≤ b) (hcut : dl b ≤ cut) (hhor : dl b ≤ rho.point.horizon)
    (hh : rho.point.HonestAt w (dl b)) (hawake : rho.point.AwakeOnClosed w b (dl b))
    {r : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[r]? = some e) (hread : dl b < e.time) (hdeadline : dl b < d)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v i).fg.tree ⊆ U)
    (hreceipt : ∀ j < r, ∀ u ≤ dl b, rho.events[j]? = some (.deliver w o u) →
      (NodeAsChainShape.visit
        (wireCodec (S.params (pubOf E) hn) S.vote
          (stateAt S epochOf rho hn w j).envelope.voteIO)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true))
        (Model.digests rho.hash o) (stateAt S epochOf rho hn w j) o).fg.tree ⊆ U)
    (htime : ∀ j < r, ∀ u ≤ dl b, rho.events[j]? = some (.deliver w o u) →
      (stateAt S epochOf rho hn v i).envelope.now ≤ (stateAt S epochOf rho hn w j).envelope.now)
    (hanc : ∀ j < r, ∀ u ≤ dl b, rho.events[j]? = some (.deliver w o u) →
      Goldilocks.Anc U (NodeAsChainShape.visit
        (wireCodec (S.params (pubOf E) hn) S.vote
          (stateAt S epochOf rho hn w j).envelope.voteIO)
        (AsChainShape.adapter (fun _ _ => true) (fun _ _ => true))
        (Model.digests rho.hash o) (stateAt S epochOf rho hn w j) o).fg.F B)
    (hown : ∀ j < r, ∀ u ≤ dl b, rho.SendsAt w j u → o ∈ rho.releasesAt j →
      ∃ k < nativeCutMap S epochOf rho hn r,
        (nativeACTrace S epochOf rho hn).AcceptAt (rho.ownKey w) k B ∧
        (nativeACTrace S epochOf rho hn).time k < d) :
    ∃ k < nativeCutMap S epochOf rho hn r,
      (nativeACTrace S epochOf rho hn).AcceptAt (rho.ownKey w) k B ∧
      (nativeACTrace S epochOf rho hn).time k < d := by
  have hheld := hnet.msgs v o s hrel hs hrow w b hsb hcut hhor hh hawake
  obtain ⟨j, hj, u, hu, horigin⟩ := held_before_origin S epochOf rho hv he hheld hread
  rcases horigin with ⟨hsend, hout⟩ | hrecv
  · exact hown j hj u hu hsend hout
  · obtain ⟨C, hroot, hC, k, hk, hac, ht⟩ := stored_carrier_delivered_before
      S epochOf rho hn hv v i B.root o ho hg hrecv hj (hu.trans_lt hdeadline) hU hsrc
      (hreceipt j hj u hu hrecv) (htime j hj u hu hrecv)
      (fun C hC hroot => by
        have heq : C = B := hU.1 (hsrc hC) (hsrc hb) hroot
        simpa only [heq] using hanc j hj u hu hrecv)
    have heq : C = B := hU.1 (hsrc hC) (hsrc hb) hroot
    subst C
    exact ⟨k, hk, hac, ht⟩

end Consensus.Goldilocks.Dynasty.Simulation
