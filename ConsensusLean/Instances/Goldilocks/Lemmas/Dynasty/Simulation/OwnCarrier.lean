module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.OwnCarrierBoundary
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ScheduledCuts

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation Blocks
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A healthy selected proposal supplies a same-tick carrier, its actual
post-event source holdings, and exact accepted-child decoding. -/
theorem scheduled_accepted_carrier_source (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {v : V} {i s : Nat} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hh : v ∉ rho.faultyAt ((S.params (pubOf E) hn).ts s))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {p : AC.Payload (Fintype.card V)}
    (hp : ((goldilocksNode (S.params (pubOf E) hn)).proposal
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node.ac
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame
      ((S.params (pubOf E) hn).ts s)).2 = some (d, p))
    (B : Blk (S.params (pubOf E) hn)) (hslot : B.slot = s)
    (hprop : B.proposer = rho.ownKey v) (hparent : B.parent = some d.head.root)
    (hinput : B.input = encodeTxs
      (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.2)
    (hatts : B.fgPayload = ((proposalPrefix S epochOf rho v i
      ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.proposalAttestations d.head)
    (hpay : B.acPayload = p)
    (hroot : B.root = taggedRoot S.genesisRoot
      (rho.hash (headerOf (S.params (pubOf E) hn) B))) :
    ∃ parent : Option (Wire (Fintype.card V) S.vote),
      let c := forwardObj (S.params (pubOf E) hn) (rho.ownKey v)
        ((S.params (pubOf E) hn).ts s) parent B
      rho.releases v c ((S.params (pubOf E) hn).ts s) ∧
        CarrierBlocks (stateAt S epochOf rho hn v (i + 1)).fg.tree c ∧
        decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash c) c =
          some (rho.ownKey v, (S.params (pubOf E) hn).ts s, parent, B) := by
  let sp := S.params (pubOf E) hn
  let pre := proposalPrefix S epochOf rho v i (sp.ts s)
  let st := pre.st.1 hn
  have hpnode : (NodeAsChainShape.propose (wireCodec sp S.vote st.envelope.voteIO)
      (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E))) st s).2 =
      some (parentRef sp.genesisRoot (some d.head.root),
        encodeInfo B.fgPayload p, payloadObjs B.fgPayload p) := by
    unfold NodeAsChainShape.propose
    dsimp only [AsChainShape.adapter]
    rw [proposalPrefix_now S epochOf rho hn]
    rw (config := { transparency := .default }) [hp]
    rw [hatts]
    rfl
  have hp' : ((goldilocksNode sp).proposal st.node.ac st.fg.toStore.toFrame
      st.envelope.now).2 = some (d, p) := by
    rw [proposalPrefix_now S epochOf rho hn]
    exact hp
  have hcanonical : (⟨taggedRoot sp.genesisRoot (rho.hash
      ⟨parentRef sp.genesisRoot (some d.head.root), s, encodeTxs pre.st.2,
        encodeInfo B.fgPayload p⟩), some d.head.root, s, rho.ownKey v,
      encodeTxs pre.st.2, B.fgPayload, p⟩ : Blk sp) = B := by
    have hheader : headerOf sp B =
        ⟨parentRef sp.genesisRoot (some d.head.root), s, encodeTxs pre.st.2,
          encodeInfo B.fgPayload p⟩ := by
      rw [headerOf_eq, hparent, hslot, hinput, hpay]
    rw [← hheader, ← hroot]
    rw [← hparent, ← hslot, ← hprop, ← hinput, ← hpay]
  have hcand := own_proposal_candidate S epochOf rho hn v pre s hs hsel hp'
  dsimp only at hcand
  rw (config := { transparency := .default }) [← hatts, hcanonical] at hcand
  have hg := proposal_guards st (S.sign (pubOf E)) (S.release (pubOf E)) s pre.seen
    (proposalPrefix_published S epochOf rho hn hv v i s) hpnode (rho.ownKey v)
    (encodeTxs pre.st.2)
  have hwire : Model.Obj.mk (.signed (rho.ownKey v) (.proposer s))
      (.item ⟨parentRef sp.genesisRoot (some d.head.root), s, encodeTxs pre.st.2,
        encodeInfo B.fgPayload p⟩) (payloadObjs B.fgPayload p) =
        blockObj sp (binding := S.vote) B := by
    rw [blockObj_eq, headerOf_eq, hprop, hslot, hparent, hinput, hpay]
  rw [hwire] at hg
  change Model.releasable pre.seen (blockObj sp B) = true ∧
    (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).dependencies.ready
      (Model.closure pre.seen) (blockObj sp B) = true at hg
  have hrel := proposalPrefix_duty_released S epochOf rho hn hv v i s hs hsel _ _ _ hpnode
  have hrel' : (rho.dutyStep v pre (.propose s hs)).2 = [blockObj sp B] := by
    dsimp only at hrel
    rw (config := { transparency := .default }) [hwire] at hrel
    exact hrel
  have hobs := scheduled_candidate_observed S epochOf rho hn hv hs he
    (hrel' ▸ List.mem_singleton_self (blockObj sp B))
  obtain ⟨next, ha⟩ := scheduled_proposal_admitted S epochOf rho hn hv hcol hs he hsel hh
    hp hobs hroot hslot hparent hatts
  apply scheduled_recording_carrier_source S epochOf rho hn hv hs he hsel
    (blockObj sp B) B hcand hg.1 hg.2
  dsimp only
  rw (config := { transparency := .default })
    [own_record_cuts _ B rho.hash (hparent ▸ Option.some_ne_none _) hroot]
  have hfg : (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
      pre.st
      (.propose s hs)).1.1 hn).fg = st.fg := by
    dsimp only [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact propose_fg _ _ _ _
  have hnow : (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
      pre.st
      (.propose s hs)).1.1 hn).envelope.now = sp.ts s := by
    dsimp only [protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact (congrArg Prod.snd (propose_identity _ _ _ _)).trans
      (proposalPrefix_now S epochOf rho hn v i _)
  unfold Node.onBlock
  have htime : B.slot ≤ sp.toParams.slotOf (sp.ts s) := by
    rw [hslot]
    exact (Goldilocks.Simulation.slotOf_slotTime sp.toParams s).ge
  rw [hnow, ite_eq_right (not_lt.mpr htime)]
  rw [show
      (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act pre.st
      (.propose s hs)).1.1 hn).node.fg = st.fg from hfg, ha]
  exact List.mem_cons_self

/-- The block identified by the scheduled proposal's actual fields is carried
at the same slot time. Admission and release guards come from the native run. -/
theorem scheduled_accepted_carrier_released (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {v : V} {i s : Nat} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (hh : v ∉ rho.faultyAt ((S.params (pubOf E) hn).ts s))
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
      (AC.Payload (Fintype.card V))} {p : AC.Payload (Fintype.card V)}
    (hp : ((goldilocksNode (S.params (pubOf E) hn)).proposal
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).node.ac
      ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.toFrame
      ((S.params (pubOf E) hn).ts s)).2 = some (d, p))
    (B : Blk (S.params (pubOf E) hn)) (hslot : B.slot = s)
    (hprop : B.proposer = rho.ownKey v) (hparent : B.parent = some d.head.root)
    (hinput : B.input = encodeTxs
      (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.2)
    (hatts : B.fgPayload = ((proposalPrefix S epochOf rho v i
      ((S.params (pubOf E) hn).ts s)).st.1 hn).fg.toStore.proposalAttestations d.head)
    (hpay : B.acPayload = p)
    (hroot : B.root = taggedRoot S.genesisRoot
      (rho.hash (headerOf (S.params (pubOf E) hn) B))) :
    ∃ parent : Option (Wire (Fintype.card V) S.vote),
      rho.releases v (forwardObj (S.params (pubOf E) hn) (rho.ownKey v)
        ((S.params (pubOf E) hn).ts s) parent B) ((S.params (pubOf E) hn).ts s) := by
  obtain ⟨parent, hrel, _, _⟩ := scheduled_accepted_carrier_source S epochOf rho hn hv hcol
    hs he hsel hh hp B hslot hprop hparent hinput hatts hpay hroot
  exact ⟨parent, hrel⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
