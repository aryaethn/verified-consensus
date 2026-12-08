module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierDecode
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierReceipt
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockInput
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Authentication
import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Replay

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {sp : AC.ACParams} {R : Registry sp.n}

/-- Well-formed payload attestations are checked by the actual registry-local
transition, independently of any stock FG replay contract. -/
theorem held_payload_wellFormed {st : Store sp.toParams (AC.Payload sp.n) R}
    (hr : Store.Reachable AsChainShape.encodeAC (goldilocksNode sp).genesisPayload st)
    {B : Blk sp} (hb : B ∈ st.tree) : ∀ a ∈ B.fgPayload, a.WellFormed := by
  induction hr with
  | refl =>
    change (if B.root = sp.genesisRoot then some _ else none) = some B at hb
    split_ifs at hb
    · cases hb
      exact fun _ ha => False.elim (List.not_mem_nil ha)
  | @tail pre post hr step ih =>
    rcases step with ⟨C, hc⟩ | ⟨a, rfl⟩
    · rw [Store.onBlock_tree hc] at hb
      rcases hb with rfl | hb
      · obtain ⟨_, next, _, _, _, _, ht, _⟩ := Store.onBlock_eq_some hc
        have hw := ((stateTransition_eq_some _).mp ht).1.2
        exact fun a ha => (hw a ha).1
      · exact ih hb
    · obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq pre.toStore a
      rw [he] at hb
      exact ih hb

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A held native child has valid AC data from its own actual earlier accepted
call; this does not assume the local-run contract that validity will supply. -/
theorem held_payload_valid (hv : rho.ExecutionValid) (v : V) (j : Nat)
    {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ (stateAt S epochOf rho hn v j).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) : AC.validPayload B := by
  obtain ⟨i, _, k, t, hk⟩ := held_accepted_before S epochOf rho hn v j B hg hb
  cases he : rho.events[i]? with
  | none =>
    rw [timedCutsAt_none S epochOf rho hn v he] at hk
    cases hk
  | some e =>
    have hnode := timedCutsAt_node S epochOf rho hn he (List.mem_of_getElem? hk)
    rw [← hnode] at hk
    obtain ⟨ha, _, _⟩ := accepted_nativeACTrace_at S epochOf rho hn he hk
    obtain ⟨l, hl, hcall⟩ := ha
    exact nativeACTrace_block_payload_valid S epochOf rho hn hv hl B hcall

/-- Every non-genesis native held block parses from its own canonical object.
Only execution validity is needed, not honesty or collision freedom. -/
theorem held_block_decodes (hv : rho.ExecutionValid) (v : V) (i : Nat)
    {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ (stateAt S epochOf rho hn v i).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    decodeBlock (S.params (pubOf E) hn) (binding := S.vote)
      (Model.digests rho.hash (blockObj _ B)) (blockObj _ B) = some B := by
  obtain ⟨hroot, hp⟩ := held_root_auth S epochOf rho hn v i hb hg
  apply decodeBlock_blockObj _ B hp hg _
    (held_payload_wellFormed (engine_reachable S epochOf rho hn v i) hb)
    (held_payload_valid S epochOf rho hn hv v i hb hg)
  rw [hroot, rawRoot_taggedRoot]
  exact find?_map_pair rho.hash _ _
    (List.mem_filterMap.mpr ⟨_, Model.Obj.Contains.refl _, rfl⟩)

end Consensus.Goldilocks.Dynasty.Simulation
