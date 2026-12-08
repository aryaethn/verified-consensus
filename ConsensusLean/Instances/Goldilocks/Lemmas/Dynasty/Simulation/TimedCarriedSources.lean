module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDutySignatures
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.View
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTickInput
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroAuthentication

public section

/-! # Causal sources of attestations carried by own block calls -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

private theorem recordOwnCuts_carried_source (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) hs (hown : CanonicalOwn o)
    {B : Blk sp} {acc : Bool}
    (hc : .fg (.block B acc) ∈ recordOwnCuts st o hs)
    {a : FG.Att sp.n} (ha : a ∈ B.fgPayload) : attObj a ∈ o.carried := by
  rw [recordOwnCuts_eq] at hc
  split at hc
  · rename_i k s hd cs
    rw [recordBlockCuts_eq] at hc
    split at hc
    · rename_i atts p d hdec hroot
      have he := onBlock_called_eq st.node _ _ _ B hc
      subst B
      have ho := (canonicalOwn_iff _).mp hown k s hd cs rfl atts p d hdec
      rw [← ho]
      rw [blockObj_eq]
      change attObj a ∈ payloadObjs atts p
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
    · cases hc
  · cases hc

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem singleton_carried_seen
    (key : Fin (Fintype.card V))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (o : Wire (Fintype.card V) S.vote)
    (hown : CanonicalOwn (sp := S.params (pubOf E) hn) o)
    {B : Blk (S.params (pubOf E) hn)} {acc : Bool}
    (hc : .fg (.block B acc) ∈ releaseCuts S epochOf rho hn key nd [o])
    {a : FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload) :
    attObj a ∈ Model.closure nd.seen := by
  classical
  rw (config := { transparency := .default }) [releaseCuts_cons] at hc
  split at hc
  · rename_i hguard
    rw [releaseCuts_nil, List.append_nil] at hc
    have hm := recordOwnCuts_carried_source (nd.st.1 hn) o _ hown hc ha
    have hr := (Bool.and_eq_true_iff.mp hguard).1
    simp only [Model.releasable, List.all_eq_true, decide_eq_true_eq] at hr
    exact hr _ hm
  · rw [releaseCuts_nil] at hc
    cases hc

omit [DecidableEq V] in
/-- A carried row in an own proposal call was already in the proposal's
input causal store. This includes a native block refusal. -/
private theorem proposal_release_carried_seen (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (s : Nat) (hs : 0 < s) (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    {B : Blk (S.params (pubOf E) hn)} {acc : Bool}
    (hc : .fg (.block B acc) ∈ releaseCuts S epochOf rho hn (rho.ownKey v)
      ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
          (.propose s hs)).1,
        nd.seen⟩
      (rho.signedCandidate v (.propose s hs)
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            (.propose s hs)).2))
    {a : FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload) :
    attObj a ∈ Model.closure nd.seen := by
  have hcan := candidate_canonical S epochOf rho hn v nd (.propose s hs)
  rw [proposal_candidates S epochOf rho hn v nd s hs hsel] at hc hcan
  cases he : (NodeAsChainShape.propose
      (wireCodec (S.params (pubOf E) hn) S.vote (nd.st.1 hn).envelope.voteIO)
      (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E))) (nd.st.1 hn) s).2 with
  | none => rw [he] at hc; simp only [Option.map_none, Option.toList_none] at hc
            rw [releaseCuts_nil] at hc; cases hc
  | some q =>
    rcases q with ⟨par, info, cs⟩
    rw [he] at hc hcan
    simp only [Option.map_some, Option.toList_some] at hc hcan
    exact singleton_carried_seen S epochOf rho hn _ _ _ (hcan _ List.mem_cons_self) hc ha

omit [DecidableEq V] in
/-- Own block calls carry only rows already in the duty's causal store,
including calls refused by the dynasty handler. -/
private theorem dutyCuts_carried_seen (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        d
    {B : Blk (S.params (pubOf E) hn)} {acc : Bool}
    (hc : .fg (.block B acc) ∈ dutyCuts S epochOf rho hn v nd d)
    {a : FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload) :
    attObj a ∈ Model.closure nd.seen := by
  obtain ⟨s, hs, rfl, hsel, hr⟩ := dutyCuts_fg_proposal_origin S epochOf rho hn v nd d B acc hc
  exact proposal_release_carried_seen S epochOf rho hn v nd s hs hsel hr ha

/-- A carried honest row in an own block call was signed strictly before
the duty's first native cut, not merely before the end of its event. -/
theorem engine_carried_att_nativeSignAt (hv : rho.ExecutionValid) {v u : V}
    {i p : Nat}
        {nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
            E)}
    (hc : Guard.EngineDutyCut S epochOf rho v i p nd)
    (hu : u ∉ rho.faultyAt (rho.cutTime (i + 1)))
    {d} {B : Blk (S.params (pubOf E) hn)} {acc : Bool}
    (hb : .fg (.block B acc) ∈ dutyCuts S epochOf rho hn v nd d)
    {a : FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload)
    (hkey : a.val = rho.ownKey u) :
    ∃ k < nativeCutMap S epochOf rho hn i + (engineDutyPrefix S epochOf rho hn v i p).length,
      (projectedTrace S epochOf rho hn).SignAt a.val k a := by
  exact engine_seen_att_nativeSignAt S epochOf rho hn hv hc hu hkey
    (dutyCuts_carried_seen S epochOf rho hn v nd d hb ha)

end Consensus.Goldilocks.Dynasty.Simulation
end
