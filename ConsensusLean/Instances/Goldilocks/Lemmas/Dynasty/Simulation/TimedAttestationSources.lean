module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEngineSigns
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDelivery
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierDecode
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.AttInventory

public section

/-! # Native attestation receipt sources

Receipt traversal preserves the exact authenticated attestation object,
including attestations carried by refused blocks. Earlier engine releases
give strict native signing cuts through the bounded durable-client source.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

private theorem processOneCuts_att_object (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (a : FG.Att sp.n) (c : Cut (goldilocksNode sp))
    (hc : c ∈ processOneCuts io hs st o)
    (ha : c = .fg (.attestation a) ∨ ∃ B acc, c = .fg (.block B acc) ∧ a ∈ B.fgPayload) :
    attObj a ∈ o.parts := by
  cases he : Goldilocks.NodeAsChainShape.canonEvent (wireCodec sp binding io) hs o with
  | none => rw [processOneCuts_none _ _ _ _ he] at hc; cases hc
  | some e =>
    cases e with
    | tick x due => rw [processOneCuts_tick _ _ _ _ _ _ he] at hc; cases hc
    | restart => rw [processOneCuts_restart _ _ _ _ he] at hc; cases hc
    | message m =>
      rw [processOneCuts_message _ _ _ _ _ he] at hc
      simp only [Node.onMessage, Node.acCall, List.mem_singleton] at hc
      subst c
      rcases ha with ha | ⟨B, acc, ha, _⟩ <;> cases ha
    | attestation b =>
      rw [processOneCuts_attestation _ _ _ _ _ he] at hc
      simp only [Node.onAttestation, List.mem_singleton] at hc
      subst c
      rcases ha with ha | ⟨B, acc, ha, _⟩
      · cases ha
        rcases Goldilocks.Simulation.canonEvent_eq_some he with
          ⟨B, hB, _⟩ | ⟨v, token, hv, _⟩ | ⟨a', ha', ho⟩
        · cases hB
        · cases hv
        · cases ha'; rw [ho]; exact Model.Obj.Contains.refl _
      · cases ha
    | block B =>
      rw [processOneCuts_block _ _ _ _ _ he] at hc
      have hB : c = .fg (.block B true) ∨ c = .fg (.block B false) ∨
          ∃ l, c = .ac l := by
        rcases Node.onBlock_cuts_cases AsChainShape.encodeAC st.envelope.self
          st.envelope.now st.node B with h | h | ⟨fg, _, _, h⟩
        · rw [h] at hc; cases hc
        · rw [h] at hc
          exact Or.inr (Or.inl (List.mem_singleton.mp hc))
        · rw [h] at hc
          simp only [List.mem_cons, List.not_mem_nil, or_false, Node.acCall] at hc
          exact hc.elim Or.inl (fun h => Or.inr (Or.inr ⟨_, h⟩))
      have ham : a ∈ B.fgPayload := by
        rcases hB with rfl | rfl | ⟨l, rfl⟩
        · rcases ha with h | ⟨B', acc, h, ha⟩
          · cases h
          · cases h; exact ha
        · rcases ha with h | ⟨B', acc, h, ha⟩
          · cases h
          · cases h; exact ha
        · rcases ha with h | ⟨B', acc, h, _⟩ <;> cases h
      have ho := Goldilocks.Simulation.eq_blockObj_of_decodeBlock
        (Goldilocks.Simulation.decodeBlock_of_canonEvent he)
      rw [ho]
      exact Model.Obj.Contains.step (List.mem_map.mpr ⟨a, ham, rfl⟩) (.refl _)

mutual
private theorem visitCuts_att_object (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (a : FG.Att sp.n) (c : Cut (goldilocksNode sp))
    (hc : c ∈ visitCuts io hs st o)
    (ha : c = .fg (.attestation a) ∨ ∃ B acc, c = .fg (.block B acc) ∧ a ∈ B.fgPayload) :
    attObj a ∈ o.parts := by
  classical
  cases o with
  | mk auth body cs =>
    rw [visitCuts_mk] at hc
    dsimp only at hc
    split at hc
    · exact processOneCuts_att_object io hs st _ a c hc ha
    · rcases List.mem_append.mp hc with hc | hc
      · exact processOneCuts_att_object io hs st _ a c hc ha
      · obtain ⟨o, ho, hm⟩ := List.mem_flatMap.mp
          (visitListCuts_att_object io hs _ cs a c hc ha)
        exact Model.Obj.Contains.step ho hm

private theorem visitListCuts_att_object (io : VoteAuth sp.n binding)
    (hs : List (Blocks.Header Info × Nat)) (st : AsChainShape.State sp R binding)
    (os : List (Wire sp.n binding)) (a : FG.Att sp.n) (c : Cut (goldilocksNode sp))
    (hc : c ∈ visitListCuts io hs st os)
    (ha : c = .fg (.attestation a) ∨ ∃ B acc, c = .fg (.block B acc) ∧ a ∈ B.fgPayload) :
    attObj a ∈ os.flatMap Model.Obj.parts := by
  cases os with
  | nil => rw [visitListCuts_nil] at hc; cases hc
  | cons o os =>
    rw [visitListCuts_cons] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact List.mem_flatMap.mpr ⟨o, List.mem_cons_self, visitCuts_att_object io hs st o a c hc ha⟩
    · simpa only [List.flatMap_cons, List.mem_append] using
        Or.inr (visitListCuts_att_object io hs _ os a c hc ha)
end

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A released row has an actual native signing cut before the end of its
release event, including when its signing happened in an earlier event. -/
private theorem released_att_nativeSignAt {v : V} {i : Nat} {t : Time}
    (hs : rho.SendsAt v i t) {a : FG.Att (Fintype.card V)}
    (hr : attObj a ∈ rho.releasesAt i) :
    ∃ k < nativeCutMap S epochOf rho hn (i + 1),
      (projectedTrace S epochOf rho hn).SignAt (rho.ownKey v) k a := by
  obtain ⟨j, q, hj, hsign⟩ := Guard.released_att_signed_at_bounded S epochOf rho hn hs hr
  obtain ⟨k, hk, hs⟩ := engineSignsAt_nativeSignAt S epochOf rho hn hsign
  exact ⟨k, hk.trans_le (nativeCutMap_mono S epochOf rho hn (Nat.add_le_add_right hj 1)), hs⟩

/-- A standalone or carried row in an actual delivery traversal was signed
strictly before that delivery's first cut while its signer remains honest.
The block need not have been accepted. -/
private theorem delivery_att_nativeSignAt (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time} {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o t))
    {a : FG.Att (Fintype.card V)} {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hc : c ∈ visitCuts (stateAt S epochOf rho hn v i).envelope.voteIO
      (digestsOf (sp := S.params (pubOf E) hn) (binding := S.vote) rho.hash o)
        (stateAt S epochOf rho hn v i) o)
    (ha : c = .fg (.attestation a) ∨ ∃ B acc, c = .fg (.block B acc) ∧ a ∈ B.fgPayload)
    (hh : rho.key a.val ∉ rho.faultyAt t) :
    ∃ k < nativeCutMap S epochOf rho hn i, (projectedTrace S epochOf rho hn).SignAt a.val k a := by
  have ho := visitCuts_att_object _ _ _ _ a c hc ha
  have hsign : rho.signerOf (attObj (binding := S.vote) a) = some (rho.key a.val) := rfl
  obtain ⟨j, u, hj, hs, hr⟩ := hv.unforgeable i v o t he _ ho _ hsign hh
  obtain ⟨k, hk, hsig⟩ := released_att_nativeSignAt S epochOf rho hn hs hr
  rw [show rho.ownKey (rho.key a.val) = a.val from rho.key.symm_apply_apply _] at hsig
  exact ⟨k, hk.trans_le (nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt hj)), hsig⟩

/-- At an actual flattened receipt position, standalone and carried rows
have strict earlier signing witnesses. This includes refused block calls. -/
theorem projectedTrace_delivery_att_unforgeable (hv : rho.ExecutionValid)
    {v : V} {i p : Nat} {t : Time} {o : Wire (Fintype.card V) S.vote}
    (he : rho.events[i]? = some (.deliver v o t))
    {a : FG.Att (Fintype.card V)} {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (visitCuts (stateAt S epochOf rho hn v i).envelope.voteIO
      (digestsOf (sp := S.params (pubOf E) hn) (binding := S.vote) rho.hash o)
        (stateAt S epochOf rho hn v i) o)[p]? = some c)
    (ha : c = .fg (.attestation a) ∨ ∃ B acc, c = .fg (.block B acc) ∧ a ∈ B.fgPayload)
    (hh : rho.key a.val ∉ rho.faultyAt
      ((projectedTrace S epochOf rho hn).time (nativeCutMap S epochOf rho hn i + p))) :
    ∃ k < nativeCutMap S epochOf rho hn i + p,
      (projectedTrace S epochOf rho hn).SignAt a.val k a := by
  have hpos : (timedCutsAt S epochOf rho hn v i)[p]? =
      some ((stateAt S epochOf rho hn v i).envelope.now, c) := by
    rw [timedCutsAt_deliver S epochOf rho hn v i t o he, List.getElem?_map]
    rw (config := { transparency := .default })
      [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]
    rfl
  have hclock := timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hpos)
  have ht := (nativeTrace_at S epochOf rho hn he hpos).2.1
  rw [projectedTrace_time, ht, hclock] at hh
  obtain ⟨k, hk, hs⟩ := delivery_att_nativeSignAt S epochOf rho hn hv he
    (List.mem_of_getElem? hc) ha hh
  exact ⟨k, by omega, hs⟩

end Consensus.Goldilocks.Dynasty.Simulation
end
