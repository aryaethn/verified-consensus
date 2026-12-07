module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedActions

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- The two AC calls that determine the signing calendar of a native tick. -/
def calendarCalls (cs : List (Cut (goldilocksNode sp))) : List Bool :=
  cs.filterMap fun c => match c with
    | .ac l => match l.call with
      | .tick => some false
      | .toFG => some true
      | _ => none
    | .fg _ => none

theorem calendarCalls_eq (cs : List (Cut (goldilocksNode sp))) : calendarCalls cs =
    cs.filterMap (fun c => match c with
      | .ac l => match l.call with
        | .tick => some false
        | .toFG => some true
        | _ => none
      | .fg _ => none) := by rfl

theorem calendarCalls_nil : calendarCalls (sp := sp) [] = [] := by rfl

theorem calendarCalls_append (cs ds : List (Cut (goldilocksNode sp))) :
    calendarCalls (cs ++ ds) = calendarCalls cs ++ calendarCalls ds := by
  exact List.filterMap_append

theorem calendarCalls_mem (cs : List (Cut (goldilocksNode sp))) (due : Bool) :
    due ∈ calendarCalls cs ↔ ∃ l : ACLabel (goldilocksNode sp),
      .ac l ∈ cs ∧ l.call = (if due then .toFG else .tick) := by
  unfold calendarCalls
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, he⟩
    cases c with
    | fg l => cases he
    | ac l =>
      refine ⟨l, hc, ?_⟩
      cases h : l.call <;> simp only [h] at he <;> cases he <;> rfl
  · rintro ⟨l, hc, hl⟩
    refine ⟨.ac l, hc, ?_⟩
    dsimp only
    cases due <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hl <;>
      rw [hl]

theorem calendarCalls_fg (l : FGLabel sp.toParams (AC.Payload sp.n)) :
    calendarCalls [.fg l] = [] := by rfl

theorem calendarCalls_message (self : Fin sp.n) (st : NodeState (goldilocksNode sp) R)
    (t : Time) (m : (goldilocksNode sp).Msg) :
    calendarCalls (Node.onMessage self st t m).2 = [] := by
  rw [Node.onMessage, Node.acCall]
  rfl

theorem calendarCalls_attestation (st : NodeState (goldilocksNode sp) R)
    (a : FG.Att sp.n) : calendarCalls (Node.onAttestation st a).2 = [] := by
  rw [Node.onAttestation]
  rfl

theorem calendarCalls_restartCuts (st : AsChainShape.State sp R binding)
    (self : Fin sp.n) (t : Time) : calendarCalls (restartCuts st self t) = [] := by
  rw [restartCuts_eq, Node.restart, Node.acCall]
  rfl

theorem calendarCalls_attest (self : Fin sp.n) (st : NodeState (goldilocksNode sp) R)
    (b : (goldilocksNode sp).Blk) : calendarCalls (Node.attest self st b).2 = [] := by
  unfold Node.attest
  split <;> rfl

theorem calendarCalls_onBlock (encode : (goldilocksNode sp).Payload → Nat)
    (self : Fin sp.n) (st : NodeState (goldilocksNode sp) R) (t : Time)
    (b : (goldilocksNode sp).Blk) :
    calendarCalls (Node.onBlock encode self st t b).2 = [] := by
  rcases Node.onBlock_cuts_cases encode self t st b with h | h | ⟨fg, _, _, h⟩
  · rw [h]; rfl
  · rw [h]; rfl
  · rw [h]; rfl

open Classical in
theorem calendarCalls_tickCuts (st : AsChainShape.State sp R binding) :
    calendarCalls (tickCuts st) =
      if sp.toParams.IsPublic st.envelope.now then [false] else [] := by
  rw [tickCuts_eq]
  split <;> rfl

theorem calendarCalls_proposalCuts (st : AsChainShape.State sp R binding) :
    calendarCalls (proposalCuts st) = [] := by
  rw [proposalCuts_eq]; rfl

theorem calendarCalls_updateCuts (st : AsChainShape.State sp R binding) :
    calendarCalls (updateCuts st) = [true] := by
  rw [updateCuts_eq, calendarCalls_append]
  dsimp only
  split
  · rfl
  · rw [calendarCalls_attest]; rfl

theorem calendarCalls_updateAdmissions (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    calendarCalls (updateAdmissions release st) = [] := by
  rw [updateAdmissions_eq]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem calendarCalls_admissionCuts (as : List (FG.Att sp.n)) :
    calendarCalls (admissionCuts as : List (Cut (goldilocksNode sp))) = [] := by
  induction as with
  | nil => rw [admissionCuts_nil, calendarCalls_nil]
  | cons a as ih =>
    rw [admissionCuts_cons]
    change calendarCalls ([.fg (.attestation a)] ++ admissionCuts as) = []
    rw [calendarCalls_append, calendarCalls_fg, ih, List.nil_append]

theorem afterFlush_due (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    (afterFlush release st).envelope.fgDue = st.envelope.fgDue := by
  rw [afterFlush_eq]
  split <;> rfl

open Classical in
/-- Only the public AC tick arms the native signing duty. -/
theorem nodeTick_due (sign release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    (NodeAsChainShape.nodeTick (AsChainShape.adapter sign release) st).envelope.fgDue =
      if sp.toParams.IsPublic st.envelope.now then sign st.envelope.self st.envelope.now
      else st.envelope.fgDue := by
  unfold NodeAsChainShape.nodeTick
  dsimp only [AsChainShape.adapter]
  by_cases hp : sp.toParams.IsPublic st.envelope.now <;> simp only [hp, ite_true, ite_false]

/-- Flushing held attestations does not sign. A poll updates exactly when the
native duty flag is set, and contributes exactly one source update. -/
theorem calendarCalls_pollCuts (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    calendarCalls (pollCuts release st) = if st.envelope.fgDue then [true] else [] := by
  classical
  rw [pollCuts_eq, calendarCalls_append]
  have hf : calendarCalls
      (if release st.envelope.self st.envelope.now && st.envelope.ticked then
        admissionCuts st.envelope.held else []) = [] := by
    split
    · exact calendarCalls_admissionCuts _
    · rfl
  rw [hf, List.nil_append]
  dsimp only
  rw [afterFlush_due]
  split
  · rw [calendarCalls_append, calendarCalls_updateCuts, calendarCalls_updateAdmissions,
      List.append_nil]
  · rfl

theorem calendarCalls_recordBlockCuts (st : AsChainShape.State sp R binding)
    (k : Fin sp.n) (h : Blocks.Header Info) (hs : List (Blocks.Header Info × Nat)) :
    calendarCalls (recordBlockCuts st k h hs) = [] := by
  rw [recordBlockCuts_eq]
  split
  · exact calendarCalls_onBlock _ _ _ _ _
  · rfl

theorem calendarCalls_recordOwnCuts (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat)) :
    calendarCalls (recordOwnCuts st o hs) = [] := by
  rw [recordOwnCuts_eq]
  split
  · exact calendarCalls_recordBlockCuts _ _ _ _
  · rfl

end Consensus.Goldilocks.Dynasty.Simulation
