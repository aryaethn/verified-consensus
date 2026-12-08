module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedPayload
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedGroupQueries

public section

/-! # Native message-call origin

Local duties and own releases do not receive messages. A native message
call therefore comes from a delivery, not a tick or a restart.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
private def NoMessage {sp : AC.ACParams} (cs : List (Cut (goldilocksNode sp))) : Prop :=
  ∀ l, .ac l ∈ cs → ∀ m, l.call ≠ .message m
private theorem nm_append {sp : AC.ACParams} {cs ds : List (Cut (goldilocksNode sp))}
    (hc : NoMessage cs) (hd : NoMessage ds) : NoMessage (cs ++ ds) := by
  intro l hl m
  exact (List.mem_append.mp hl).elim (fun h => hc l h m) (fun h => hd l h m)
private theorem nm_nil {sp : AC.ACParams} : NoMessage ([] : List (Cut (goldilocksNode sp))) := by
  intro l hl; cases hl
private theorem nm_fg {sp : AC.ACParams} (l : FGLabel sp.toParams (AC.Payload sp.n)) :
    NoMessage [.fg l] := by
  intro l' h; cases List.mem_singleton.mp h
private theorem nm_ac {sp : AC.ACParams} (l : ACLabel (goldilocksNode sp))
    (h : ∀ m, l.call ≠ .message m) : NoMessage [.ac l] := by
  intro l' hl; cases List.mem_singleton.mp hl; exact h
variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}
private theorem nm_block (self : Fin sp.n) (st : NodeState (goldilocksNode sp) R)
    (t : Time) (b : (goldilocksNode sp).Blk) :
    NoMessage (Node.onBlock AsChainShape.encodeAC self st t b).2 := by
  rcases Node.onBlock_cuts_cases AsChainShape.encodeAC self t st b with h | h | ⟨fg, _, _, h⟩
  · rw [h]; exact nm_nil
  · rw [h]; exact nm_fg _
  · rw [h]
    exact nm_append (cs := [.fg (.block b true)]) (nm_fg _)
      (nm_ac _ (by intro m h; cases h))
private theorem nm_attest (self : Fin sp.n) (st : NodeState (goldilocksNode sp) R)
    (b : (goldilocksNode sp).Blk) : NoMessage (Node.attest self st b).2 := by
  unfold Node.attest
  split <;> exact nm_fg _
private theorem nm_tick (st : AsChainShape.State sp R binding) : NoMessage (tickCuts st) := by
  classical
  rw [tickCuts_eq]
  split
  · exact nm_ac _ (by intro m h; cases h)
  · exact nm_nil
private theorem nm_proposal (st : AsChainShape.State sp R binding) :
    NoMessage (proposalCuts st) := by
  rw [proposalCuts_eq]; exact nm_ac _ (by intro m h; cases h)
private theorem nm_update (st : AsChainShape.State sp R binding) :
    NoMessage (updateCuts st) := by
  rw [updateCuts_eq]
  apply nm_append (nm_ac _ (by intro m h; cases h))
  split
  · exact nm_nil
  · exact nm_attest _ _ _
private theorem nm_updateAdmissions (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) : NoMessage (updateAdmissions release st) := by
  rw [updateAdmissions_eq]
  dsimp only
  split
  · exact nm_nil
  · split
    · exact nm_nil
    · split
      · exact nm_fg _
      · exact nm_nil
private theorem nm_admissions (as : List (FG.Att sp.n)) :
    NoMessage (admissionCuts as : List (Cut (goldilocksNode sp))) := by
  induction as with
  | nil => rw [admissionCuts_nil]; exact nm_nil
  | cons a as ih => rw [admissionCuts_cons]; exact nm_append (nm_fg _) ih
private theorem nm_poll (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) : NoMessage (pollCuts release st) := by
  rw [pollCuts_eq]
  apply nm_append
  · split
    · exact nm_admissions _
    · exact nm_nil
  · dsimp only
    split
    · exact nm_append (nm_update _) (nm_updateAdmissions _ _)
    · exact nm_nil
private theorem nm_recordBlock (st : AsChainShape.State sp R binding)
    (k : Fin sp.n) (h : Blocks.Header Info) (hs : List (Blocks.Header Info × Nat)) :
    NoMessage (recordBlockCuts st k h hs) := by
  rw [recordBlockCuts_eq]
  split
  · exact nm_block _ _ _ _
  · exact nm_nil
private theorem nm_recordOwn (st : AsChainShape.State sp R binding)
    (o : Wire sp.n binding) (hs : List (Blocks.Header Info × Nat)) :
    NoMessage (recordOwnCuts st o hs) := by
  rw [recordOwnCuts_eq]
  split
  · exact nm_recordBlock _ _ _ _
  · exact nm_nil
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)
omit [DecidableEq V] in
private theorem nm_act
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) :
    NoMessage (actCuts S epochOf hn st d) := by
  cases d with
  | propose s hs => rw [actCuts_propose]; exact nm_proposal _
  | act s k => rw [actCuts_act]; exact nm_nil
  | pollPropose t => rw [actCuts_pollPropose]; exact nm_tick _
  | poll t => rw [actCuts_poll]; exact nm_poll _ _
omit [DecidableEq V] in
private theorem nm_release (k : Model.Key (pubOf E))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        cs :
    NoMessage (releaseCuts S epochOf rho hn k nd cs) := by
  induction cs generalizing nd with
  | nil => rw [releaseCuts_nil]; exact nm_nil
  | cons c cs ih =>
    rw [releaseCuts_cons]
    split
    · exact nm_append (nm_recordOwn _ _ _) (ih _)
    · exact ih _
omit [DecidableEq V] in
private theorem nm_duty (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) d :
    NoMessage (dutyCuts S epochOf rho hn v nd d) := by
  classical
  rw [dutyCuts_eq]
  split
  · exact nm_append (nm_act S epochOf hn _ _) (nm_release S epochOf rho hn _ _ _)
  · exact nm_nil
omit [DecidableEq V] in
private theorem nm_duties (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        ds :
    NoMessage (dutiesCuts S epochOf rho hn v nd ds) := by
  induction ds generalizing nd with
  | nil => rw [dutiesCuts_nil]; exact nm_nil
  | cons d ds ih => rw [dutiesCuts_cons]; exact nm_append (nm_duty S epochOf rho hn _ _ _) (ih _)
omit [DecidableEq V] in
theorem engineTickCuts_no_message (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (hc : .ac l ∈ engineTickCuts S epochOf rho hn v t nd) (m) : l.call ≠ .message m := by
  have h : NoMessage (engineTickCuts S epochOf rho hn v t nd) := by
    rw [engineTickCuts_eq]
    split
    · rw [dutiesGossipCuts_eq]
      exact nm_append (nm_duties S epochOf rho hn _ _ _) (nm_release S epochOf rho hn _ _ _)
    · exact nm_nil
  exact h l hc m

theorem nativeACTrace_message_origin (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S epochOf rho hn).CallAt y k l)
    {m} (hm : l.call = .message m) :
    ∃ i o t, rho.events[i]? = some (.deliver (rho.key y) o t) ∧
      nativeCutMap S epochOf rho hn i ≤ k ∧ (nativeACTrace S epochOf rho hn).time k = t := by
  have hcn := (nativeACTrace_callAt S epochOf rho hn y k l).mp hc
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  have hkey : e.node = rho.key y := by
    rw [← hcn.1, hnode]
    exact (rho.key.apply_symm_apply e.node).symm
  cases e with
  | tick v t =>
    change (timedCutsAt S epochOf rho hn v i)[j]? = _ at hg
    rw [timedCutsAt_tick S epochOf rho hn v i t he] at hg
    obtain ⟨c, hmem, hc'⟩ := List.mem_map.mp (List.mem_of_getElem? hg)
    cases Prod.mk.inj hc' |>.2
    exact (engineTickCuts_no_message S epochOf rho hn _ _ _ l hmem m hm).elim
  | restart v t =>
    change (timedCutsAt S epochOf rho hn v i)[j]? = _ at hg
    rw [timedCutsAt_restart S epochOf rho hn v i t he, restartCuts_eq] at hg
    have hmem := List.mem_of_getElem? hg
    simp only [Node.restart, Node.acCall, List.mem_map, List.mem_singleton] at hmem
    obtain ⟨c, rfl, heq⟩ := hmem
    have heq' := congrArg (fun z => match z.2 with | .ac l => l.call | _ => .restart) heq
    change ACInterface.Call.restart = l.call at heq'
    rw [hm] at heq'
    cases heq'
  | deliver v o t =>
    refine ⟨i, o, t, ?_, by omega, ?_⟩
    · simpa only [show v = rho.key y from hkey] using he
    · rw [nativeACTrace_time_eq]
      exact timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hg)

end Consensus.Goldilocks.Dynasty.Simulation
end
