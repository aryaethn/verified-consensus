module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSignSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCalendarEngine

public section
namespace Consensus.Goldilocks.Dynasty.Simulation
open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

private def ReportNext (st : NodeState (goldilocksNode sp) R)
    (self : Fin sp.n) (t : Time) (cs : List (Cut (goldilocksNode sp))) : Prop :=
  ∀ k l C, cs[k]? = some (.ac l) → l.call = .toFG →
    ((goldilocksNode sp).toFG
      ((cs.take k).foldl (Node.cutPost AsChainShape.encodeAC self t) st).ac l.frame t).2 = some C →
    ∃ signed, cs[k + 1]? = some (.fg (.attest C signed))

private theorem reportNext_append
    (st : NodeState (goldilocksNode sp) R) (self : Fin sp.n) (t : Time)
    (cs ds : List (Cut (goldilocksNode sp)))
    (hc : ReportNext st self t cs)
    (hd : ReportNext (cs.foldl (Node.cutPost AsChainShape.encodeAC self t) st) self t ds) :
    ReportNext st self t (cs ++ ds) := by
  intro k l C hk hl ht
  by_cases hlt : k < cs.length
  · have hk' : cs[k]? = some (.ac l) := by
      rwa [List.getElem?_append_left hlt] at hk
    have ht' : ((goldilocksNode sp).toFG
        ((cs.take k).foldl (Node.cutPost AsChainShape.encodeAC self t) st).ac l.frame t).2 =
        some C := by
      rwa [List.take_append_of_le_length hlt.le] at ht
    obtain ⟨signed, hs⟩ := hc k l C hk' hl ht'
    have hlen := (List.getElem?_eq_some_iff.mp hs).1
    exact ⟨signed, by rwa [List.getElem?_append_left hlen]⟩
  · have hle : cs.length ≤ k := Nat.le_of_not_gt hlt
    have hk' : ds[k - cs.length]? = some (.ac l) := by
      rwa [List.getElem?_append_right hle] at hk
    have ht' : ((goldilocksNode sp).toFG
        ((ds.take (k - cs.length)).foldl (Node.cutPost AsChainShape.encodeAC self t)
          (cs.foldl (Node.cutPost AsChainShape.encodeAC self t) st)).ac l.frame t).2 =
        some C := by
      simpa only [List.take_append, List.take_of_length_le hle, List.foldl_append] using ht
    obtain ⟨signed, hs⟩ := hd (k - cs.length) l C hk' hl ht'
    refine ⟨signed, ?_⟩
    rw [List.getElem?_append_right (by omega)]
    convert hs using 2; omega

private theorem reportNext_of_noReport
    (st : NodeState (goldilocksNode sp) R) (self : Fin sp.n) (t : Time)
    (cs : List (Cut (goldilocksNode sp)))
    (h : ∀ l, .ac l ∈ cs → l.call ≠ .toFG) : ReportNext st self t cs := by
  intro k l C hk hl _
  exact (h l (List.mem_of_getElem? hk) hl).elim

private theorem reportNext_of_noCalendar
    (st : NodeState (goldilocksNode sp) R) (self : Fin sp.n) (t : Time)
    (cs : List (Cut (goldilocksNode sp))) (h : calendarCalls cs = []) :
    ReportNext st self t cs := by
  apply reportNext_of_noReport
  intro l hl hc
  have hm := (calendarCalls_mem cs true).mpr ⟨l, hl, hc⟩
  rw [h] at hm
  cases hm

private theorem reportNext_updateCuts (st : AsChainShape.State sp R binding) :
    ReportNext st.node st.envelope.self st.envelope.now (updateCuts st) := by
  classical
  intro k l C hk hl ht
  rw [updateCuts_eq] at hk ⊢
  dsimp only at hk ⊢
  cases he : AC.acToFG sp st.node.ac st.node.fg.toStore.toFrame st.envelope.now with
  | mk ac target =>
    cases target with
    | none =>
      simp only [he, List.append_nil] at hk ⊢
      cases k with
      | zero =>
        cases hk
        simp only [List.take_zero, List.foldl_nil] at ht
        have hn := congrArg Prod.snd he
        rw [ht] at hn
        cases hn
      | succ k => simp at hk
    | some B =>
      simp only [he, List.cons_append, List.nil_append] at hk ⊢
      unfold Node.attest at hk ⊢
      split at hk <;>
        cases k with
        | zero =>
          cases hk
          simp only [List.take_zero, List.foldl_nil] at ht
          have heq : B = C := Option.some.inj ((congrArg Prod.snd he).symm.trans ht)
          subst B
          exact ⟨_, rfl⟩
        | succ k =>
          cases k with
          | zero => cases hk
          | succ k => simp at hk

private theorem reportNext_pollCuts (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    ReportNext st.node st.envelope.self st.envelope.now (pollCuts release st) := by
  classical
  rw [pollCuts_eq]
  apply reportNext_append
  · apply reportNext_of_noCalendar
    split
    · exact calendarCalls_admissionCuts _
    · exact calendarCalls_nil
  · rw [foldl_flushCuts]
    have hid := afterFlush_identity release st
    have hk := congrArg Prod.fst hid
    have ht := congrArg Prod.snd hid
    dsimp only at hk ht
    dsimp only
    split
    · rw [← hk, ← ht]
      apply reportNext_append
      · exact reportNext_updateCuts _
      · exact reportNext_of_noCalendar _ _ _ _ (calendarCalls_updateAdmissions _ _)
    · exact reportNext_of_noCalendar _ _ _ _ calendarCalls_nil

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem reportNext_actCuts
    (st : (protoOf (compiled (AsChainShape.goldilocks S P)) E).State)
    (d : (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty) :
    ReportNext (st.1 hn).node (st.1 hn).envelope.self (st.1 hn).envelope.now
      (actCuts S P hn st d) := by
  classical
  cases d with
  | act s k => rw [actCuts_act]; exact reportNext_of_noCalendar _ _ _ _ calendarCalls_nil
  | propose s hs =>
    rw [actCuts_propose]
    exact reportNext_of_noCalendar _ _ _ _ (calendarCalls_proposalCuts _)
  | pollPropose t =>
    rw [actCuts_pollPropose]
    apply reportNext_of_noReport
    intro l hl hc
    rw [tickCuts_eq] at hl
    split at hl
    · simp only [List.mem_singleton] at hl
      cases hl
      cases hc
    · cases hl
  | poll t => rw [actCuts_poll]; exact reportNext_pollCuts _ _

omit [DecidableEq V] in
private theorem reportNext_dutyCuts (v : V)
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E))
    (d : (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty) :
    ReportNext (nd.st.1 hn).node (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (dutyCuts S P rho hn v nd d) := by
  classical
  rw [dutyCuts_eq]
  split
  · apply reportNext_append
    · exact reportNext_actCuts S P hn nd.st d
    · exact reportNext_of_noCalendar _ _ _ _ (calendarCalls_releaseCuts S P rho hn _ _ _)
  · exact reportNext_of_noCalendar _ _ _ _ calendarCalls_nil

omit [DecidableEq V] in
private theorem report_action_identity
    (st : (protoOf (compiled (AsChainShape.goldilocks S P)) E).State)
    (d : (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty) :
    let post := ((protoOf (compiled (AsChainShape.goldilocks S P)) E).act st d).1.1 hn
    (post.envelope.self, post.envelope.now) =
      ((st.1 hn).envelope.self, (st.1 hn).envelope.now) := by
  cases d with
  | act s k => rfl
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool,
      AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact propose_identity _ _ _ s
  | pollPropose t =>
    dsimp only [protoOf, compiled, compile, withMempool,
      AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact nodeTick_identity _ _ _
  | poll t =>
    dsimp only [protoOf, compiled, compile,
      AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact pollBatch_identity _ _ (t : Time)

omit [DecidableEq V] in
private theorem report_dutyStep_identity (v : V)
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E))
    (d : (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty) :
    let post := (rho.dutyStep v nd d).1.st.1 hn
    (post.envelope.self, post.envelope.now) =
      ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now) := by
  classical
  unfold Model.Run.dutyStep
  split
  · apply Model.releaseAll_invariant
      (P := protoOf (compiled (AsChainShape.goldilocks S P)) E)
      (fun st => ((st.1 hn).envelope.self, (st.1 hn).envelope.now) =
        ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now))
      rho.hash (rho.ownKey v)
    · intro st o hs _ h
      exact (recordOwn_identity (st.1 hn) o hs).trans h
    · exact report_action_identity S P hn nd.st d
  · rfl

omit [DecidableEq V] in
private theorem reportNext_dutiesCuts (v : V)
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E))
    (ds : List (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty) :
    ReportNext (nd.st.1 hn).node (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (dutiesCuts S P rho hn v nd ds) := by
  induction ds generalizing nd with
  | nil => rw [dutiesCuts_nil]; exact reportNext_of_noCalendar _ _ _ _ calendarCalls_nil
  | cons d ds ih =>
    rw [dutiesCuts_cons]
    apply reportNext_append
    · exact reportNext_dutyCuts S P rho hn _ _ _
    · rw [foldl_dutyCuts]
      have h := report_dutyStep_identity S P rho hn v nd d
      have hk := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      dsimp only at hk ht
      simpa only [hk, ht] using ih (rho.dutyStep v nd d).1

omit [DecidableEq V] in
private theorem reportNext_dutiesGossipCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E))
    (ds : List (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty) :
    ReportNext (nd.st.1 hn).node (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (dutiesGossipCuts S P rho hn v t nd ds) := by
  rw [dutiesGossipCuts_eq]
  apply reportNext_append
  · exact reportNext_dutiesCuts S P rho hn _ _ _
  · exact reportNext_of_noCalendar _ _ _ _ (calendarCalls_releaseCuts S P rho hn _ _ _)

omit [DecidableEq V] in
private theorem reportNext_engineTickCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E)) :
    ReportNext (nd.st.1 hn).node (nd.st.1 hn).envelope.self t
      (engineTickCuts S P rho hn v t nd) := by
  rw [engineTickCuts_eq]
  split
  · exact reportNext_dutiesGossipCuts S P rho hn v t
      ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock nd.st t
        (Model.mempool rho.inbox v t), nd.seen⟩ _
  · exact reportNext_of_noCalendar _ _ _ _ calendarCalls_nil

omit [DecidableEq V] in
private theorem reportNext_engineDeliveryCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E))
    (o : (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object) :
    ReportNext (nd.st.1 hn).node (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (engineDeliveryCuts S P rho hn v t nd o) := by
  rw [engineDeliveryCuts_eq]
  apply reportNext_append
  · exact reportNext_of_noCalendar _ _ _ _ (calendarCalls_visitCuts _ _ _ _)
  · rw [foldl_processCuts (nd.st.1 hn) o (Model.digests rho.hash o)]
    have h := process_identity (nd.st.1 hn) o (Model.digests rho.hash o)
    have hk := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    dsimp only at hk ht
    have hr : (((protoOf (compiled (AsChainShape.goldilocks S P)) E).process nd.st o
        (Model.digests rho.hash o)).1 hn) =
        AsChainShape.process (nd.st.1 hn) o (Model.digests rho.hash o) := by rfl
    simpa only [hr, hk, ht] using reportNext_dutiesGossipCuts S P rho hn v t
      ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).process nd.st o
        (Model.digests rho.hash o), nd.seen ++ [o]⟩ _

private theorem reportNext_engineEventCuts (v : V)
    (w : V → Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E))
    (e : Model.Event V (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object)
    (hkey : ((w v).st.1 hn).envelope.self = rho.ownKey v) :
    ReportNext ((w v).st.1 hn).node (rho.ownKey v)
      (engineEventClock S P hn v w e) (engineEventCuts S P rho hn v w e) := by
  cases e with
  | tick u t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts_tick, engineEventClock_tick, ite_true]
      rw [← hkey]
      exact reportNext_engineTickCuts S P rho hn v t (w v)
    · simp only [engineEventCuts_tick, he, ite_false]
      exact reportNext_of_noCalendar _ _ _ _ calendarCalls_nil
  | deliver u o t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts_deliver, engineEventClock_deliver, ite_true]
      rw [← hkey]
      exact reportNext_engineDeliveryCuts S P rho hn v t (w v) o
    · simp only [engineEventCuts_deliver, he, ite_false]
      exact reportNext_of_noCalendar _ _ _ _ calendarCalls_nil
  | restart u t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts_restart, engineEventClock_restart, ite_true]
      exact reportNext_of_noCalendar _ _ _ _ (calendarCalls_restartCuts _ _ _)
    · simp only [engineEventCuts_restart, he, ite_false]
      exact reportNext_of_noCalendar _ _ _ _ calendarCalls_nil

theorem timedMicroState_report_next (v : V) (i k : Nat) (t : Time)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (C : (goldilocksNode (S.params (pubOf E) hn)).Blk)
    (hc : (timedCutsAt S P rho hn v i)[k]? = some (t, .ac l))
    (hl : l.call = .toFG)
    (htarget : ((goldilocksNode (S.params (pubOf E) hn)).toFG
      (timedMicroState S P rho hn v i k).ac l.frame t).2 = some C) :
    ∃ signed, (timedCutsAt S P rho hn v i)[k + 1]? = some (t, .fg (.attest C signed)) := by
  cases he : rho.events[i]? with
  | none => rw [timedCutsAt_none S P rho hn v he] at hc; contradiction
  | some e =>
    rw [timedCutsAt_eq S P rho hn v he, List.getElem?_map] at hc
    cases hg : (engineEventCuts S P rho hn v (rho.stateBefore i) e)[k]? with
    | none => simp only [hg, Option.map_none] at hc; contradiction
    | some c =>
      simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨ht, rfl⟩ := hc
      subst t
      have ht' : ((goldilocksNode (S.params (pubOf E) hn)).toFG
          (((engineEventCuts S P rho hn v (rho.stateBefore i) e).take k).foldl
            (Node.cutPost AsChainShape.encodeAC (rho.ownKey v)
              (engineEventClock S P hn v (rho.stateBefore i) e))
            ((rho.stateBefore i v).st.1 hn).node).ac l.frame
          (engineEventClock S P hn v (rho.stateBefore i) e)).2 = some C := by
        simpa only [timedMicroState_eq, timedCutsAt_eq S P rho hn v he,
          ← List.map_take, List.foldl_map, timedNativeState_eq, stateAt] using htarget
      obtain ⟨signed, hs⟩ := reportNext_engineEventCuts S P rho hn v (rho.stateBefore i) e
        (self_eq_ownKey S P rho hn v i) k l C hg hl ht'
      exact ⟨signed, by simp only [timedCutsAt_eq S P rho hn v he, List.getElem?_map,
        hs, Option.map_some]⟩

/-- Every successful native report immediately attempts its attestation,
including attempts suppressed by the client record. -/
theorem nativeTrace_report_next (y : Fin (Fintype.card V)) (k : Nat)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (C : (goldilocksNode (S.params (pubOf E) hn)).Blk)
    (hc : (nativeTrace S P rho hn).CallAt y k (.ac l)) (hl : l.call = .toFG)
    (htarget : ((goldilocksNode (S.params (pubOf E) hn)).toFG
      ((nativeTrace S P rho hn).state y k).ac l.frame
      ((nativeTrace S P rho hn).time k)).2 = some C) :
    ∃ signed, (nativeTrace S P rho hn).CallAt y (k + 1) (.fg (.attest C signed)) ∧
      (nativeTrace S P rho hn).time (k + 1) = (nativeTrace S P rho hn).time k ∧
      ((nativeTrace S P rho hn).state y (k + 1)).fg =
        ((nativeTrace S P rho hn).state y k).fg := by
  obtain ⟨i, q, e, he, hg, hk, hnode⟩ := nativeTrace_origin S P rho hn hc.2
  have ht := nativeTrace_at S P rho hn he hg
  have hy : y = rho.ownKey e.node := hc.1.symm.trans hnode
  have hq := (List.getElem?_eq_some_iff.mp hg).1
  have ht' : ((goldilocksNode (S.params (pubOf E) hn)).toFG
      (timedMicroState S P rho hn e.node i q).ac l.frame
      ((nativeTrace S P rho hn).time k)).2 = some C := by
    rw [hy, hk, nativeTrace_state_at S P rho hn he hq.le] at htarget
    simpa only [← hk] using htarget
  obtain ⟨signed, hs⟩ := timedMicroState_report_next S P rho hn e.node i q _ l C hg hl ht'
  have hp := nativeTrace_at S P rho hn he hs
  have hqs := (List.getElem?_eq_some_iff.mp hs).1
  have hindex : nativeCutMap S P rho hn i + (q + 1) = k + 1 := by omega
  have hnext : (nativeTrace S P rho hn).CallAt y (k + 1) (.fg (.attest C signed)) :=
    hindex ▸ ⟨hp.1.trans hy.symm, hp.2.2.2.2.1⟩
  refine ⟨signed, hnext, ?_, ?_⟩
  · rw [← hindex, hp.2.1]
  · rw [hy, ← hindex, hk, nativeTrace_state_at S P rho hn he hqs.le,
      nativeTrace_state_at S P rho hn he hq.le,
      timedMicroState_succ S P rho hn e.node i q hg, Node.cutPost_ac]

end Consensus.Goldilocks.Dynasty.Simulation
end
