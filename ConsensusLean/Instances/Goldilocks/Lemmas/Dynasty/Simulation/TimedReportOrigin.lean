module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedActions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCalendarEngine
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace

public section

namespace Consensus.Goldilocks.Dynasty.Node

variable {P : Params} {A : NodeAC P} {R : Registry P.n}

/-- Source calls either return nothing or immediately call the FG on their report. -/
inductive ReportLaws (encode : A.Payload → Nat) (self : Fin P.n) (t : Time) :
    NodeState A R → List (Cut A) → Prop
  | nil (st) : ReportLaws encode self t st []
  | other (st) (c : Cut A) (cs)
      (not_report : ∀ l, c = .ac l → l.call = .toFG →
        (A.toFG st.ac l.frame t).2 = none)
      (tail : ReportLaws encode self t (cutPost encode self t st c) cs) :
      ReportLaws encode self t st (c :: cs)
  | source (st) (l : ACLabel A) (B : A.Blk) (signed : Option (FG.Att P.n)) (cs)
      (call : l.call = .toFG)
      (target : (A.toFG st.ac l.frame t).2 = some B)
      (tail : ReportLaws encode self t
        (cutPost encode self t (cutPost encode self t st (.ac l))
          (.fg (.attest B signed))) cs) :
      ReportLaws encode self t st (.ac l :: .fg (.attest B signed) :: cs)

theorem reportLaws_append (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (cs ds : List (Cut A))
    (hc : ReportLaws encode self t st cs)
    (hd : ReportLaws encode self t (cs.foldl (cutPost encode self t) st) ds) :
    ReportLaws encode self t st (cs ++ ds) := by
  induction hc with
  | nil => exact hd
  | other st c cs hn _ ih => exact .other _ _ _ hn (ih hd)
  | source st l B signed cs hcall htarget _ ih =>
    exact .source _ _ _ _ _ hcall htarget (ih hd)

theorem reportLaws_of_noReport (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (cs : List (Cut A))
    (h : ∀ l : ACLabel A, .ac l ∈ cs → l.call ≠ .toFG) :
    ReportLaws encode self t st cs := by
  induction cs generalizing st with
  | nil => exact .nil _
  | cons c cs ih =>
    refine .other _ _ _ ?_ (ih _ ?_)
    · intro l he hc
      exact (h l (he ▸ List.mem_cons_self) hc).elim
    · intro l hl
      exact h l (List.mem_cons_of_mem _ hl)

theorem reportLaws_source_next (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (cs : List (Cut A)) (h : ReportLaws encode self t st cs)
    (k : Nat) (l : ACLabel A) (B : A.Blk)
    (hk : cs[k]? = some (.ac l)) (hc : l.call = .toFG)
    (hb : (A.toFG ((cs.take k).foldl (cutPost encode self t) st).ac l.frame t).2 = some B) :
    ∃ signed, cs[k + 1]? = some (.fg (.attest B signed)) ∧
      ((cs.take (k + 1)).foldl (cutPost encode self t) st).fg =
        ((cs.take k).foldl (cutPost encode self t) st).fg := by
  induction h generalizing k with
  | nil => simp at hk
  | other st c cs hn tail ih =>
    cases k with
    | zero =>
      have he := Option.some.inj hk
      simp only [List.take_zero, List.foldl_nil] at hb
      rw [hn l he hc] at hb
      contradiction
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      obtain ⟨signed, hs, hf⟩ := ih k hk (by
        simpa only [List.take_succ_cons, List.foldl_cons] using hb)
      exact ⟨signed, hs, by
        simpa only [List.take_succ_cons, List.foldl_cons, Nat.succ_eq_add_one] using hf⟩
  | source st l' C signed cs hcall htarget tail ih =>
    cases k with
    | zero =>
      have he := Cut.ac.inj (Option.some.inj hk)
      subst l'
      simp only [List.take_zero, List.foldl_nil] at hb
      rw [htarget] at hb
      have he := Option.some.inj hb
      subst C
      refine ⟨signed, rfl, ?_⟩
      simp only [List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
        cutPost_ac]
    | succ k =>
      cases k with
      | zero => cases hk
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk
        obtain ⟨signed, hs, hf⟩ := ih k hk (by
          simpa only [List.take_succ_cons, List.foldl_cons] using hb)
        exact ⟨signed, hs, by
          simpa only [List.take_succ_cons, List.foldl_cons, Nat.succ_eq_add_one,
            Nat.add_assoc] using hf⟩

end Consensus.Goldilocks.Dynasty.Node

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

theorem reportLaws_of_noCalendar (st : NodeState (goldilocksNode sp) R)
    (self : Fin sp.n) (t : Time) (cs : List (Cut (goldilocksNode sp)))
    (h : calendarCalls cs = []) : Node.ReportLaws AsChainShape.encodeAC self t st cs := by
  apply Node.reportLaws_of_noReport
  intro l hl hc
  have hm := (calendarCalls_mem cs true).mpr ⟨l, hl, hc⟩
  rw [h] at hm
  cases hm

theorem reportLaws_updateCuts (st : AsChainShape.State sp R binding) :
    Node.ReportLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (updateCuts st) := by
  classical
  rw [updateCuts_eq]
  dsimp only
  cases he : AC.acToFG sp st.node.ac st.node.fg.toStore.toFrame st.envelope.now with
  | mk ac target =>
    cases target with
    | none =>
      simp only [List.append_nil]
      refine .other _ _ _ ?_ (.nil _)
      intro l hl _
      cases hl
      exact congrArg Prod.snd he
    | some C =>
      simp only [List.cons_append, List.nil_append]
      unfold Node.attest
      split <;> exact .source _ _ _ _ _ rfl (congrArg Prod.snd he) (.nil _)

theorem reportLaws_pollCuts (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding) :
    Node.ReportLaws AsChainShape.encodeAC st.envelope.self st.envelope.now st.node
      (pollCuts release st) := by
  classical
  rw [pollCuts_eq]
  apply Node.reportLaws_append
  · apply reportLaws_of_noCalendar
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
      apply Node.reportLaws_append
      · exact reportLaws_updateCuts _
      · exact reportLaws_of_noCalendar _ _ _ _ (calendarCalls_updateAdmissions _ _)
    · exact .nil _

open Shape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
theorem reportLaws_actCuts
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty) :
    Node.ReportLaws AsChainShape.encodeAC (st.1 hn).envelope.self (st.1 hn).envelope.now
      (st.1 hn).node (actCuts S P hn st d) := by
  classical
  cases d with
  | act s k => rw [actCuts_act]; exact .nil _
  | propose s hs =>
    rw [actCuts_propose]
    exact reportLaws_of_noCalendar _ _ _ _ (calendarCalls_proposalCuts _)
  | pollPropose t =>
    rw [actCuts_pollPropose]
    apply Node.reportLaws_of_noReport
    intro l hl hc
    have hm := (calendarCalls_mem _ true).mpr ⟨l, hl, hc⟩
    rw [calendarCalls_tickCuts] at hm
    split at hm <;> simp at hm
  | poll t => rw [actCuts_poll]; exact reportLaws_pollCuts _ _

omit [DecidableEq V] in
theorem reportLaws_dutyCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty) :
    Node.ReportLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (dutyCuts S P rho hn v nd d) := by
  classical
  rw [dutyCuts_eq]
  split
  · apply Node.reportLaws_append
    · exact reportLaws_actCuts S P hn nd.st d
    · exact reportLaws_of_noCalendar _ _ _ _ (calendarCalls_releaseCuts S P rho hn _ _ _)
  · exact .nil _

omit [DecidableEq V] in
private theorem action_identity
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).State)
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty) :
    let post :=
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).act st d).1.1 hn
    (post.envelope.self, post.envelope.now) =
      ((st.1 hn).envelope.self, (st.1 hn).envelope.now) := by
  cases d with
  | act s k => rfl
  | propose s hs =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact propose_identity _ _ _ s
  | pollPropose t =>
    dsimp only [protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact nodeTick_identity _ _ _
  | poll t =>
    dsimp only [protoOf, compiled, compile,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    exact pollBatch_identity _ _ (t : Time)

omit [DecidableEq V] in
private theorem dutyStep_identity (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (d : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty) :
    let post := (rho.dutyStep v nd d).1.st.1 hn
    (post.envelope.self, post.envelope.now) =
      ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now) := by
  classical
  unfold Model.Run.dutyStep
  split
  · apply Model.releaseAll_invariant
      (P := protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
      (fun st => ((st.1 hn).envelope.self, (st.1 hn).envelope.now) =
        ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now))
      rho.hash (rho.ownKey v)
    · intro st o hs _ h
      exact (recordOwn_identity (st.1 hn) o hs).trans h
    · exact action_identity S P hn nd.st d
  · rfl

omit [DecidableEq V] in
theorem reportLaws_dutiesCuts (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty) :
    Node.ReportLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (dutiesCuts S P rho hn v nd ds) := by
  induction ds generalizing nd with
  | nil => rw [dutiesCuts_nil]; exact .nil _
  | cons d ds ih =>
    rw [dutiesCuts_cons]
    apply Node.reportLaws_append
    · exact reportLaws_dutyCuts S P rho hn _ _ _
    · rw [foldl_dutyCuts]
      have h := dutyStep_identity S P rho hn v nd d
      have hk := congrArg Prod.fst h
      have ht := congrArg Prod.snd h
      dsimp only at hk ht
      simpa only [hk, ht] using ih (rho.dutyStep v nd d).1

omit [DecidableEq V] in
theorem reportLaws_dutiesGossipCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (ds : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Duty) :
    Node.ReportLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (dutiesGossipCuts S P rho hn v t nd ds) := by
  rw [dutiesGossipCuts_eq]
  apply Node.reportLaws_append
  · exact reportLaws_dutiesCuts S P rho hn _ _ _
  · exact reportLaws_of_noCalendar _ _ _ _ (calendarCalls_releaseCuts S P rho hn _ _ _)

omit [DecidableEq V] in
theorem reportLaws_engineTickCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)) :
    Node.ReportLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self t
      (nd.st.1 hn).node (engineTickCuts S P rho hn v t nd) := by
  rw [engineTickCuts_eq]
  split
  · exact reportLaws_dutiesGossipCuts S P rho hn v t
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).clock nd.st t
        (Model.mempool rho.inbox v t), nd.seen⟩ _
  · exact .nil _

omit [DecidableEq V] in
theorem reportLaws_engineDeliveryCuts (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (o : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Object) :
    Node.ReportLaws AsChainShape.encodeAC (nd.st.1 hn).envelope.self (nd.st.1 hn).envelope.now
      (nd.st.1 hn).node (engineDeliveryCuts S P rho hn v t nd o) := by
  rw [engineDeliveryCuts_eq]
  apply Node.reportLaws_append
  · exact reportLaws_of_noCalendar _ _ _ _ (calendarCalls_visitCuts _ _ _ _)
  · rw [foldl_processCuts (nd.st.1 hn) o (Model.digests rho.hash o)]
    have h := process_identity (nd.st.1 hn) o (Model.digests rho.hash o)
    have hk := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    dsimp only at hk ht
    have hr :
        (((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).process nd.st o
        (Model.digests rho.hash o)).1 hn) =
        AsChainShape.process (nd.st.1 hn) o (Model.digests rho.hash o) := by rfl
    simpa only [hr, hk, ht] using reportLaws_dutiesGossipCuts S P rho hn v t
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).process nd.st o
        (Model.digests rho.hash o), nd.seen ++ [o]⟩ _

theorem reportLaws_engineEventCuts (v : V)
    (w : V → Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E))
    (e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E).Object)
    (hkey : ((w v).st.1 hn).envelope.self = rho.ownKey v) :
    Node.ReportLaws AsChainShape.encodeAC (rho.ownKey v)
      (engineEventClock S P hn v w e) ((w v).st.1 hn).node
      (engineEventCuts S P rho hn v w e) := by
  cases e with
  | tick u t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts_tick, engineEventClock_tick, ite_true]
      rw [← hkey]
      exact reportLaws_engineTickCuts S P rho hn v t (w v)
    · simp only [engineEventCuts_tick, he, ite_false]; exact .nil _
  | deliver u o t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts_deliver, engineEventClock_deliver, ite_true]
      rw [← hkey]
      exact reportLaws_engineDeliveryCuts S P rho hn v t (w v) o
    · simp only [engineEventCuts_deliver, he, ite_false]; exact .nil _
  | restart u t =>
    by_cases he : u = v
    · subst u
      simp only [engineEventCuts_restart, engineEventClock_restart, ite_true]
      exact reportLaws_of_noCalendar _ _ _ _ (calendarCalls_restartCuts _ _ _)
    · simp only [engineEventCuts_restart, he, ite_false]; exact .nil _

theorem timedMicroState_report_next (v : V) (i k : Nat) (t : Time)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (B : Blk (S.params (pubOf E) hn))
    (hc : (timedCutsAt S P rho hn v i)[k]? = some (t, .ac l))
    (hl : l.call = .toFG)
    (hb : ((goldilocksNode (S.params (pubOf E) hn)).toFG
      (timedMicroState S P rho hn v i k).ac l.frame t).2 = some B) :
    ∃ signed, (timedCutsAt S P rho hn v i)[k + 1]? =
      some (t, .fg (.attest B signed)) ∧
      (timedMicroState S P rho hn v i (k + 1)).fg =
        (timedMicroState S P rho hn v i k).fg := by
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
      obtain ⟨signed, hs, hf⟩ := Node.reportLaws_source_next
        AsChainShape.encodeAC (rho.ownKey v)
        (engineEventClock S P hn v (rho.stateBefore i) e)
        ((rho.stateBefore i v).st.1 hn).node _
        (reportLaws_engineEventCuts S P rho hn v (rho.stateBefore i) e
          (self_eq_ownKey S P rho hn v i)) k l B hg hl (by
          simpa only [timedMicroState_eq, timedCutsAt_eq S P rho hn v he,
            ← List.map_take, List.foldl_map, timedNativeState_eq, stateAt] using hb)
      refine ⟨signed, ?_, ?_⟩
      · simp only [timedCutsAt_eq S P rho hn v he, List.getElem?_map, hs, Option.map_some]
      · simpa only [timedMicroState_eq, timedCutsAt_eq S P rho hn v he,
          ← List.map_take, List.foldl_map, timedNativeState_eq, stateAt] using hf

theorem nativeTrace_report_next (y : Fin (Fintype.card V)) (k : Nat)
    (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (B : Blk (S.params (pubOf E) hn))
    (hc : (nativeTrace S P rho hn).CallAt y k (.ac l)) (hl : l.call = .toFG)
    (hb : ((goldilocksNode (S.params (pubOf E) hn)).toFG
      ((nativeTrace S P rho hn).state y k).ac l.frame
      ((nativeTrace S P rho hn).time k)).2 = some B) :
    ∃ signed, (nativeTrace S P rho hn).CallAt y (k + 1) (.fg (.attest B signed)) ∧
      (nativeTrace S P rho hn).time (k + 1) = (nativeTrace S P rho hn).time k ∧
      ((nativeTrace S P rho hn).state y (k + 1)).fg =
        ((nativeTrace S P rho hn).state y k).fg := by
  obtain ⟨i, q, e, he, hg, hk, hnode⟩ := nativeTrace_origin S P rho hn hc.2
  have ht := nativeTrace_at S P rho hn he hg
  have hy : y = rho.ownKey e.node := hc.1.symm.trans hnode
  have hq := (List.getElem?_eq_some_iff.mp hg).1
  have hb' : ((goldilocksNode (S.params (pubOf E) hn)).toFG
      (timedMicroState S P rho hn e.node i q).ac l.frame
      ((nativeTrace S P rho hn).time (nativeCutMap S P rho hn i + q))).2 = some B := by
    rwa [hy, hk, nativeTrace_state_at S P rho hn he hq.le] at hb
  obtain ⟨signed, hs, hf⟩ := timedMicroState_report_next S P rho hn e.node i q _ l B hg hl
    (by rwa [ht.2.1] at hb')
  have hp := nativeTrace_at S P rho hn he hs
  have hnext : k + 1 = nativeCutMap S P rho hn i + (q + 1) := by omega
  refine ⟨signed, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hnext, hp.1]; exact hy.symm
  · rw [hnext]; exact hp.2.2.2.2.1
  · rw [hnext, hp.2.1, hk, ht.2.1]
  · rw [hy, hnext, hk,
      nativeTrace_state_at S P rho hn he (List.getElem?_eq_some_iff.mp hs).1.le,
      nativeTrace_state_at S P rho hn he hq.le]
    exact hf

end Consensus.Goldilocks.Dynasty.Simulation
