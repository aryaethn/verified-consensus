module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTickLabels
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedGroupQueries
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRestart
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedLocalFacts
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {sp : AC.ACParams} {R : Registry sp.n} {binding : VoteBinding}

/-- Clock-reset polls cannot admit held attestations or run a source update. -/
theorem pollCuts_before_tick (release : Fin sp.n → Time → Bool)
    (st : AsChainShape.State sp R binding)
    (ht : st.envelope.ticked = false) (hd : st.envelope.fgDue = false) :
    pollCuts release st = [] := by
  rw [pollCuts_eq, afterFlush_eq, ht]
  simp only [Bool.and_false, Bool.false_eq_true, ite_false, hd, List.nil_append]

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem releaseCuts_data (k : Model.Key (pubOf E))
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (cs : List (Wire (Fintype.card V) S.vote))
    (hc : ∀ o ∈ cs, ∃ b, o.msg = .data b) :
    releaseCuts S epochOf rho hn k nd cs = [] := by
  induction cs generalizing nd with
  | nil => exact releaseCuts_nil S epochOf rho hn k nd
  | cons c cs ih =>
    have ht : ∀ o ∈ cs, ∃ b, o.msg = .data b :=
      fun o ho => hc o (List.mem_cons_of_mem _ ho)
    rw (config := { transparency := .default }) [releaseCuts_cons]
    split
    · obtain ⟨b, hb⟩ := hc c List.mem_cons_self
      have hz : recordOwnCuts (nd.st.1 hn) c (Model.digests rho.hash c) = [] := by
        rw (config := { transparency := .default }) [recordOwnCuts_eq]
        cases c with
        | mk auth msg children =>
          change msg = .data b at hb
          subst msg
          cases auth with
          | none => rfl
          | signed k role => cases role <;> rfl
      rw [hz, List.nil_append]
      exact ih _ ht
    · exact ih _ ht

omit [DecidableEq V] in
/-- Poll candidates are data wires, never own proposer-block admissions. -/
theorem releaseCuts_poll (v : V)
    (st : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        (u : Nat) :
    releaseCuts S epochOf rho hn (rho.ownKey v) nd
      (rho.signedCandidate v (.poll u)
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
            (.poll u)).2) = [] := by
  apply releaseCuts_data
  intro o ho
  obtain ⟨m, cs, hm, _, _, rfl⟩ := rho.mem_signedCandidate.mp ho
  have ha :
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act st
          (.poll u)).2 =
      (AsChainShape.pollBatch (S.release (pubOf E)) (st.1 hn) (u : Time)).2.map
        (fun q => (Model.Msg.data q.1, q.2)) := by
    dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    rfl
  rw [ha] at hm
  obtain ⟨q, _, he⟩ := List.mem_map.mp hm
  cases he
  exact ⟨q.1, rfl⟩

omit [DecidableEq V] in
/-- The two leading engine drains have no native cuts after the clock reset. -/
theorem dutyCuts_poll_before_tick (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        (u : Nat)
    (ht : (nd.st.1 hn).envelope.ticked = false)
    (hd : (nd.st.1 hn).envelope.fgDue = false) :
    dutyCuts S epochOf rho hn v nd (.poll u) = [] := by
  rw (config := { transparency := .default }) [dutyCuts_eq]
  split
  · rw (config := { transparency := .default })
      [actCuts_poll, pollCuts_before_tick _ _ ht hd, List.nil_append]
    exact releaseCuts_poll S epochOf rho hn v nd.st _ u
  · rfl

omit [DecidableEq V] in
private theorem dutyStep_poll_ticked (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        (u : Nat)
    (ht : (nd.st.1 hn).envelope.ticked = false)
    (hd : (nd.st.1 hn).envelope.fgDue = false) :
    ((rho.dutyStep v nd (.poll u)).1.st.1 hn).envelope.ticked = false := by
  rw (config := { transparency := .default }) [rho.dutyStep_eq]
  split
  · apply Model.releaseAll_invariant
      (fun st :
          (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).State =>
        (st.1 hn).envelope.ticked = false) rho.hash (rho.ownKey v)
    · intro st o hs ho h
      have hc := Model.releaseAll_subset _ _ _ _ o ho
      obtain ⟨m, cs, hm, _, _, rfl⟩ := rho.mem_signedCandidate.mp hc
      obtain ⟨⟨b, children⟩, _, he⟩ := List.mem_map.mp hm
      injection he with hm hcs
      subst m cs
      have he : (AsChainShape.recordOwn (st.1 hn) (Model.Obj.mk
          (.signed (rho.ownKey v)
            ((protoOf
                (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).candidateRole
              (.poll u) (.data b))) (.data b) children) hs).envelope.ticked =
          (st.1 hn).envelope.ticked := by
        unfold AsChainShape.recordOwn
        split
        · rfl
        · rename_i heq
          cases congrArg Model.Obj.msg heq
        · rfl
      exact he.trans h
    · dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
        Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
      rw [dite_eq_left hn]
      change (AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn)
        (u : Time)).1.envelope.ticked = _
      unfold AsChainShape.pollBatch
      simp only [ht, Bool.and_false, Bool.false_eq_true, ite_false, hd]
  · exact ht

omit [DecidableEq V] in
/-- The first cut of a public engine tick is its AC tick, not a drain admission. -/
theorem engineTickCuts_head (v : V) (t : Time)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ht : 0 ≤ t) (hw : E.awake v t = true)
    (hp : (S.params (pubOf E) hn).toParams.IsPublic t)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hd : (nd.st.1 hn).envelope.fgDue = false) :
    ∃ l : ACLabel (goldilocksNode (S.params (pubOf E) hn)),
      (engineTickCuts S epochOf rho hn v t nd).head? = some (.ac l) ∧ l.call = .tick := by
  classical
  rw [engineTickCuts_eq, hw]
  simp only [ite_true]
  rw [dutiesGossipCuts_eq]
  have hds : (protoOf
      (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t =
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
        (skeleton (pubOf E) S.vote).proposeAt t ++ [.poll t.toNat, .poll t.toNat] := by
    change (skeleton (pubOf E) S.vote).duties t = _
    simp only [Skeleton.duties, Skeleton.stepAt, skeleton, ht, ite_true,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append]
    rfl
  rw [hds]
  let clocked : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock nd.st t
      (Model.mempool rho.inbox v t), nd.seen⟩
  have hct : (clocked.st.1 hn).envelope.ticked = false := rfl
  have hcd : (clocked.st.1 hn).envelope.fgDue = false := hd
  have hcn : (clocked.st.1 hn).envelope.now = t := rfl
  have h1t := dutyStep_poll_ticked S epochOf rho hn v clocked t.toNat hct hcd
  have h1d := dutyStep_poll_due S epochOf rho hn v clocked t.toNat hsel
  have h2t := (dutyStep_poll_ticked S epochOf rho hn v
    (rho.dutyStep v clocked (.poll t.toNat)).1 t.toNat h1t h1d)
  have h2d := dutyStep_poll_due S epochOf rho hn v
    (rho.dutyStep v clocked (.poll t.toNat)).1 t.toNat hsel
  rw (config := { transparency := .default })
    [List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      dutiesCuts_cons, dutyCuts_poll_before_tick S epochOf rho hn _ _ _ hct hcd,
      List.nil_append, dutiesCuts_cons,
      dutyCuts_poll_before_tick S epochOf rho hn _ _ _ h1t h1d, List.nil_append,
      dutiesCuts_cons, dutyCuts_eq]
  rw (config := { transparency := .default }) [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.pollPropose t.toNat))
      from hsel)]
  rw (config := { transparency := .default }) [actCuts_pollPropose, tickCuts_eq,
    dutyStep_poll_now S epochOf rho hn _ _ _ hsel,
    dutyStep_poll_now S epochOf rho hn _ _ _ hsel, hcn, ite_eq_left hp]
  simp only [List.cons_append]
  unfold Node.acCall
  exact ⟨_, rfl, rfl⟩

/-- A public native engine tick starts immediately with its actual AC tick.
Thus its full-state prefix through that tick's pre-state is the singleton
group-start state, with no intervening FG mutation. -/
theorem nativeTickQuery_first_call (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time} {due : Bool} {i : Nat}
    (hq : NativeTickQuery S epochOf rho hn y j t due i) :
    ∃ l : ACLabel (goldilocksNode (S.params (pubOf E) hn)),
      (nativeACTrace S epochOf rho hn).CallAt y j l ∧ l.call = .tick ∧
        (nativeTrace S epochOf rho hn).time j = t := by
  rw [nativeTickQuery_iff] at hq
  obtain ⟨he, rfl, hp, _⟩ := hq
  obtain ⟨l, hl, hcall⟩ := engineTickCuts_head S epochOf rho hn (rho.key y) t
    (rho.stateBefore i (rho.key y)) (hv.in_horizon _ (List.mem_of_getElem? he)).1
    (hv.tick_awake _ _ (List.mem_of_getElem? he)) hp
    (engine_poll_selected S epochOf rho hv _) (engine_outbox_due S epochOf rho hn hv _ i).2
  have hc : (timedCutsAt S epochOf rho hn (rho.key y) i)[0]? = some (t, .ac l) := by
    rw [timedCutsAt_tick S epochOf rho hn _ _ _ he, List.getElem?_map]
    rw [← List.head?_eq_getElem?, hl]
    rfl
  have ha := nativeTrace_at S epochOf rho hn he hc
  simp only [Nat.add_zero, Model.Event.node, Model.Run.ownKey,
    rho.key.symm_apply_apply] at ha
  refine ⟨l, (nativeACTrace_callAt S epochOf rho hn y _ l).mpr ⟨ha.1, ha.2.2.2.2.1⟩,
    hcall, ha.2.1⟩

/-- Earlier same-time native calls are actual restart cuts. This statement
covers FG labels too, rather than merely classifying the AC projection. -/
theorem nativeTrace_before_tick_restart (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i k : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick (rho.key y) t))
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k c)
    (hk : k < nativeCutMap S epochOf rho hn i)
    (ht : (nativeTrace S epochOf rho hn).time k = t) :
    (nativeACTrace S epochOf rho hn).RestartAt y k := by
  obtain ⟨j, q, e, hj, hidx, htime, hnode, hg⟩ :=
    nativeTrace_time_event S epochOf rho hn hv hc.2
  have hji : j < i := by
    by_contra! h
    have hm := nativeCutMap_mono S epochOf rho hn h
    omega
  have hn' : e.node = rho.key y := by
    rw [← hc.1, hnode]
    exact (rho.key.apply_symm_apply e.node).symm
  have hs := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv hj he hji
  have het : e.time = t := htime.symm.trans ht
  rcases hs with hs | ⟨_, hp⟩
  · exact (lt_irrefl _ (het ▸ hs)).elim
  · cases e with
    | deliver w o u => simp only [Model.Event.phase] at hp; omega
    | tick w u =>
      change w = rho.key y at hn'
      change u = t at het
      subst w u
      obtain ⟨_, hj'⟩ := List.getElem?_eq_some_iff.mp hj
      obtain ⟨_, hi'⟩ := List.getElem?_eq_some_iff.mp he
      have h := hv.nodup.getElem_inj_iff.mp (hj'.trans hi'.symm)
      omega
    | restart w u =>
      change w = rho.key y at hn'
      subst w
      simp only [Model.Event.node, Model.Event.time] at hg
      rw [timedCutsAt_restart S epochOf rho hn _ _ _ hj, restartCuts_eq] at hg
      have hlen := (List.getElem?_eq_some_iff.mp hg).1
      have hq : q = 0 := by
        simp only [Node.restart, Node.acCall, List.length_map,
          List.length_singleton] at hlen
        omega
      subst q
      rw [Nat.add_zero] at hidx
      subst k
      simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using
        (nativeACTrace_restart_at S epochOf rho hn hj).1

/-- A joined native reader has no same-time call before its public tick. -/
theorem nativeTrace_not_before_tick (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i k : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick (rho.key y) t))
    (hj : AC.JoinedAt (nativeACTrace S epochOf rho hn) y t)
    (hc : ∃ c, (nativeTrace S epochOf rho hn).CallAt y k c)
    (hk : k < nativeCutMap S epochOf rho hn i)
    (ht : (nativeTrace S epochOf rho hn).time k = t) : False := by
  obtain ⟨c, hc⟩ := hc
  have hr := nativeTrace_before_tick_restart S epochOf rho hn hv he hc hk ht
  have hclock : (nativeACTrace S epochOf rho hn).time k = t :=
    (nativeACTrace_time_eq S epochOf rho hn k).trans ht
  have hb := hj k hr hclock.le
  rw [hclock] at hb
  have h0 := (hv.in_horizon _ (List.mem_of_getElem? he)).1
  have hs := (AC.ts_le_iff_le_slot (S.params (pubOf E) hn) h0
    ((S.params (pubOf E) hn).slot t)).mpr le_rfl
  change 0 ≤ t at h0
  change (S.params (pubOf E) hn).ts ((S.params (pubOf E) hn).slot t) ≤ t at hs
  have hΔ : 0 < (S.params (pubOf E) hn).Δ := (S.params (pubOf E) hn).toParams.hΔ
  simp only [AC.ACParams.ts] at hb hs
  nlinarith

/-- The native public tick is the joined reader's first call at that clock.
The AC tick occurs at the group start itself, so no intra-group prefix
transport or generic restart-group shape assumption is required. -/
theorem projectedTrace_tick_first_call (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time} {x : Nat} {due : Bool}
    (hg : (projectedTrace S epochOf rho hn).GroupAtWith
      (nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg)
      y j t (.tick x due))
    (hj : AC.JoinedAt (nativeACTrace S epochOf rho hn) y t) :
    (∃ l, (projectedTrace S epochOf rho hn).projAC.CallAt y j l ∧
      l.call = .tick ∧ (projectedTrace S epochOf rho hn).time j = t) ∧
    (∀ k < j, (projectedTrace S epochOf rho hn).time k = t →
      ¬ (projectedTrace S epochOf rho hn).IsCall y k) := by
  obtain ⟨i, hq⟩ := nativeTrace_tick_origin S epochOf rho hn hv
    (projectedTrace S epochOf rho hn) (projectedTrace_node S epochOf rho hn)
    (projectedTrace_time S epochOf rho hn) (projectedTrace_event S epochOf rho hn)
    (projectedTrace_pos S epochOf rho hn) (projectedTrace_label S epochOf rho hn) _
    (nativeEventLabels_tickCalendar S epochOf rho hn hv _ proposer dg) hg
  obtain ⟨l, hc, hl, ht⟩ := nativeTickQuery_first_call S epochOf rho hn hv hq
  refine ⟨⟨l, (projectedTrace_projAC_callAt S epochOf rho hn y j l).mpr hc, hl, ?_⟩, ?_⟩
  · rw [projectedTrace_time]; exact ht
  · intro k hk htime ⟨c, hc⟩
    rw [nativeTickQuery_iff] at hq
    apply nativeTrace_not_before_tick S epochOf rho hn hv hq.1 hj
      ⟨c, (projectedTrace_callAt S epochOf rho hn y k c).mp hc⟩
    · rwa [← hq.2.1]
    · rwa [projectedTrace_time] at htime

end Consensus.Goldilocks.Dynasty.Simulation
end
