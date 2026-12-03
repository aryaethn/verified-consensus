module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.LocalRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # The tick order of the ePBS run trace before an `attest` call

Before every event, a node's output queue holds only AC messages, and its delivery queue is empty
when its `.receive` duty runs (every delivery processes the queue at once) (`runQueues`). So the
FG calls of a tick before its `attest` call are the admissions of the node's own proposal of the
tick's slot (`Calls.tickCalls_split`). Events at the same time come restarts first, then ticks,
then deliveries, and a node ticks once at a time, so every call of the node before its `attest`
call at the same time is such an admission (`fg_attest_order`). -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model Consensus.EpbsGoldilocks.Family Calls

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n)

/-- The queues of node `v`: AC messages to output, and nothing delivered if `.receive` runs. -/
def Queues (v : V) (L : Local ep (pubOf E)) : Prop :=
  OutAc L ∧ (rho.ownKey v ∈ rho.sel ((Pr ep E).role (.receive 0)) → L.inbox = [])

omit [DecidableEq V] in
theorem queues_iff {v : V} {L : Local ep (pubOf E)} : Queues rho v L ↔
    OutAc L ∧ (rho.ownKey v ∈ rho.sel ((Pr ep E).role (.receive 0)) → L.inbox = []) := Iff.rfl

omit [DecidableEq V] in
theorem releaseAll_keeps (k : Key (pubOf E)) (cs : List (Pr ep E).Object)
    (nd : Model.Node (Pr ep E)) : Keeps nd.st (releaseAll (Pr ep E) rho.hash k nd cs).1.st := by
  induction cs generalizing nd with
  | nil => exact Keeps.refl _
  | cons c cs ih =>
    unfold releaseAll
    split
    · exact (keeps_recordOwn nd.st c (digests rho.hash c)).trans
        (ih ⟨(Pr ep E).recordOwn nd.st c (digests rho.hash c), nd.seen ++ [c]⟩)
    · exact ih nd

omit [DecidableEq V] in
/-- One duty: `OutAc` is kept; the delivery queue is kept, except that a running `.receive`
empties it. -/
theorem dutyStep_queues (v : V) (d : (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (hO : OutAc nd.st) :
    OutAc (rho.dutyStep v nd d).1.st ∧
      ((∀ t, d ≠ .receive t) → (rho.dutyStep v nd d).1.st.inbox = nd.st.inbox) ∧
      (∀ t, d = .receive t → rho.ownKey v ∈ rho.sel ((Pr ep E).role d) →
        (rho.dutyStep v nd d).1.st.inbox = []) ∧
      (rho.ownKey v ∉ rho.sel ((Pr ep E).role d) → (rho.dutyStep v nd d).1 = nd) := by
  rw [Run.dutyStep_eq]
  by_cases hs : rho.ownKey v ∈ rho.sel ((Pr ep E).role d)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    have hR := keeps_iff.mp (releaseAll_keeps rho (rho.ownKey v)
      (rho.signedCandidate v d ((Pr ep E).act nd.st d).2) ⟨((Pr ep E).act nd.st d).1, nd.seen⟩)
    by_cases hr : ∃ t, d = .receive t
    · obtain ⟨t, rfl⟩ := hr
      obtain ⟨-, h2, h3⟩ := act_receive nd.st t
      exact ⟨hR.2.2 h3, fun h => absurd rfl (h t), fun _ _ _ => hR.2.1.trans h2,
        fun h => absurd hs h⟩
    · push Not at hr
      have hk := keeps_iff.mp (keeps_act nd.st hr)
      exact ⟨hR.2.2 (hk.2.2 hO), fun _ => hR.2.1.trans hk.2.1, fun t h => absurd h (hr t),
        fun h => absurd hs h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact ⟨hO, fun _ => rfl, fun _ _ h => absurd h hs, fun _ => rfl⟩

omit [DecidableEq V] in
theorem dutyStep_keepsQueues (v : V) (d : (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (h : Queues rho v nd.st) : Queues rho v (rho.dutyStep v nd d).1.st := by
  obtain ⟨hO, hI⟩ := (queues_iff rho).mp h
  obtain ⟨h1, h2, h3, -⟩ := dutyStep_queues rho v d nd hO
  refine (queues_iff rho).mpr ⟨h1, fun hs => ?_⟩
  by_cases hr : ∃ t, d = .receive t
  · obtain ⟨t, rfl⟩ := hr
    exact h3 t rfl hs
  · push Not at hr
    exact (h2 hr).trans (hI hs)

omit [DecidableEq V] in
theorem runDuties_queues (v : V) (ds : List (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (h : Queues rho v nd.st) : Queues rho v (rho.runDuties v nd ds).1.st := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    rw [Run.runDuties_cons]
    exact ih _ (dutyStep_keepsQueues rho v d nd h)

omit [DecidableEq V] in
theorem Queues.keeps {v : V} {L L' : Local ep (pubOf E)} (h : Queues rho v L) (hk : Keeps L L') :
    Queues rho v L' := by
  obtain ⟨hO, hI⟩ := (queues_iff rho).mp h
  obtain ⟨-, h2, h3⟩ := keeps_iff.mp hk
  exact (queues_iff rho).mpr ⟨h3 hO, fun hs => h2.trans (hI hs)⟩

omit [DecidableEq V] in
/-- Duties that start with `.receive`, from a node whose output queue holds only AC messages. -/
theorem receive_queues (v : V) (t : Time) (ds : List (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (hO : OutAc nd.st) : Queues rho v (rho.runDuties v nd (.receive t :: ds)).1.st := by
  obtain ⟨h1, -, h3, -⟩ := dutyStep_queues rho v (.receive t) nd hO
  erw [Run.runDuties_cons]
  exact runDuties_queues rho v ds _ ((queues_iff rho).mpr ⟨h1, fun hs => h3 t rfl hs⟩)

/-- **The queues along the run.** -/
theorem runQueues (e : Nat) (v : V) : Queues rho v (rho.stateBefore e v).st := by
  induction e generalizing v with
  | zero =>
    refine (queues_iff rho).mpr ⟨outAc_iff.mpr fun c hc => ?_, fun _ => rfl⟩
    change c ∈ ([] : List (Candidate (pubOf E).n)) at hc; cases hc
  | succ e ih =>
    cases he : rho.events[e]? with
    | none =>
      have hl : rho.events.length ≤ e := List.getElem?_eq_none_iff.mp he
      have hs : rho.stateBefore (e + 1) = rho.stateBefore e := by
        simp only [Run.stateBefore, List.take_of_length_le hl,
          List.take_of_length_le (by omega : rho.events.length ≤ e + 1)]
      rw [hs]; exact ih v
    | some ev =>
      rw [Run.stateBefore_succ rho he]
      by_cases hv : v = ev.node
      · subst hv
        obtain ⟨hO, hI⟩ := (queues_iff rho).mp (ih ev.node)
        cases ev with
        | tick u t =>
          simp only [Event.node, Run.step, Function.update_self]
          have h₁ : Queues rho u ((Pr ep E).clock (rho.stateBefore e u).st t
              (mempool rho.inbox u t)) :=
            (queues_iff rho).mpr ⟨outAc_iff.mpr fun c hc => outAc_iff.mp hO c hc, hI⟩
          cases hw : E.awake u t
          · rw [Run.tick_of_asleep rho _ u t hw]; exact h₁
          · rw [Run.tick_of_awake rho _ u t hw]
            exact (runDuties_queues rho u _ ⟨_, _⟩ h₁).keeps rho (releaseAll_keeps rho _ _ _)
        | deliver u o t =>
          simp only [Event.node, Run.step, Function.update_self]
          rw [Run.deliver_eq]
          let nd₁ : Model.Node (Pr ep E) :=
            ⟨(Pr ep E).process (rho.stateBefore e u).st o (digests rho.hash o),
              (rho.stateBefore e u).seen ++ [o]⟩
          have hO₁ : OutAc nd₁.st := outAc_iff.mpr fun c hc => outAc_iff.mp hO c hc
          exact (receive_queues rho u t [.release] nd₁ hO₁).keeps rho (releaseAll_keeps rho _ _ _)
        | restart u t =>
          simp only [Event.node, Run.step, Function.update_self]
          refine (queues_iff rho).mpr ⟨outAc_iff.mpr fun c hc => ?_, fun _ => rfl⟩
          change c ∈ ([] : List (Candidate (pubOf E).n)) at hc; cases hc
      · rw [step_other rho (rho.stateBefore e) ev hv]
        exact ih v

/-- **The tick order before `attest`.** Every call of a node before its `attest` call at the
same time accepts or rejects the node's own proposal of that time's slot. -/
theorem fg_attest_order (hv : rho.ExecutionValid) (y : Fin (Fintype.card V)) (j : Nat)
    (src : NodeBlock (sp ep E hn).toParams (epbsAC (sp ep E hn)).Payload)
    (signed : Option (FG.Att (sp ep E hn).toParams.n))
    (hj : (runTrace rho hn).projFG.CallAt y j (.attest src signed)) (i : Nat)
    (ℓ : FGLabel (sp ep E hn).toParams (epbsAC (sp ep E hn)).Payload) (hij : i < j)
    (hi : (runTrace rho hn).projFG.CallAt y i ℓ)
    (ht : (runTrace rho hn).projFG.time i = (runTrace rho hn).projFG.time j) :
    ∃ B acc, ℓ = .block B acc ∧ B.proposer = y ∧
      (sp ep E hn).toParams.slotTime B.slot = (runTrace rho hn).projFG.time j := by
  obtain ⟨hny, hl⟩ := hj
  obtain ⟨hny', hl'⟩ := hi
  rcases hc : (cuts rho hn)[j]? with _ | c
  · simp [RunTrace.projFG, label_none hc] at hl
  rcases hc' : (cuts rho hn)[i]? with _ | c'
  · simp [RunTrace.projFG, label_none hc'] at hl'
  obtain ⟨he, hk, hjc, hℓ⟩ := cuts_inv rho hn hc
  obtain ⟨he', hk', hic, hℓ'⟩ := cuts_inv rho hn hc'
  obtain ⟨e, k, ℓj⟩ := c
  obtain ⟨e', k', ℓi⟩ := c'
  dsimp only at he hk hjc hℓ he' hk' hic hℓ'
  have hlj : ℓj = .attest src signed := by
    simp only [RunTrace.projFG, label_of hc, Option.bind_some, RunTrace.fgLabel] at hl
    exact Option.some.inj hl
  have hli : ℓi = ℓ := by
    simp only [RunTrace.projFG, label_of hc', Option.bind_some, RunTrace.fgLabel] at hl'
    exact Option.some.inj hl'
  subst hlj hli
  obtain ⟨ev, hev⟩ : ∃ ev, rho.events[e]? = some ev :=
    ⟨rho.events[e], List.getElem?_eq_getElem he⟩
  obtain ⟨ev', hev'⟩ : ∃ ev, rho.events[e']? = some ev :=
    ⟨rho.events[e'], List.getElem?_eq_getElem he'⟩
  have hnode : rho.ownKey ev.node = y := by
    rw [← evNode_of rho hn hev, ← node_of hc]; exact hny
  have hnode' : rho.ownKey ev'.node = y := by
    rw [← evNode_of rho hn hev', ← node_of hc']; exact hny'
  have hsame : ev'.node = ev.node := rho.key.symm.injective (hnode'.trans hnode.symm)
  have htime : (runTrace rho hn).projFG.time j = ev.time :=
    (time_of hc).trans (evTime_of hev)
  have htime' : (runTrace rho hn).projFG.time i = ev'.time :=
    (time_of hc').trans (evTime_of hev')
  rw [htime]
  rw [htime', htime] at ht
  have hee : e' ≤ e := cut_event_mono rho hn hij.le hc' hc
  -- the `attest` call is a call of a tick
  have hq : (calls rho hn e)[k]? = some (.attest src signed) := by
    rw [List.getElem?_eq_getElem hk, ← hℓ]
  have hq' : (calls rho hn e')[k']? = some ℓi := by
    rw [List.getElem?_eq_getElem hk', ← hℓ']
  have hmem : FGLabel.attest src signed ∈ calls rho hn e := List.mem_of_getElem? hq
  rw [calls_of rho hn hev] at hmem hq
  cases ev with
  | deliver u o t =>
    exfalso
    rw [eventCalls_deliver] at hmem
    exact noAttest_iff.mp (deliverCalls_noAttest rho hn _ u o t) src signed hmem
  | restart u t =>
    exfalso
    rw [eventCalls_restart] at hmem
    cases hmem
  | tick u t =>
    simp only [Event.node, Event.time] at hnode hsame htime ht ⊢
    obtain ⟨hO, hI⟩ := (queues_iff rho).mp (runQueues rho e u)
    obtain ⟨X, Z, W, hXZW, hX, hZ, hW⟩ := tickCalls_split rho hn (rho.stateBefore e u) u t hO
      (fun t' hs => hI hs)
    rw [eventCalls_tick, hXZW, List.append_assoc] at hq
    -- the position of the `attest` call is at least `X.length`
    have hkX : X.length ≤ k := by
      by_contra hlt
      push Not at hlt
      rw [List.getElem?_append_left hlt] at hq
      obtain ⟨B, acc, hB, -⟩ := (ownBlocks_iff hn).mp hX _ (List.mem_of_getElem? hq)
      cases hB
    have hkZ : k < X.length + Z.length := by
      by_contra hge
      push Not at hge
      rw [← List.append_assoc, List.getElem?_append_right (by simp; omega)] at hq
      exact noAttest_iff.mp hW src signed (List.mem_of_getElem? hq)
    rcases Nat.lt_or_eq_of_le hee with hlt | rfl
    · -- an earlier event of the node at the same time: a restart (no calls) or the same tick
      exfalso
      have hk2 := List.pairwise_iff_getElem.mp hv.sorted e' e he' he hlt
      rw [(List.getElem?_eq_some_iff.mp hev').2, (List.getElem?_eq_some_iff.mp hev).2] at hk2
      cases ev' with
      | deliver w o t' =>
        rcases hk2 with h | ⟨-, h⟩
        · simp only [Event.time] at h ht; exact absurd ht (ne_of_lt h)
        · simp [Event.phase] at h
      | restart w t' =>
        rw [calls_of rho hn hev', eventCalls_restart] at hq'
        simp at hq'
      | tick w t' =>
        change w = u at hsame
        change t' = t at ht
        subst hsame ht
        have := (List.Nodup.getElem_inj_iff hv.nodup (i := e') (j := e) (hi := he') (hj := he)).mp
          ((List.getElem?_eq_some_iff.mp hev').2.trans (List.getElem?_eq_some_iff.mp hev).2.symm)
        omega
    · -- the same tick: a call before the `attest` call is one of `X`
      have hk'X : k' < X.length := by omega
      rw [calls_of rho hn hev, eventCalls_tick, hXZW, List.append_assoc,
        List.getElem?_append_left hk'X] at hq'
      obtain ⟨B, acc, hB, hp, hs⟩ := (ownBlocks_iff hn).mp hX _ (List.mem_of_getElem? hq')
      subst hB
      exact ⟨B, acc, rfl, hp.trans hnode, hs⟩

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

end
