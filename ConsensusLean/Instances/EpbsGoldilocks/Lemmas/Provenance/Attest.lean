module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Held
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Tick
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # Where a released FG attestation comes from

Before every event, a node's output queue holds only AC messages, and its delivery queue is empty
when its `.receive` duty runs (`runQueues`). So the only duty that outputs an FG attestation is
`.attest`, which signs what `Store.attest` returns at a public time from the AC source; deliveries
run no `.attest` duty and gossip forwards only. Every FG attestation a node releases is therefore
released at one of its ticks, signed with its own key in the `.fg` role, and produced by the tick's
`.attest` duty (`released_fg_attest`). -/

namespace Consensus.EpbsGoldilocks.FGProjection

open Goldilocks Model Consensus.EpbsGoldilocks.Family

namespace Calls

variable {ep : EpbsParams} {p : Model.Public}

/-- At `L`, the FG update of the `.attest` duty signs `a`: at a public time, with an AC source,
`Store.attest` returns `a`. -/
def AttestsAt (L : Local ep p) (a : FG.Att p.n) : Prop :=
  (params L).toParams.IsPublic L.time ∧ ∃ B Λ, (Node.acToFG L.node L.time).2.2 = some B ∧
    (Node.acToFG L.node L.time).1.fg.attest (Node.acToFG L.node L.time).1.record L.key B =
      some (a, Λ)

theorem attestsAt_iff {L : Local ep p} {a : FG.Att p.n} : AttestsAt L a ↔
    (params L).toParams.IsPublic L.time ∧ ∃ B Λ, (Node.acToFG L.node L.time).2.2 = some B ∧
      (Node.acToFG L.node L.time).1.fg.attest (Node.acToFG L.node L.time).1.record L.key B =
        some (a, Λ) := Iff.rfl

/-- Only `.attest` outputs an FG attestation, and only one `Store.attest` signs. -/
theorem act_fg (L : Local ep p) (hL : OutAc L) {d : Duty} {m cs} (hc : (m, cs) ∈ (act L d).2)
    {a : FG.Att p.n} (hm : m = .data (.fg a)) : d = .attest ∧ AttestsAt L a := by
  by_cases hd : d = .attest
  · subst hd
    by_cases hp : (params L).toParams.IsPublic L.time
    · rw [act_attest_of_public L hp] at hc
      refine ⟨rfl, hp, ?_⟩
      rcases hr : Node.acToFG L.node L.time with ⟨st, c, _ | B⟩
      · simp only [hr] at hc; cases hc
      · rcases ha : st.fg.attest st.record L.key B with _ | ⟨a', Λ⟩
        · simp only [hr, ha] at hc; cases hc
        · simp only [hr, ha, List.mem_singleton, Prod.mk.injEq] at hc
          obtain ⟨rfl, -⟩ := hc
          cases hm
          exact ⟨B, Λ, rfl, ha⟩
    · rw [act_attest_of_not_public L hp] at hc; cases hc
  · exact absurd hm ((act_candidates L hL hd _ hc).1 a)

end Calls

namespace Calls

variable {V : Type} [Fintype V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E)

/-! ## The output queue along engine steps -/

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

/-! ## The released FG attestations of the engine steps -/

/-- An FG attestation released by a duty is a release of `.attest`, signed by the own key in the
`.fg` role, of what `Store.attest` signs at the duty's state. -/
theorem dutyStep_fg (v : V) (d : (Pr ep E).Duty) (nd : Model.Node (Pr ep E)) (hO : OutAc nd.st)
    {o : (Pr ep E).Object} (ho : o ∈ (rho.dutyStep v nd d).2) {a : FG.Att (pubOf E).n}
    (hm : o.msg = .data (.fg a)) :
    d = .attest ∧ rho.ownKey v ∈ rho.sel ((Pr ep E).role .attest) ∧
      o.auth = .signed (rho.ownKey v) .fg ∧ AttestsAt nd.st a := by
  rw [Run.dutyStep_eq] at ho
  split at ho
  · obtain ⟨m, cs, hc, hs, -, rfl⟩ := rho.mem_signedCandidate.mp (releaseAll_subset _ _ _ _ _ ho)
    obtain ⟨rfl, hA⟩ := act_fg nd.st hO hc hm
    have hm' : m = .data (.fg a) := hm
    subst hm'
    exact ⟨rfl, hs, rfl, hA⟩
  · cases ho

/-- An FG attestation released by duties `ds` is released by an `.attest` duty among them. -/
theorem runDuties_fg (v : V) (ds : List (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (hO : OutAc nd.st) {o : (Pr ep E).Object} (ho : o ∈ (rho.runDuties v nd ds).2)
    {a : FG.Att (pubOf E).n} (hm : o.msg = .data (.fg a)) :
    rho.ownKey v ∈ rho.sel ((Pr ep E).role .attest) ∧ o.auth = .signed (rho.ownKey v) .fg ∧
      ∃ pre post, ds = pre ++ .attest :: post ∧ AttestsAt (rho.runDuties v nd pre).1.st a := by
  induction ds generalizing nd with
  | nil => cases ho
  | cons d ds ih =>
    rw [Run.runDuties_cons] at ho
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨rfl, hs, ha, hA⟩ := dutyStep_fg rho v d nd hO ho hm
      exact ⟨hs, ha, [], ds, rfl, hA⟩
    · obtain ⟨hs, ha, pre, post, rfl, hA⟩ := ih _ (dutyStep_queues rho v d nd hO).1 ho
      refine ⟨hs, ha, d :: pre, post, rfl, ?_⟩
      rw [Run.runDuties_cons]
      exact hA

/-- Gossip forwards only. -/
theorem gossip_fg (k : Key (pubOf E)) (nd : Model.Node (Pr ep E)) (t : Time)
    {o : (Pr ep E).Object}
    (ho : o ∈ (releaseAll (Pr ep E) rho.hash k nd (gossipCandidates (Pr ep E) nd.st t)).2)
    (a : FG.Att (pubOf E).n) : o.msg ≠ .data (.fg a) := by
  intro hm
  obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp (releaseAll_subset _ _ _ _ _ ho)
  change mc ∈ (if nd.st.relay.isEmpty then [] else [(.data .forwarded, nd.st.relay)]) at hmc
  split at hmc
  · cases hmc
  · obtain rfl := List.mem_singleton.mp hmc
    cases hm

end Calls

namespace RunCuts

open Calls

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E)

/-! ## The queues along the run -/

/-- The queues of node `v`: AC messages to output, and nothing delivered if `.receive` runs. -/
def Queues (v : V) (L : Local ep (pubOf E)) : Prop :=
  OutAc L ∧ (rho.ownKey v ∈ rho.sel ((Pr ep E).role (.receive 0)) → L.inbox = [])

omit [DecidableEq V] in
theorem queues_iff {v : V} {L : Local ep (pubOf E)} : Queues rho v L ↔
    OutAc L ∧ (rho.ownKey v ∈ rho.sel ((Pr ep E).role (.receive 0)) → L.inbox = []) := Iff.rfl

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

/-! ## Released FG attestations -/

/-- **Where a released FG attestation comes from.** An FG attestation `a` that node `v` releases
at event `j` is released at `v`'s tick at `t`, signed by `v`'s own key in the `.fg` role: the
tick's `.attest` duty, run after the duties `pre` from the post-clock node, signed it. -/
theorem released_fg_attest {v : V} {j : Nat} {t : Time} (hs : rho.SendsAt v j t)
    {o : (Pr ep E).Object} (ho : o ∈ rho.releasesAt j) {a : FG.Att (pubOf E).n}
    (hm : o.msg = .data (.fg a)) :
    rho.events[j]? = some (.tick v t) ∧ o.auth = .signed (rho.ownKey v) .fg ∧
      E.awake v t = true ∧ rho.ownKey v ∈ rho.sel ((Pr ep E).role .attest) ∧
      ∃ pre post, (Pr ep E).duties t = pre ++ .attest :: post ∧
        AttestsAt (rho.runDuties v ⟨(Pr ep E).clock (rho.stateBefore j v).st t
          (mempool rho.inbox v t), (rho.stateBefore j v).seen⟩ pre).1.st a := by
  obtain ⟨hO, -⟩ := (queues_iff rho).mp (runQueues rho j v)
  rcases hs with h | ⟨p, h⟩
  · simp only [Run.releasesAt, h] at ho
    cases hw : E.awake v t
    · rw [Run.tick_of_asleep rho _ v t hw] at ho; cases ho
    rw [Run.tick_of_awake rho _ v t hw] at ho
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨hk, ha, hA⟩ := runDuties_fg rho v _ _
        (by exact outAc_iff.mpr fun c hc => outAc_iff.mp hO c hc) ho hm
      exact ⟨h, ha, rfl, hk, hA⟩
    · exact absurd hm (gossip_fg rho _ _ t ho a)
  · exfalso
    simp only [Run.releasesAt, h] at ho
    rw [Run.deliver_eq] at ho
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨-, -, pre, post, hds, -⟩ := runDuties_fg rho v _ _
        (by exact outAc_iff.mpr fun c hc => outAc_iff.mp hO c hc) ho hm
      have hmem : Duty.attest ∈ ([Duty.receive t, .release] : List Duty) :=
        (show ([Duty.receive t, .release] : List Duty) = pre ++ .attest :: post from hds) ▸
          List.mem_append_right _ List.mem_cons_self
      simp at hmem
    · exact gossip_fg rho _ _ t ho a hm

end RunCuts

end Consensus.EpbsGoldilocks.FGProjection

end
