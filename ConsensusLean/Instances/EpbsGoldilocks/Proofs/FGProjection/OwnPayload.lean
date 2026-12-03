module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.LocalRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # Own proposals carry attestations of the proposer's store

Before every event, each node `v` keeps `PayInv` for its own key and its current FG store (every
item part signed by `v` as proposer that it holds carries attestations of its store), and
everything `v` released earlier is `PayOk` for that store (`runPay`). A delivery keeps it by
`Unforgeable`: a part signed by `v`, delivered while `v` is honest (every event is), was released by
`v`. The store only grows. So every own block that a node accepts carries attestations of its store
at the acceptance (`fg_own_payload`). -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model Consensus.EpbsGoldilocks.Family Calls

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n)

/-- The FG attestations of node `v` before event `e`. -/
noncomputable def attsAt (e : Nat) (v : V) : List (FG.Att (pubOf E).n) :=
  (rho.stateBefore e v).st.node.fg.atts

theorem attsAt_eq (e : Nat) (v : V) : attsAt rho e v = (rho.stateBefore e v).st.node.fg.atts := by
  rfl

/-- The invariant before event `e`. -/
def RunPay (e : Nat) : Prop :=
  (∀ v, PayInv (rho.ownKey v) (attsAt rho e v) (rho.stateBefore e v).st) ∧
    ∀ j < e, ∀ v t, rho.SendsAt v j t → ∀ o ∈ rho.releasesAt j,
      PayOk (rho.ownKey v) (attsAt rho e v) o

include hn in
/-- The FG store of a node only grows from one event to the next. -/
theorem attsAt_succ (e : Nat) (v : V) : attsAt rho e v ⊆ attsAt rho (e + 1) v := by
  cases he : rho.events[e]? with
  | none =>
    have hl : rho.events.length ≤ e := List.getElem?_eq_none_iff.mp he
    have hs : rho.stateBefore (e + 1) = rho.stateBefore e := by
      simp only [Run.stateBefore, List.take_of_length_le hl,
        List.take_of_length_le (by omega : rho.events.length ≤ e + 1)]
    rw [attsAt_eq, attsAt_eq, hs]
    exact fun _ h => h
  | some ev =>
    rw [attsAt_eq, attsAt_eq, Run.stateBefore_succ rho he]
    by_cases hv : v = ev.node
    · subst hv
      cases ev with
      | restart u t =>
        intro x hx
        simp only [Event.node, Run.step]
        rw [Function.update_self]
        exact hx
      | _ => exact (event_fgChain rho hn (rho.stateBefore e) _).1.atts_mono
    · rw [step_other rho (rho.stateBefore e) ev hv]
      exact fun _ h => h

/-- Event `e` of node `ev.node` keeps the invariant. -/
theorem payStep_event (hv : rho.ExecutionValid) {e : Nat} {ev : Event V (Pr ep E).Object}
    (he : rho.events[e]? = some ev) (hI : RunPay rho e) :
    PayStep hn (rho.ownKey ev.node) (calls rho hn e) (rho.stateBefore e ev.node)
      (rho.stateBefore (e + 1) ev.node) (rho.releasesAt e) := by
  rw [calls_of rho hn he, Run.stateBefore_succ rho he]
  have hK : ∀ u, (rho.stateBefore e u).st.key = rho.ownKey u := key_stateBefore rho hn e
  cases ev with
  | tick u t =>
    simp only [Event.node, Run.step, Function.update_self]
    have hr : rho.releasesAt e = (rho.tick (rho.stateBefore e u) u t).2 := by
      simp only [Run.releasesAt, he]
    rw [hr, eventCalls_tick]
    exact payStep_tick rho hn _ u t (hI.1 u) (hK u)
  | deliver u o t =>
    simp only [Event.node, Run.step, Function.update_self]
    have hr : rho.releasesAt e = (rho.deliver (rho.stateBefore e u) u o t).2 := by
      simp only [Run.releasesAt, he]
    rw [hr, eventCalls_deliver]
    refine payStep_deliver rho hn _ u o t (hI.1 u) (hK u) (payOk_iff.mpr ?_)
    intro w hw i s hm ha a hai
    have hh : u ∉ rho.faultyAt t := hv.honest_only _ (List.mem_of_getElem? he)
    have hsig : rho.signerOf w = some u := by
      obtain ⟨au, m, cs⟩ := w
      simp only [Obj.auth] at ha
      subst ha
      change some (rho.key (rho.ownKey u)) = some u
      rw [Run.ownKey, Equiv.apply_symm_apply]
    obtain ⟨j, t', hj, hs, hw'⟩ := hv.unforgeable e u o t he w hw u hsig hh
    exact payOk_iff.mp (hI.2 j hj u t' hs w hw') w (Obj.Contains.refl w) i s hm ha a hai
  | restart u t =>
    simp only [Event.node, Run.step, Function.update_self]
    have hr : rho.releasesAt e = [] := by simp only [Run.releasesAt, he]
    rw [hr, eventCalls_restart]
    have h0 := hI.1 u
    refine PayStep.of_static hn (.nil _) (hK u) OwnCalls.nil ?_ (fun o ho => by cases ho)
    obtain ⟨h1, h2, -, -⟩ := payInv_iff.mp h0
    refine payInv_iff.mpr ⟨h1, h2, fun x hx => ?_, fun c hc => by cases hc⟩
    change x ∈ ([] : List (Wire.Object (pubOf E).n × List (Wire.Item (pubOf E).n × Nat))) ++ []
      at hx
    simp at hx

include hn in
/-- **The run invariant.** -/
theorem runPay (hv : rho.ExecutionValid) (e : Nat) : RunPay rho e := by
  induction e with
  | zero =>
    refine ⟨fun v => payInv_iff.mpr ⟨fun z hz => ?_, fun z hz => ?_, fun x hx => ?_,
      fun c hc => ?_⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · change z ∈ ([] : List (Wire.Object (pubOf E).n)) at hz; cases hz
    · change z ∈ ([] : List (Wire.Object (pubOf E).n)) at hz; cases hz
    · change x ∈ ([] : List (Wire.Object (pubOf E).n × List (Wire.Item (pubOf E).n × Nat))) ++ []
        at hx
      simp at hx
    · change c ∈ ([] : List (Candidate (pubOf E).n)) at hc; cases hc
  | succ e ih =>
    have hm := attsAt_succ rho hn e
    have hold : ∀ j < e, ∀ v t, rho.SendsAt v j t → ∀ o ∈ rho.releasesAt j,
        PayOk (rho.ownKey v) (attsAt rho (e + 1) v) o := fun j hj v t hs o ho =>
      (ih.2 j hj v t hs o ho).mono (hm v)
    cases he : rho.events[e]? with
    | none =>
      have hl : rho.events.length ≤ e := List.getElem?_eq_none_iff.mp he
      have hs : rho.stateBefore (e + 1) = rho.stateBefore e := by
        simp only [Run.stateBefore, List.take_of_length_le hl,
          List.take_of_length_le (by omega : rho.events.length ≤ e + 1)]
      refine ⟨fun v => ?_, fun j hj v t hsj => ?_⟩
      · have h1 := (ih.1 v).mono (hm v)
        rw [attsAt_eq, hs] at h1 ⊢
        exact h1
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hold j hj v t hsj
        · rcases hsj with h | ⟨o, h⟩ <;> rw [he] at h <;> cases h
    | some ev =>
      have hS := payStep_event rho hn hv he ih
      refine ⟨fun v => ?_, fun j hj v t hsj => ?_⟩
      · by_cases hv' : v = ev.node
        · subst hv'
          exact ((payStep_iff hn).mp hS).2.1
        · have h1 := (ih.1 v).mono (hm v)
          rw [attsAt_eq, Run.stateBefore_succ rho he, step_other rho (rho.stateBefore e) ev hv']
            at h1 ⊢
          exact h1
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hold j hj v t hsj
        · have hvn : v = ev.node := by
            rcases hsj with h | ⟨o, h⟩ <;> rw [he] at h <;> cases h <;> rfl
          subst hvn
          intro o ho
          exact ((payStep_iff hn).mp hS).2.2 o ho

/-- An event's calls accept own blocks only with payloads of the store at the acceptance. -/
theorem ownAt_calls (hv : rho.ExecutionValid) {e : Nat} {ev : Event V (Pr ep E).Object}
    (he : rho.events[e]? = some ev) :
    OwnAt (key' hn (rho.stateBefore e ev.node).st) (fgState hn (rho.stateBefore e ev.node).st)
      (calls rho hn e) :=
  ((payStep_iff hn).mp (payStep_event rho hn hv he (runPay rho hn hv e))).1

/-- **Own payloads.** Every own block a node accepts carries only attestations of its store before
the acceptance. -/
theorem fg_own_payload (hv : rho.ExecutionValid) (y : Fin (Fintype.card V)) (i : Nat)
    (B : NodeBlock (sp ep E hn).toParams (epbsAC (sp ep E hn)).Payload)
    (h : (runTrace rho hn).projFG.CallAt y i (.block B true)) (hp : B.proposer = y) :
    ∀ a ∈ B.fgPayload, a ∈ ((runTrace rho hn).projFG.store y i).atts := by
  obtain ⟨hnode, hl⟩ := h
  rcases hc : (cuts rho hn)[i]? with _ | c
  · simp [RunTrace.projFG, label_none hc] at hl
  obtain ⟨he, hj, hi, hℓ⟩ := cuts_inv rho hn hc
  obtain ⟨e, j, ℓ⟩ := c
  dsimp only at he hj hi hℓ
  subst hi
  have hl' : ℓ = .block B true := by
    simp only [RunTrace.projFG, label_of hc, Option.bind_some, RunTrace.fgLabel] at hl
    exact Option.some.inj hl
  obtain ⟨ev, hev⟩ : ∃ ev, rho.events[e]? = some ev :=
    ⟨rho.events[e], List.getElem?_eq_getElem he⟩
  have hy : rho.ownKey (evNode rho hn e) = y := by
    have : (runTrace rho hn).projFG.node (offs rho hn e + j) =
        rho.ownKey (evNode rho hn e) := node_of hc
    rw [← this]; exact hnode
  have hky : rho.key y = evNode rho hn e := by rw [← hy]; exact rho.key.apply_symm_apply _
  have hK : key' hn (rho.stateBefore e ev.node).st = y := by
    erw [key'_eq]; rw [key_stateBefore rho hn e, ← evNode_of rho hn hev, hy]
  have hown := ownAt_iff.mp (ownAt_calls rho hn hv hev) j hj B (hℓ.symm.trans hl')
    (hp.trans hK.symm)
  intro a ha
  have hst := state_within rho hn he (fun y => state_offs rho hn he.le y) hj.le y
  rw [ite_eq_left_of_eq_true _ _ (eq_true hky), evNode_of rho hn hev] at hst
  change a ∈ ((runTrace rho hn).projFG.state y (offs rho hn e + j)).1.atts
  rw [hst]
  exact hown a ha

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

end
