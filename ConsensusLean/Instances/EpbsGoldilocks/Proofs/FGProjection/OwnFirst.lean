module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.AttestOrder
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

public section

/-! # The own proposal is the first call of its time

An honest node releases its item of slot `s` only at its tick at `slotTime s`, and any item signed
by it as proposer of `s` that another node or itself holds is that release (`own_item_src`). At
that tick, the item is admitted by the proposal step, which is the tick's first FG call, and is
seen afterwards (`Calls.tickCalls_own`); `seen` only grows, so no later call of the node at that
time is a block call on its own beacon of slot `s` (`Calls.blocked_deliver`). Events of a node at
one time are a restart, its tick, then deliveries, so every earlier call of the node is at an
earlier time (`fg_own_first`). -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model Consensus.EpbsGoldilocks.Family Calls

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n)

/-- A node's `seen` only grows along the run. -/
theorem seen_stateBefore_mono (v : V) {a b : Nat} (h : a ≤ b) :
    (rho.stateBefore a v).st.seen ⊆ (rho.stateBefore b v).st.seen := by
  induction h with
  | refl => exact fun _ h => h
  | @step b _ ih =>
    refine fun w hw => ?_
    have hw' := ih hw
    cases he : rho.events[b]? with
    | none =>
      have hl : rho.events.length ≤ b := List.getElem?_eq_none_iff.mp he
      have hs : rho.stateBefore (b + 1) = rho.stateBefore b := by
        simp only [Run.stateBefore, List.take_of_length_le hl,
          List.take_of_length_le (by omega : rho.events.length ≤ b + 1)]
      rw [hs]; exact hw'
    | some ev =>
      rw [Run.stateBefore_succ rho he]
      by_cases hv : v = ev.node
      · subst hv
        cases ev with
        | tick u t =>
          simp only [Event.node, Run.step, Function.update_self]
          exact seen_tick rho _ u t hw'
        | deliver u o t =>
          simp only [Event.node, Run.step, Function.update_self]
          exact seen_deliver rho _ u o t hw'
        | restart u t =>
          simp only [Event.node, Run.step, Function.update_self]
          exact hw'
      · rw [step_other rho (rho.stateBefore b) ev hv]
        exact hw'

/-- **The own item.** An item signed by an honest node `u` as proposer of the slot of time `t`,
held by `u` before an event no later than `t`, is a release of `u`'s tick at `t`. -/
theorem own_item_src (hv : rho.ExecutionValid) {u : V} {t : Time} {e₀ : Nat}
    (he₀ : rho.events[e₀]? = some (.tick u t)) (hu : u ∉ rho.faultyAt t) {s : Nat}
    (hs : (clock ep (pubOf E) hn).toParams.slotTime s = t) {e : Nat}
    (hle : ∀ j < e, evTime rho j ≤ t) {w : Wire.Object (pubOf E).n} (hw : Src rho u e w)
    {i : Wire.Item (pubOf E).n} (hi : w.msg = .item i)
    (ha : w.auth = .signed (rho.ownKey u) (.proposer s)) : w ∈ rho.releasesAt e₀ := by
  have hsig : rho.signerOf w = some u := by
    obtain ⟨a, m, cs⟩ := w
    change a = _ at ha
    subst ha
    change some (rho.key (rho.ownKey u)) = some u
    rw [Run.ownKey, Equiv.apply_symm_apply]
  obtain ⟨j, τ, hsj, hrj⟩ : ∃ j τ, rho.SendsAt u j τ ∧ w ∈ rho.releasesAt j := by
    rcases (src_iff rho).mp hw with ⟨j, hj, O, τ, hd, hx⟩ | ⟨j, -, τ, hs', hr'⟩
    · have hτ : τ ≤ t := by
        have := hle j hj
        rwa [evTime_of hd] at this
      obtain ⟨j', t', -, hs', hr'⟩ := hv.unforgeable j _ O τ hd w hx u hsig
        (fun hf => hu (rho.faultyAt_mono hτ hf))
      exact ⟨j', t', hs', hr'⟩
    · exact ⟨j, τ, hs', hr'⟩
  let r : (epbsSystem ep V).Run := ⟨E, rho⟩
  obtain ⟨-, hτ, i', hi', hr'⟩ := released_proposer_item_tick (r := r) ⟨j, hsj, hrj⟩ hi ha
  have hτt : τ = t := hτ.trans hs
  rw [hτt] at hi'
  have := (List.Nodup.getElem_inj_iff hv.nodup (hi := (List.getElem?_eq_some_iff.mp hi').1)
    (hj := (List.getElem?_eq_some_iff.mp he₀).1)).mp
    ((List.getElem?_eq_some_iff.mp hi').2.trans (List.getElem?_eq_some_iff.mp he₀).2.symm)
  rw [← this]
  exact hr'

include hn in
/-- Every node's FG store holds its finalized tip. -/
theorem F_mem_stateBefore {e : Nat} (he : e ≤ rho.events.length) (v : V) :
    (rho.stateBefore e v).st.node.fg.F ∈ (rho.stateBefore e v).st.node.fg.tree := by
  have hr := fg_reachable rho hn (rho.ownKey v) (offs rho hn e)
  have hs := congrArg Prod.fst (state_offs rho hn he (rho.ownKey v))
  change ((runTrace rho hn).projFG.state (rho.ownKey v) (offs rho hn e)).1.Reachable _ at hr
  rw [hs] at hr
  have hk : rho.key (rho.ownKey v) = v := rho.key.apply_symm_apply v
  rw [hk] at hr
  exact (Store.cache_invariants _ _ _ _ hr).1

/-- The tick of an honest node at the time of one of its events. -/
theorem tick_index (hv : rho.ExecutionValid) {e : Nat} {ev : Event V (Pr ep E).Object}
    (he : rho.events[e]? = some ev) (hh : ev.node ∉ rho.faultyAt ev.time)
    (hc : ∀ u t, ev ≠ .restart u t) :
    ∃ e₀ ≤ e, rho.events[e₀]? = some (.tick ev.node ev.time) := by
  have hmem := List.mem_of_getElem? he
  have hti := hv.in_horizon ev hmem
  have haw : E.awake ev.node ev.time = true := by
    cases ev with
    | tick u t => exact hv.tick_awake u t hmem
    | deliver u o t => exact hv.deliver_awake u o t hmem
    | restart u t => exact absurd rfl (hc u t)
  obtain ⟨e₀, he₀l, he₀⟩ := List.mem_iff_getElem.mp
    (hv.tick_total ev.node ev.time hti.1 hti.2 hh haw)
  refine ⟨e₀, ?_, List.getElem?_eq_some_iff.mpr ⟨he₀l, he₀⟩⟩
  by_contra hlt
  push Not at hlt
  have hk := List.pairwise_iff_getElem.mp hv.sorted e e₀ (List.getElem?_eq_some_iff.mp he).1
    he₀l hlt
  rw [(List.getElem?_eq_some_iff.mp he).2, he₀] at hk
  cases ev with
  | tick u t =>
    have := (List.Nodup.getElem_inj_iff hv.nodup (hi := (List.getElem?_eq_some_iff.mp he).1)
      (hj := he₀l)).mp ((List.getElem?_eq_some_iff.mp he).2.trans he₀.symm)
    omega
  | deliver u o t =>
    rcases hk with h | ⟨-, h⟩
    · exact absurd h (lt_irrefl _)
    · simp [Event.phase] at h
  | restart u t => exact hc u t rfl

/-- **Own blocks are admitted first.** A block call of an honest node on its own beacon of the
slot of the call's time is the proposal step of its tick: the first call of the node at that
time. -/
theorem own_call_first (hv : rho.ExecutionValid) {e j : Nat} {ev : Event V (Pr ep E).Object}
    (he : rho.events[e]? = some ev) (hh : ev.node ∉ rho.faultyAt ev.time)
    (hj : j < (calls rho hn e).length) {B : NodeBlock (sp ep E hn).toParams (Header (pubOf E).n)}
    {acc : Bool} (hℓ : (calls rho hn e)[j] = .block B acc) (hp : B.proposer = rho.ownKey ev.node)
    (hs : (sp ep E hn).toParams.slotTime B.slot = ev.time) :
    j = 0 ∧ (∃ t, ev = .tick ev.node t) ∧
      ∀ a ∈ B.fgPayload, a ∈ (rho.stateBefore e ev.node).st.node.fg.atts := by
  have hq : (calls rho hn e)[j]? = some (.block B acc) := by
    rw [List.getElem?_eq_getElem hj, hℓ]
  have hm : FGLabel.block B acc ∈ calls rho hn e := List.mem_of_getElem? hq
  have hnr : ∀ u t, ev ≠ .restart u t := by
    rintro u t rfl
    rw [calls_of rho hn he, eventCalls_restart] at hm
    cases hm
  obtain ⟨e₀, he₀e, he₀⟩ := tick_index rho hv he hh hnr
  have hle : ∀ e', e' ≤ e → ∀ j < e' + 1, evTime rho j ≤ ev.time := fun e' he' j hj' => by
    have := evTime_mono rho hv (show j ≤ e by omega)
    rwa [evTime_of he] at this
  -- the tick
  have hO := ((queues_iff rho).mp (runQueues rho e₀ ev.node)).1
  have hF := F_mem_stateBefore rho hn (List.getElem?_eq_some_iff.mp he₀).1.le ev.node
  have hH : Held (Src rho ev.node (e₀ + 1)) (rho.stateBefore e₀ ev.node).st :=
    (held_stateBefore rho e₀ ev.node).mono fun w hw => Src.mono rho (Nat.le_succ e₀) hw
  have hrT : rho.releasesAt e₀ = (rho.tick (rho.stateBefore e₀ ev.node) ev.node ev.time).2 := by
    simp only [Run.releasesAt, he₀]
  obtain ⟨⟨X, W, hXW, hX, hW, hpX⟩, hB⟩ := tickCalls_own rho hn (y := rho.ownKey ev.node)
    (s := B.slot) (rho.stateBefore e₀ ev.node) ev.node ev.time hO hF hH
    (fun x hx => ((held_seen_stateBefore rho e₀ ev.node).2 x hx).mono fun w hw =>
      Src.mono rho (Nat.le_succ e₀) hw)
    (fun c hc => (src_iff rho).mpr (Or.inr ⟨e₀, Nat.lt_succ_self e₀, ev.time, Or.inl he₀,
      hrT ▸ hc⟩))
    (fun w hw i hi ha => hrT ▸ own_item_src rho hn hv he₀ hh hs (hle e₀ he₀e) hw hi ha)
  rcases Nat.lt_or_eq_of_le he₀e with hlt | rfl
  · -- a later event at the same time: a delivery, after the own item is seen
    exfalso
    have hseen₀ : (rho.tick (rho.stateBefore e₀ ev.node) ev.node ev.time).1.st.seen ⊆
        (rho.stateBefore e ev.node).st.seen := by
      have h1 := seen_stateBefore_mono rho ev.node (show e₀ + 1 ≤ e by omega)
      rw [Run.stateBefore_succ rho he₀] at h1
      simpa only [Run.step, Function.update_self] using h1
    cases ev with
    | restart u' t' => exact hnr u' t' rfl
    | tick u' t' =>
      have := (List.Nodup.getElem_inj_iff hv.nodup (hi := (List.getElem?_eq_some_iff.mp he₀).1)
        (hj := (List.getElem?_eq_some_iff.mp he).1)).mp
        ((List.getElem?_eq_some_iff.mp he₀).2.trans (List.getElem?_eq_some_iff.mp he).2.symm)
      omega
    | deliver u' o t' =>
      simp only [Event.node, Event.time] at *
      have hBe : Blocked (Src rho u' (e + 1)) (rho.ownKey u') B.slot (rho.stateBefore e u').st := by
        refine blocked_iff.mpr fun w hw i hi ha => hseen₀ ?_
        have hw₀ := own_item_src rho hn hv he₀ hh hs (hle e le_rfl) hw hi ha
        exact blocked_iff.mp hB w ((src_iff rho).mpr (Or.inr ⟨e₀, Nat.lt_succ_self e₀, t',
          Or.inl he₀, hw₀⟩)) i hi ha
      have hH' : Held (Src rho u' (e + 1)) (rho.stateBefore e u').st :=
        (held_stateBefore rho e u').mono fun w hw => Src.mono rho (Nat.le_succ e) hw
      have hrD : rho.releasesAt e = (rho.deliver (rho.stateBefore e u') u' o t').2 := by
        simp only [Run.releasesAt, he]
      obtain ⟨hno, -⟩ := blocked_deliver rho hn (rho.stateBefore e u') u' o t' hH'
        (fun x hx => ((held_seen_stateBefore rho e u').2 x hx).mono fun w hw =>
          Src.mono rho (Nat.le_succ e) hw) hBe
        (allParts_iff.mpr fun w hw => (src_iff rho).mpr
          (Or.inl ⟨e, Nat.lt_succ_self e, o, t', he, hw⟩))
        (fun c hc => (src_iff rho).mpr (Or.inr ⟨e, Nat.lt_succ_self e, t', Or.inr ⟨o, he⟩,
          hrD ▸ hc⟩))
      rw [calls_of rho hn he, eventCalls_deliver] at hm
      exact noOwn_iff.mp hno B acc hm ⟨hp, rfl⟩
  · -- the tick itself
    rw [calls_of rho hn he₀, eventCalls_tick, hXW] at hq
    have hjX : j < X.length := by
      by_contra hjX
      push Not at hjX
      rw [List.getElem?_append_right hjX] at hq
      exact noOwn_iff.mp hW B acc (List.mem_of_getElem? hq) ⟨hp, rfl⟩
    rw [List.getElem?_append_left hjX] at hq
    exact ⟨by omega,
      ⟨ev.time, (List.getElem?_eq_some_iff.mp he).2.symm.trans
        (List.getElem?_eq_some_iff.mp he₀).2⟩,
      hpX B acc (List.mem_of_getElem? hq)⟩

/-- **Own first.** A node honest at the acceptance of its own proposal at the proposal's slot time
makes no earlier call at that time. -/
theorem fg_own_first (hv : rho.ExecutionValid) (y : Fin (Fintype.card V)) (i : Nat)
    (B : NodeBlock (sp ep E hn).toParams (epbsAC (sp ep E hn)).Payload)
    (hy : y ∈ honestAt rho ((runTrace rho hn).projFG.time i))
    (h : (runTrace rho hn).projFG.CallAt y i (.block B true)) (hp : B.proposer = y)
    (hs : (sp ep E hn).toParams.slotTime B.slot = (runTrace rho hn).projFG.time i) :
    ∀ k < i, ∀ ℓ, (runTrace rho hn).projFG.CallAt y k ℓ →
      (runTrace rho hn).projFG.time k < (runTrace rho hn).projFG.time i := by
  intro k hki ℓ hk
  obtain ⟨hny, hl⟩ := h
  obtain ⟨hny', hl'⟩ := hk
  rcases hc : (cuts rho hn)[i]? with _ | c
  · simp [RunTrace.projFG, label_none hc] at hl
  rcases hc' : (cuts rho hn)[k]? with _ | c'
  · simp [RunTrace.projFG, label_none hc'] at hl'
  obtain ⟨he, hj, hic, hℓ⟩ := cuts_inv rho hn hc
  obtain ⟨he', hj', hkc, -⟩ := cuts_inv rho hn hc'
  obtain ⟨e, j, ℓi⟩ := c
  obtain ⟨e', j', ℓk⟩ := c'
  dsimp only at he hj hic hℓ he' hj' hkc
  have hli : ℓi = .block B true := by
    simp only [RunTrace.projFG, label_of hc, Option.bind_some, RunTrace.fgLabel] at hl
    exact Option.some.inj hl
  subst hli
  obtain ⟨ev, hev⟩ : ∃ ev, rho.events[e]? = some ev :=
    ⟨rho.events[e], List.getElem?_eq_getElem he⟩
  obtain ⟨ev', hev'⟩ : ∃ ev, rho.events[e']? = some ev :=
    ⟨rho.events[e'], List.getElem?_eq_getElem he'⟩
  have hnode : rho.ownKey ev.node = y := by
    rw [← evNode_of rho hn hev, ← node_of hc]; exact hny
  have hnode' : rho.ownKey ev'.node = y := by
    rw [← evNode_of rho hn hev', ← node_of hc']; exact hny'
  have hsame : ev'.node = ev.node := rho.key.symm.injective (hnode'.trans hnode.symm)
  have htime : (runTrace rho hn).projFG.time i = ev.time := (time_of hc).trans (evTime_of hev)
  have htime' : (runTrace rho hn).projFG.time k = ev'.time := (time_of hc').trans (evTime_of hev')
  rw [htime, htime']
  rw [htime] at hy hs
  have hh : ev.node ∉ rho.faultyAt ev.time := by
    have := (mem_honestAt rho).mp hy
    rwa [← hnode, show rho.key (rho.ownKey ev.node) = ev.node from
      rho.key.apply_symm_apply _] at this
  obtain ⟨hj0, ⟨t₀, hevt⟩, -⟩ := own_call_first rho hn hv hev hh hj hℓ.symm (hp.trans hnode.symm) hs
  have hee : e' ≤ e := cut_event_mono rho hn hki.le hc' hc
  have hle : ev'.time ≤ ev.time := by
    have := evTime_mono rho hv hee
    rwa [evTime_of hev, evTime_of hev'] at this
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  exfalso
  rcases Nat.lt_or_eq_of_le hee with hlt | rfl
  · have hk2 := List.pairwise_iff_getElem.mp hv.sorted e' e he' he hlt
    rw [(List.getElem?_eq_some_iff.mp hev').2, (List.getElem?_eq_some_iff.mp hev).2] at hk2
    rw [hevt] at hk2 hsame heq
    cases ev' with
    | deliver w o t' =>
      rcases hk2 with h | ⟨-, h⟩
      · exact absurd heq (ne_of_lt h)
      · simp [Event.phase] at h
    | restart w t' =>
      rw [calls_of rho hn hev', eventCalls_restart] at hj'
      simp at hj'
    | tick w t' =>
      change w = ev.node at hsame
      change t' = (Event.tick ev.node t₀).time at heq
      have h1 : rho.events[e'] = rho.events[e] := by
        rw [(List.getElem?_eq_some_iff.mp hev').2, (List.getElem?_eq_some_iff.mp hev).2, hevt,
          hsame, heq]
        rfl
      have := (List.Nodup.getElem_inj_iff hv.nodup (hi := he') (hj := he)).mp h1
      omega
  · omega

/-- **Own payloads.** An own block that a node honest then accepts at its slot time carries only
attestations of the node's store before the acceptance. -/
theorem fg_own_payload (hv : rho.ExecutionValid) (y : Fin (Fintype.card V)) (i : Nat)
    (B : NodeBlock (sp ep E hn).toParams (epbsAC (sp ep E hn)).Payload)
    (hy : y ∈ honestAt rho ((runTrace rho hn).projFG.time i))
    (h : (runTrace rho hn).projFG.CallAt y i (.block B true)) (hp : B.proposer = y)
    (hs : (sp ep E hn).toParams.slotTime B.slot = (runTrace rho hn).projFG.time i) :
    ∀ a ∈ B.fgPayload, a ∈ ((runTrace rho hn).projFG.store y i).atts := by
  obtain ⟨hny, hl⟩ := h
  rcases hc : (cuts rho hn)[i]? with _ | c
  · simp [RunTrace.projFG, label_none hc] at hl
  obtain ⟨he, hj, hic, hℓ⟩ := cuts_inv rho hn hc
  obtain ⟨e, j, ℓi⟩ := c
  dsimp only at he hj hic hℓ
  have hli : ℓi = .block B true := by
    simp only [RunTrace.projFG, label_of hc, Option.bind_some, RunTrace.fgLabel] at hl
    exact Option.some.inj hl
  subst hli hic
  obtain ⟨ev, hev⟩ : ∃ ev, rho.events[e]? = some ev :=
    ⟨rho.events[e], List.getElem?_eq_getElem he⟩
  have hnode : rho.ownKey ev.node = y := by
    rw [← evNode_of rho hn hev, ← node_of hc]; exact hny
  have hky : rho.key y = ev.node := by rw [← hnode]; exact rho.key.apply_symm_apply _
  have htime : (runTrace rho hn).projFG.time (offs rho hn e + j) = ev.time :=
    (time_of hc).trans (evTime_of hev)
  rw [htime] at hy hs
  have hh : ev.node ∉ rho.faultyAt ev.time := by
    have := (mem_honestAt rho).mp hy
    rwa [hky] at this
  obtain ⟨rfl, -, hpay⟩ := own_call_first rho hn hv hev hh hj hℓ.symm (hp.trans hnode.symm) hs
  intro a ha
  have hst := state_offs rho hn he.le y
  change a ∈ ((runTrace rho hn).projFG.state y (offs rho hn e + 0)).1.atts
  rw [Nat.add_zero, hst, hky]
  exact hpay a ha

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

end
