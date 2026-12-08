module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PoolTrace
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.CallSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TallySlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgAdmit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OffersBacked
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadEntries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RestartSince
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith

/-! # A timely message call serves its message

`ServedBy` from a message call (or emission) of `m` by the reader `y` at an event `k` before the
reading call `j`, timely against the deadline at `k`. Envelopes and bids are held after the call
and persist; HEAD and PTC ballots processed in their receipt window still count after the call,
stamped at it (pooled, or capped by two other ballots of the seat), and a call after the window
is after the send. A reading call that consumes a ballot is joined, so its last restart is at
most the start of the ballot's slot, which is at most the processing call: no restart lies
between them, and the ballot pools carry the count to the reading call. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams)

namespace AC

variable {sp : ACParams}

/-- A HEAD ballot newly pooled by its receipt is in its receipt window. -/
theorem receive_head_window {A : State sp.n} {t : Time} {v : HeadVote sp.n}
    (hn : ¬ ∃ u, (v, u) ∈ A.heads) (hh : ∃ u, (v, u) ∈ (receive sp A t (.head v)).heads) :
    sp.slot t ≤ v.slot + 1 := by
  classical
  obtain ⟨u, hu⟩ := hh
  simp only [receive, Pool.receive] at hu
  split_ifs at hu with hc
  · exact hc.2.2.1
  · exact absurd ⟨u, hu⟩ hn

/-- A PTC ballot newly pooled by its receipt is in its receipt window. -/
theorem receive_ptc_window {A : State sp.n} {t : Time} {v : PtcVote sp.n}
    (hn : ¬ ∃ u, (v, u) ∈ A.ptc) (hh : ∃ u, (v, u) ∈ (receive sp A t (.ptc v)).ptc) :
    sp.slot t ≤ v.slot + 1 := by
  classical
  obtain ⟨u, hu⟩ := hh
  simp only [receive, Pool.receive] at hu
  split_ifs at hu with hc
  · exact hc.2.2.1
  · exact absurd ⟨u, hu⟩ hn

/-- **A HEAD ballot an AC call newly holds is in the call's window**: received in its window or
emitted at its own slot. -/
theorem step_newHeld_head_window (self : Fin sp.n) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) {v : HeadVote sp.n}
    (hn : ¬ (epbsAC sp).holdsMsg A (.head v))
    (hh : (epbsAC sp).holdsMsg ((epbsAC sp).step self A Ψ t c).1 (.head v)) :
    sp.slot t ≤ v.slot + 1 := by
  classical
  have emit : ∀ em ∈ ((epbsAC sp).step self A Ψ t c).2, em.msg = .head v →
      sp.slot t ≤ v.slot + 1 := fun em hem hm => by
    have := ((headStep_step A Ψ t self c hc).2 em hem v hm).1
    omega
  rcases step_newHeld sp self A Ψ t c _ (fun _ h => by cases h) hn hh with rfl | ⟨em, hem, hm⟩
  · change (epbsAC sp).holdsMsg (tryHead sp (optimistic sp (receive sp (eraseState A) t (.head v))
      (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1 (.head v) at hh
    by_cases hr : (epbsAC sp).holdsMsg (receive sp (eraseState A) t (.head v)) (.head v)
    · exact receive_head_window hn hr
    · obtain ⟨em, hem, hm⟩ := tryHead_newHeld sp _ _ t self _ (fun _ h => by cases h)
        (fun h => hr ((holdsMsg_samePools sp (samePools_optimistic sp _ _ t) _).mp h)) hh
      exact emit em hem hm
  · exact emit em hem hm

/-- **A PTC ballot an AC call newly holds is in the call's window.** -/
theorem step_newHeld_ptc_window (self : Fin sp.n) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) {v : PtcVote sp.n}
    (hn : ¬ (epbsAC sp).holdsMsg A (.ptc v))
    (hh : (epbsAC sp).holdsMsg ((epbsAC sp).step self A Ψ t c).1 (.ptc v)) :
    sp.slot t ≤ v.slot + 1 := by
  classical
  have emit : ∀ em ∈ ((epbsAC sp).step self A Ψ t c).2, em.msg = .ptc v →
      sp.slot t ≤ v.slot + 1 := fun em hem hm => by
    have := step_ptc_emit_slot A Ψ t self c em hem v hm
    omega
  rcases step_newHeld sp self A Ψ t c _ (fun _ h => by cases h) hn hh with rfl | ⟨em, hem, hm⟩
  · change (epbsAC sp).holdsMsg (tryHead sp (optimistic sp (receive sp (eraseState A) t (.ptc v))
      (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1 (.ptc v) at hh
    by_cases hr : (epbsAC sp).holdsMsg (receive sp (eraseState A) t (.ptc v)) (.ptc v)
    · exact receive_ptc_window hn hr
    · obtain ⟨em, hem, hm⟩ := tryHead_newHeld sp _ _ t self _ (fun _ h => by cases h)
        (fun h => hr ((holdsMsg_samePools sp (samePools_optimistic sp _ _ t) _).mp h)) hh
      exact emit em hem hm
  · exact emit em hem hm

/-- A bid message call holds the bid. -/
theorem bid_mem_step (self : Fin sp.n) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (b : Bid sp.n) : b ∈ ((epbsAC sp).step self A Ψ t (.message (.bid b))).1.offers := by
  classical
  change b ∈ (tryHead sp (optimistic sp (receive sp (eraseState A) t (.bid b))
    (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1.offers
  rw [(offers_tryHead ..).1, (offers_optimistic ..).1]
  simp only [receive]
  split
  · assumption
  · exact List.mem_append_right _ (List.mem_singleton_self b)

/-- A HEAD ballot counted with stamps at most `T` is retained before any `d > T`. -/
private theorem retained_of_headIn {n : Nat} {A : State n} {v : HeadVote n} {T d : Time}
    (h : HeadIn v T A) (hT : T < d) : RetainedBefore A (.head v) d := by
  classical
  change Pool.counts (A.heads.filter fun e => e.2 < d) v
  have mem : ∀ w u, (w, u) ∈ A.heads → u ≤ T →
      w ∈ (A.heads.filter fun e => e.2 < d).map Prod.fst := fun w u hw hu =>
    List.mem_map.mpr ⟨(w, u), List.mem_filter.mpr ⟨hw, by simp; linarith⟩, rfl⟩
  rcases headIn_iff.mp h with ⟨u, hu, hm⟩ |
    ⟨v₁, v₂, h1, -, -, h4, h5, h6, h7, ⟨u₁, hu₁, hm₁⟩, u₂, hu₂, hm₂⟩
  · exact Or.inl (mem v u hm hu)
  · exact Or.inr ⟨v₁, mem v₁ u₁ hm₁ hu₁, v₂, mem v₂ u₂ hm₂ hu₂, h1, h6, h7, h4, h5⟩

/-- A count in a pool whose stamps are all before `d` is a count among its entries before `d`. -/
private theorem counts_filter_of_lt {n : Nat} {α : Type} {P : Pool n α} {v : Ballot n α} {d : Time}
    (h : Pool.counts P v) (hs : ∀ x ∈ P, x.2 < d) :
    Pool.counts (P.filter fun e => e.2 < d) v := by
  rw [List.filter_eq_self.mpr (fun x hx => by simpa using hs x hx)]
  exact h

/-- Counts among the entries before `d` carry to a larger pool. -/
private theorem counts_filter_mono {n : Nat} {α : Type} {P Q : Pool n α} {v : Ballot n α} {d : Time}
    (h : Pool.counts (P.filter fun e => e.2 < d) v) (hs : ∀ x ∈ P, x ∈ Q) :
    Pool.counts (Q.filter fun e => e.2 < d) v :=
  counts_mono h fun x hx => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨hs x h1, h2⟩

end AC

open Family

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A non-restart AC entry of `y` at event `k` comes from a tick or delivery of `y`. -/
private theorem sends_of_nonrestart {y : V} {k : Nat}
    {e : LogEntry (params (Reads.atCut r y k))} (he : e ∈ eventLog r y k)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y k)))} (hc : e.cut = .ac ℓ)
    (hres : ℓ.call ≠ .restart) : Sends r y k := by
  cases hev : r.2.events[k]? with
  | none => simp [eventLog, hev] at he
  | some ev =>
    cases ev with
    | tick w t =>
      by_cases h : y = w
      · subst h; exact sends_iff.mpr ⟨t, Or.inl hev⟩
      · simp [eventLog, hev, h] at he
    | deliver w o t =>
      by_cases h : y = w
      · subst h; exact sends_iff.mpr ⟨t, Or.inr ⟨o, hev⟩⟩
      · simp [eventLog, hev, h] at he
    | restart w t =>
      by_cases h : y = w
      · subst h
        unfold eventLog at he
        simp only [hev, ite_true, CallLog.restartLog, CallLog.entries, Goldilocks.Node.restart,
          List.map_cons, List.map_nil, List.mem_singleton] at he
        subst he
        cases hc
        exact absurd rfl hres
      · simp [eventLog, hev, h] at he

/-- **Before every entry of a tick or delivery, the ballot pools are duplicate-free and stamped
at most at the event time.** -/
private theorem entry_pools_ok (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    (hs : Sends r y k) : ∀ e ∈ eventLog r y k,
      (e.acPre.heads.map Prod.fst).Nodup ∧ (∀ x ∈ e.acPre.heads, x.2 ≤ evtTime r k) ∧
        (e.acPre.ptc.map Prod.fst).Nodup ∧ ∀ x ∈ e.acPre.ptc, x.2 ≤ evtTime r k := by
  obtain ⟨t, hev⟩ := sends_iff.mp hs
  have hkl : k < r.2.events.length := by
    rcases hev with h | ⟨o, h⟩ <;> exact (List.getElem?_eq_some_iff.mp h).1
  have hkt : evtTime r k = t := by rcases hev with h | ⟨o, h⟩ <;> exact evtTime_of h
  have ht0 : 0 ≤ t := hkt ▸ evtTime_nonneg hv k
  have hF := HeadFrame.event (r := r) y ht0 hev
  obtain ⟨hnd, -, hst⟩ := poolInv_iff.mp (poolInv hv y k)
  obtain ⟨hpnd, -, hpst⟩ := ptcInv_iff.mp (ptcInv hv y k)
  refine pools_forward (r := r) y k
    (Q := fun H P _ => (H.map Prod.fst).Nodup ∧ (∀ x ∈ H, x.2 ≤ evtTime r k) ∧
      (P.map Prod.fst).Nodup ∧ ∀ x ∈ P, x.2 ≤ evtTime r k)
      ⟨AC.headsNodup_iff.mp hnd, fun x hx => ?_, AC.ptcNodup_iff.mp hpnd,
      fun x hx => ?_⟩ ?_
  · obtain ⟨e, he, -, hx⟩ := hst x hx
    exact hx.trans (evtTime_le_evtTime hv he.le hkl)
  · obtain ⟨e, he, -, hx⟩ := hpst x hx
    exact hx.trans (evtTime_le_evtTime hv he.le hkl)
  · intro e he ⟨h1, h2, h3, h4⟩
    cases hc : e.cut with
    | fg f =>
      obtain ⟨e1, e2, -⟩ := entry_fg_pools y he hc
      rw [e1, e2]
      exact ⟨h1, h2, h3, h4⟩
    | ac ℓ =>
      obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
      have hres := hF.nores e he ℓ hc
      have hH := AC.headStep_iff.mp (AC.headStep_step e.acPre ℓ.frame (evtTime r k) self ℓ.call
        hres).1
      have hP := AC.ptc_step e.acPre ℓ.frame (evtTime r k) self ℓ.call hres
      have hPn := (AC.ptc_step_inv e.acPre ℓ.frame (evtTime r k) self ℓ.call hres).1
      rw [hstep] at hH hP hPn
      refine ⟨AC.headsNodup_iff.mp (hH.2.2 (AC.headsNodup_iff.mpr h1)), fun x hx => ?_,
        AC.ptcNodup_iff.mp (hPn (AC.ptcNodup_iff.mpr h3)), fun x hx => ?_⟩
      · rcases hH.2.1 x hx with hx | ⟨hx, -⟩
        · exact h2 x hx
        · exact hx.le
      · by_cases hn : x ∈ e.acPre.ptc
        · exact h4 x hn
        · exact (hP.2 x hx hn).1.le

/-- Facts of the step of a logged AC entry: its new tallies are of the previous slot or later, its
PTC emissions of the current slot, and a restart adds neither. -/
private theorem use_step_facts (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {e : LogEntry (params (Reads.atCut r y j))} (he : e ∈ eventLog r y j)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ) :
    (∀ q ∈ e.acPost.tallies.take (e.acPost.tallies.length - e.acPre.tallies.length),
      (params (Reads.atCut r y j)).slot (evtTime r j) ≤ q.slot + 1) ∧
    (∀ em ∈ ℓ.emits, ∀ w, em.msg = .ptc w →
      w.slot = (params (Reads.atCut r y j)).slot (evtTime r j)) ∧
    (ℓ.call = .restart → e.acPost.tallies = e.acPre.tallies ∧ ℓ.emits = []) := by
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
  obtain ⟨qs, hqs, hq⟩ := AC.tallyExt_iff.mp
    (AC.step_tally_slot e.acPre ℓ.frame (evtTime r j) self ℓ.call)
  have he2 := AC.step_ptc_emit_slot e.acPre ℓ.frame (evtTime r j) self ℓ.call
  rw [hstep] at hqs he2
  refine ⟨fun q hq' => ?_, he2, fun hr => ?_⟩
  · rw [hqs, List.length_append, Nat.add_sub_cancel, List.take_left'] at hq'
    · exact hq q hq'
    · rfl
  · rw [hr] at hstep
    have h1 := congrArg (fun z => z.1.tallies) hstep
    have h2 := congrArg (fun z => z.2) hstep
    exact ⟨h1.symm, h2.symm⟩

/-- **No restart between a ballot's processing and a joined reading call of its slot.** The
reading call's restart time is the stored one at its cut, at least every earlier restart; joined,
it is at most the start of the slot before the reading call's, at most the ballot's slot start,
at most the processing time; a restart at that very time precedes the processing event. -/
private theorem no_restart_between (hv : (epbsSystem ep V).Valid r) {y : V} {k j : Nat}
    (hsk : Sends r y k) {use : LogEntry (params (Reads.atCut r y j))}
    (huse : use ∈ eventLog r y j) (hsj : Sends r y j)
    (hjoin : AC.joined (params (Reads.atCut r y j)) use.acPre (evtTime r j)) {s : Nat}
    (hs_j : (params (Reads.atCut r y j)).slot (evtTime r j) ≤ s + 1)
    (hs_k : s ≤ (params (Reads.atCut r y k)).slot (evtTime r k)) :
    ∀ n, k + 1 ≤ n → n < j → ∀ u, r.2.events[n]? ≠ some (.restart y u) := by
  intro n h1 h2 u hn
  obtain ⟨tj, hevj⟩ := sends_iff.mp hsj
  have hjl : j < r.2.events.length := by
    rcases hevj with h | ⟨o, h⟩ <;> exact (List.getElem?_eq_some_iff.mp h).1
  have htj : evtTime r j = tj := by rcases hevj with h | ⟨o, h⟩ <;> exact evtTime_of h
  have hF := HeadFrame.event (r := r) y (htj ▸ evtTime_nonneg hv j) hevj
  have hRT := le_restartTime_atCut hv y j n h2 u hn
  have hEq : use.acPre.restartTime = (Reads.atCut r y j).node.ac.restartTime := by
    refine pools_forward (r := r) y j
      (Q := fun _ _ rt => rt = (Reads.atCut r y j).node.ac.restartTime) rfl ?_ use huse
    intro e he h
    cases hc : e.cut with
    | fg f => exact (entry_fg_pools y he hc).2.2.trans h
    | ac ℓ =>
      obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
      have := (AC.tallies_step e.acPre ℓ.frame (evtTime r j) self ℓ.call (hF.nores e he ℓ hc)).1
      rw [hstep] at this
      exact this.trans h
  have hjoin' : (u : WithBot Time) ≤ (((params (Reads.atCut r y j)).ts
      (((params (Reads.atCut r y j)).slot (evtTime r j) : Int) - 1) : Time) : WithBot Time) :=
    hRT.trans (hEq ▸ hjoin)
  have hu1 := WithBot.coe_le_coe.mp hjoin'
  have hk0 := evtTime_nonneg hv k
  have hts1 : (params (Reads.atCut r y j)).ts
      (((params (Reads.atCut r y j)).slot (evtTime r j) : Int) - 1) ≤
      (params (Reads.atCut r y j)).ts (s : Int) :=
    (ProtocolBlocks.ts_le_iff _).mpr (by omega)
  have hts2 : (params (Reads.atCut r y k)).ts (s : Int) ≤ evtTime r k :=
    (ProtocolBlocks.ts_le_iff_le_slot _ hk0 _).mpr (by exact_mod_cast hs_k)
  have hnl : n < r.2.events.length := (List.getElem?_eq_some_iff.mp hn).1
  have hnu : evtTime r n = u := evtTime_of hn
  have hkn := evtTime_le_evtTime hv (show k ≤ n by omega) hnl
  have hku : evtTime r k = u := by
    have : u ≤ evtTime r k := hu1.trans (hts1.trans hts2)
    linarith
  obtain ⟨tk, hevk⟩ := sends_iff.mp hsk
  have hkl : k < r.2.events.length := by
    rcases hevk with h | ⟨o, h⟩ <;> exact (List.getElem?_eq_some_iff.mp h).1
  have hkey := List.pairwise_iff_getElem.mp hv.sorted k n hkl hnl (by omega)
  rw [(List.getElem?_eq_some_iff.mp hn).2] at hkey
  rcases hevk with h | ⟨o, h⟩ <;> rw [(List.getElem?_eq_some_iff.mp h).2] at hkey <;>
    have htk : evtTime r k = tk := evtTime_of h <;>
    rcases hkey with hlt | ⟨-, hph⟩
  · simp only [Model.Event.time] at hlt; linarith
  · simp [Model.Event.phase] at hph
  · simp only [Model.Event.time] at hlt; linarith
  · simp [Model.Event.phase] at hph

/-- An emitting or message-calling AC entry is no restart. -/
private theorem nonrestart_of_call (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    {e : LogEntry (params (Reads.atCut r y k))} (he : e ∈ eventLog r y k)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y k)))} (hc : e.cut = .ac ℓ)
    {m : Message (Fintype.card V)} (hcase : ℓ.call = .message m ∨ ∃ em ∈ ℓ.emits, em.msg = m) :
    ℓ.call ≠ .restart := by
  intro h
  rcases hcase with hm | ⟨em, hem, -⟩
  · rw [h] at hm; cases hm
  · obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
    rw [h] at hstep
    have h2 := congrArg (fun z => z.2) hstep
    change [] = ℓ.emits at h2
    rw [← h2] at hem
    cases hem

/-- The slot window at the sender: an honest send or admission of a HEAD ballot is at most one
slot after the ballot's. -/
private theorem sender_head_window (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat}
    {v : HeadVote (Fintype.card V)} (hsa : SendOrAdmitAt r x i (.head v)) :
    (params (Reads.atCut r x i)).slot (evtTime r i) ≤ v.slot + 1 := by
  obtain ⟨-, -, e, he, ℓ, hc, hcase⟩ := hsa
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
  rcases hcase with ⟨em, hem, hm⟩ | ⟨hres, hn, hh⟩
  · have hres := nonrestart_of_call hv he hc (Or.inr ⟨em, hem, hm⟩)
    have h : v.slot = (params (Reads.atCut r x i)).slot (evtTime r i) :=
      ((AC.headStep_step e.acPre ℓ.frame (evtTime r i) self ℓ.call hres).2 em
        (by rw [hstep]; exact hem) v hm).1
    omega
  · exact AC.step_newHeld_head_window self e.acPre ℓ.frame (evtTime r i) ℓ.call hres hn
      (by rw [hstep]; exact hh)

/-- The slot window at the sender, for a PTC ballot. -/
private theorem sender_ptc_window (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat}
    {v : PtcVote (Fintype.card V)} (hsa : SendOrAdmitAt r x i (.ptc v)) :
    (params (Reads.atCut r x i)).slot (evtTime r i) ≤ v.slot + 1 := by
  obtain ⟨-, -, e, he, ℓ, hc, hcase⟩ := hsa
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hc
  rcases hcase with ⟨em, hem, hm⟩ | ⟨-, hn, hh⟩
  · have h : v.slot = (params (Reads.atCut r x i)).slot (evtTime r i) :=
      AC.step_ptc_emit_slot e.acPre ℓ.frame (evtTime r i) self ℓ.call em
        (by rw [hstep]; exact hem) v hm
    omega
  · exact AC.step_newHeld_ptc_window self e.acPre ℓ.frame (evtTime r i) ℓ.call hn
      (by rw [hstep]; exact hh)

/-- A later slot is at a later time. -/
private theorem lt_of_slot_lt {L : Local ep (Model.pubOf r.1)} {a b : Time}
    (h : (params L).slot a < (params L).slot b) : a < b := by
  by_contra hn
  have := clock_slot_mono (L := L) (not_lt.mp hn)
  omega

/-- **HEAD ballots.** In its window the processing call leaves the ballot counted, stamped at
the call (disjunct 3); after the window the call is after the send (disjunct 1) and no reading
call consumes the ballot. -/
private theorem served_head (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat}
    {v : HeadVote (Fintype.card V)} (hsa : SendOrAdmitAt r x i (.head v))
    {y : V} {k j q p : Nat} {eff : Time} {e : LogEntry (params (Reads.atCut r y k))}
    (hp : (eventLog r y k)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y k)))} (hce : e.cut = .ac ℓ)
    (hcase : ℓ.call = .message (.head v) ∨ ∃ em ∈ ℓ.emits, em.msg = .head v) (hkj : k < j)
    (htime : evtTime r k < deadline r y k eff r.1.ΔAC)
    {use : LogEntry (params (Reads.atCut r y j))} (huse : (eventLog r y j)[q]? = some use) :
    ServedBy r y j q (evtTime r i) eff (.head v) := by
  classical
  have he := List.mem_of_getElem? hp
  have hu := List.mem_of_getElem? huse
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hce
  have hres := nonrestart_of_call hv he hce hcase
  have hsk := sends_of_nonrestart he hce hres
  obtain ⟨hnd, hst, -, -⟩ := entry_pools_ok hv hsk e he
  have hk0 := evtTime_nonneg hv k
  -- the ballot's slot is at most the call's
  have hemit : ∀ em ∈ ℓ.emits, em.msg = .head v →
      v.slot = (params (Reads.atCut r y k)).slot (evtTime r k) ∧
        AC.HeadIn v (evtTime r k) e.acPost := by
    intro em hem hm
    obtain ⟨h1, U, -, hU, hUeq⟩ := (AC.headStep_step e.acPre ℓ.frame (evtTime r k) self ℓ.call
      hres).2 em (by rw [hstep]; exact hem) v hm
    rw [hstep] at hUeq
    have hU' := AC.headStep_iff.mp hU
    have hIn := AC.headIn_receive (A := U) (T := evtTime r k) (t := evtTime r k)
      (fun z hz => by
        rcases hU'.2.1 z hz with hz | ⟨hz, -⟩
        · exact hst z hz
        · exact hz.le) le_rfl (hU'.2.2 (AC.headsNodup_iff.mpr hnd)) h1.le (by omega)
    exact ⟨h1, AC.HeadIn.mono hIn fun z hz => hUeq ▸ hz⟩
  have hlo : v.slot ≤ (params (Reads.atCut r y k)).slot (evtTime r k) := by
    rcases hcase with hm | ⟨em, hem, hm⟩
    · exact (eventLog_ballot_slot hv he hce).1 v hm
    · exact (hemit em hem hm).1.le
  -- a consuming reading call is joined and at most one slot after the ballot's
  have hcons_slot : Consumes use (evtTime r j) (.head v) →
      (params (Reads.atCut r y j)).slot (evtTime r j) ≤ v.slot + 1 ∧
        AC.joined (params (Reads.atCut r y j)) use.acPre (evtTime r j) ∧ Sends r y j := by
    rintro ⟨ℓu, hcu, hjoin, hrow⟩
    obtain ⟨hrows, hptc, hrst⟩ := use_step_facts hv hu hcu
    have hslot : (params (Reads.atCut r y j)).slot (evtTime r j) ≤ v.slot + 1 := by
      rcases hrow with ⟨q', hq', hqs⟩ | ⟨em, hem, w, hw, hws⟩
      · exact hqs ▸ hrows q' hq'
      · have := hptc em hem w hw; omega
    refine ⟨hslot, hjoin, sends_of_nonrestart hu hcu fun hr => ?_⟩
    obtain ⟨ht, hem⟩ := hrst hr
    rcases hrow with ⟨q', hq', -⟩ | ⟨em, hem', -⟩
    · rw [ht, Nat.sub_self, List.take_zero] at hq'; cases hq'
    · rw [hem] at hem'; cases hem'
  by_cases hwin : (params (Reads.atCut r y k)).slot (evtTime r k) ≤ v.slot + 1
  · -- in the window: counted after the call, carried to the reading call
    have hIn : AC.HeadIn v (evtTime r k) e.acPost := by
      rcases hcase with hm | ⟨em, hem, hm⟩
      · have h := AC.headIn_receive (A := eraseState e.acPre) (T := evtTime r k)
          (t := evtTime r k) hst le_rfl (AC.headsNodup_iff.mpr hnd) hlo hwin
        have hsub := AC.step_message_heads e.acPre ℓ.frame (evtTime r k) self (.head v)
        rw [← hm, hstep] at hsub
        exact AC.HeadIn.mono h hsub
      · exact (hemit em hem hm).2
    have hret := AC.retained_of_headIn hIn htime
    refine ⟨use, huse, k, p, e, Or.inl hkj, hp, Or.inr (Or.inr ⟨trivial, ⟨ℓ, hce, hcase⟩, hret⟩),
      htime, fun hcons => ?_⟩
    obtain ⟨hsj', hjoin, hsj⟩ := hcons_slot hcons
    have hnr := no_restart_between hv hsk hu hsj hjoin hsj' hlo
    have hsub : ∀ z ∈ e.acPost.heads, z ∈ use.acPre.heads := fun z hz =>
      (pools_before_entry hv y hu).1 _ (((pools_cut_mono hv y hkj).2 hnr).1 _
        ((entry_pools_cut hv y he).1 _ hz))
    exact AC.counts_filter_mono hret hsub
  · -- after the window: after the send, and never consumed
    have hm : ℓ.call = .message (.head v) := hcase.resolve_right fun ⟨em, hem, hm⟩ => by
      have := (hemit em hem hm).1; omega
    have hx := sender_head_window hv hsa
    have hlt : evtTime r i < evtTime r k := lt_of_slot_lt (L := Reads.atCut r y k)
      (lt_of_le_of_lt hx (by omega))
    refine ⟨use, huse, k, p, e, Or.inl hkj, hp, Or.inl ⟨hlt.le, ℓ, hce, hm⟩, htime,
      fun hcons => ?_⟩
    exfalso
    obtain ⟨hsj', -, -⟩ := hcons_slot hcons
    have hjl := lt_length_of_mem_eventLog hu
    have := clock_slot_mono (L := Reads.atCut r y k) (evtTime_le_evtTime hv hkj.le hjl)
    have hsj'' : (params (Reads.atCut r y k)).slot (evtTime r j) ≤ v.slot + 1 := hsj'
    omega

/-- **PTC ballots**, as HEAD ballots; a consuming reading call is in the slot after the
ballot's. -/
private theorem served_ptc (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat}
    {v : PtcVote (Fintype.card V)} (hsa : SendOrAdmitAt r x i (.ptc v))
    {y : V} {k j q p : Nat} {eff : Time} {e : LogEntry (params (Reads.atCut r y k))}
    (hp : (eventLog r y k)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y k)))} (hce : e.cut = .ac ℓ)
    (hcase : ℓ.call = .message (.ptc v) ∨ ∃ em ∈ ℓ.emits, em.msg = .ptc v) (hkj : k < j)
    (htime : evtTime r k < deadline r y k eff r.1.ΔAC)
    {use : LogEntry (params (Reads.atCut r y j))} (huse : (eventLog r y j)[q]? = some use) :
    ServedBy r y j q (evtTime r i) eff (.ptc v) := by
  classical
  have he := List.mem_of_getElem? hp
  have hu := List.mem_of_getElem? huse
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hce
  have hres := nonrestart_of_call hv he hce hcase
  have hsk := sends_of_nonrestart he hce hres
  obtain ⟨-, -, hpnd, hpst⟩ := entry_pools_ok hv hsk e he
  have hemit : ∀ em ∈ ℓ.emits, em.msg = .ptc v →
      v.slot = (params (Reads.atCut r y k)).slot (evtTime r k) := fun em hem hm =>
    AC.step_ptc_emit_slot e.acPre ℓ.frame (evtTime r k) self ℓ.call em
      (by rw [hstep]; exact hem) v hm
  have hlo : v.slot ≤ (params (Reads.atCut r y k)).slot (evtTime r k) := by
    rcases hcase with hm | ⟨em, hem, hm⟩
    · exact (eventLog_ballot_slot hv he hce).2 v hm
    · exact (hemit em hem hm).le
  have hcons_slot : Consumes use (evtTime r j) (.ptc v) →
      (params (Reads.atCut r y j)).slot (evtTime r j) ≤ v.slot + 1 ∧
        AC.joined (params (Reads.atCut r y j)) use.acPre (evtTime r j) ∧ Sends r y j := by
    rintro ⟨ℓu, hcu, hjoin, q', hq', -, -, hslot⟩
    obtain ⟨-, -, hrst⟩ := use_step_facts hv hu hcu
    refine ⟨hslot.symm.le, hjoin, sends_of_nonrestart hu hcu fun hr => ?_⟩
    rw [(hrst hr).1, Nat.sub_self, List.take_zero] at hq'
    cases hq'
  have hP := AC.ptc_step e.acPre ℓ.frame (evtTime r k) self ℓ.call hres
  rw [hstep] at hP
  have hpost : ∀ z ∈ e.acPost.ptc, z.2 < deadline r y k eff r.1.ΔAC := fun z hz => by
    by_cases hn : z ∈ e.acPre.ptc
    · exact lt_of_le_of_lt (hpst z hn) htime
    · rw [(hP.2 z hz hn).1]; exact htime
  by_cases hwin : (params (Reads.atCut r y k)).slot (evtTime r k) ≤ v.slot + 1
  · have hcnt : Pool.counts e.acPost.ptc v := by
      have h := (AC.ptc_step_inv e.acPre ℓ.frame (evtTime r k) self ℓ.call hres).2.2
        (AC.ptcNodup_iff.mpr hpnd) v hwin (by
          rcases hcase with hm | ⟨em, hem, hm⟩
          · exact Or.inl ⟨hm, hlo⟩
          · exact Or.inr ⟨em, by rw [hstep]; exact hem, hm⟩)
      rw [hstep] at h
      exact h
    have hret : RetainedBefore e.acPost (.ptc v) (deadline r y k eff r.1.ΔAC) :=
      AC.counts_filter_of_lt hcnt hpost
    refine ⟨use, huse, k, p, e, Or.inl hkj, hp, Or.inr (Or.inr ⟨trivial, ⟨ℓ, hce, hcase⟩, hret⟩),
      htime, fun hcons => ?_⟩
    obtain ⟨hsj', hjoin, hsj⟩ := hcons_slot hcons
    have hnr := no_restart_between hv hsk hu hsj hjoin hsj' hlo
    have hsub : ∀ z ∈ e.acPost.ptc, z ∈ use.acPre.ptc := fun z hz =>
      (pools_before_entry hv y hu).2.1 _ (((pools_cut_mono hv y hkj).2 hnr).2 _
        ((entry_pools_cut hv y he).2.1 _ hz))
    exact AC.counts_filter_mono hret hsub
  · have hm : ℓ.call = .message (.ptc v) := hcase.resolve_right fun ⟨em, hem, hm⟩ => by
      have := hemit em hem hm; omega
    have hx := sender_ptc_window hv hsa
    have hlt : evtTime r i < evtTime r k := lt_of_slot_lt (L := Reads.atCut r y k)
      (lt_of_le_of_lt hx (by omega))
    refine ⟨use, huse, k, p, e, Or.inl hkj, hp, Or.inl ⟨hlt.le, ℓ, hce, hm⟩, htime,
      fun hcons => ?_⟩
    exfalso
    obtain ⟨hsj', -, -⟩ := hcons_slot hcons
    have hjl := lt_length_of_mem_eventLog hu
    have := clock_slot_mono (L := Reads.atCut r y k) (evtTime_le_evtTime hv hkj.le hjl)
    have hsj'' : (params (Reads.atCut r y k)).slot (evtTime r j) ≤ v.slot + 1 := hsj'
    omega

/-- **Bids** are held after their call and never dropped. -/
private theorem served_bid (hv : (epbsSystem ep V).Valid r) {b : Bid (Fintype.card V)}
    {y : V} {k j q p : Nat} {eff sent : Time} {e : LogEntry (params (Reads.atCut r y k))}
    (hp : (eventLog r y k)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y k)))} (hce : e.cut = .ac ℓ)
    (hcase : ℓ.call = .message (.bid b) ∨ ∃ em ∈ ℓ.emits, em.msg = .bid b) (hkj : k < j)
    (htime : evtTime r k < deadline r y k eff r.1.ΔAC)
    {use : LogEntry (params (Reads.atCut r y j))} (huse : (eventLog r y j)[q]? = some use) :
    ServedBy r y j q sent eff (.bid b) := by
  have he := List.mem_of_getElem? hp
  have hu := List.mem_of_getElem? huse
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hce
  have hm : ℓ.call = .message (.bid b) := hcase.resolve_right fun ⟨em, hem, hm⟩ => by
    rcases AC.step_emits_self _ self e.acPre ℓ.frame (evtTime r k) ℓ.call em
      (by rw [hstep]; exact hem) with ⟨a, ha, -⟩ | ⟨a, ha, -⟩ <;> rw [hm] at ha <;> cases ha
  have hb : b ∈ e.acPost.offers := by
    have := AC.bid_mem_step self e.acPre ℓ.frame (evtTime r k) b
    rw [← hm, hstep] at this
    exact this
  refine ⟨use, huse, k, p, e, Or.inl hkj, hp, Or.inr (Or.inl hb), htime, fun _ => ?_⟩
  exact (pools_before_entry hv y hu).2.2 _ ((pools_cut_mono hv y hkj).1 _
    ((entry_pools_cut hv y he).2.2 _ hb))

/-- **Envelopes** are held after their call (an honest sender's envelope is not rooted at
genesis), stamped at most at the call, and never dropped. -/
private theorem served_envelope (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat}
    {P : Envelope (Fintype.card V)} (hsa : SendOrAdmitAt r x i (.envelope P))
    {y : V} {k j q p : Nat} {eff sent : Time} {e : LogEntry (params (Reads.atCut r y k))}
    (hp : (eventLog r y k)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y k)))} (hce : e.cut = .ac ℓ)
    (hcase : ℓ.call = .message (.envelope P) ∨ ∃ em ∈ ℓ.emits, em.msg = .envelope P)
    (hkj : k < j) (htime : evtTime r k < deadline r y k eff r.1.ΔAC)
    {use : LogEntry (params (Reads.atCut r y j))} (huse : (eventLog r y j)[q]? = some use) :
    ServedBy r y j q sent eff (.envelope P) := by
  have he := List.mem_of_getElem? hp
  have hu := List.mem_of_getElem? huse
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv he hce
  have hres := nonrestart_of_call hv he hce hcase
  have hE := AC.envelopes_step e.acPre ℓ.frame (evtTime r k) self ℓ.call hres
  rw [hstep] at hE
  have hm : ℓ.call = .message (.envelope P) := hcase.resolve_right fun ⟨em, hem, hm⟩ =>
    hE.2.2 em hem P hm
  obtain ⟨u, hPu⟩ := (hE.2.1 P hm).resolve_right (envelope_root_ne_of_sendOrAdmit hv hsa)
  have hkl := lt_length_of_mem_eventLog he
  have hcut := entry_envelopes_cut hv y he _ hPu
  obtain ⟨i₀, hi₀, hc₀, -⟩ := envelope_receipt_cut r.2 hv y (by omega) hcut
  have hm' := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hu' : u ≤ evtTime r k := by
    have h1 : r.2.cutTime i₀ = u := hc₀
    have hk1 : k + 1 ≤ r.2.events.length := by omega
    rw [← h1]
    exact hm'.cutTime_mono i₀ (k + 1) hi₀ hk1
  refine ⟨use, huse, k, p, e, Or.inl hkj, hp, Or.inr (Or.inl ⟨u, hPu⟩), htime, fun _ => ?_⟩
  have hjl := lt_length_of_mem_eventLog hu
  exact ⟨u, lt_of_le_of_lt hu' htime, (payload_before_entry hv y j q use huse).1 _
    (envelope_mono r.2 hv y (by omega) hjl.le hcut)⟩

/-- **ServedBy from a timely message call.** An honest send or admission of `m` at event `i`, a
message call (or emission) of `m` by `y` at an event `k` before the reading call's event `j`, at
a time before the deadline at `k`: `m` is served at every entry `q` of `j`. -/
theorem servedBy_of_call (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat}
    {m : Message (Fintype.card V)} (hsa : SendOrAdmitAt r x i m) {y : V} {k j q : Nat}
    {eff : Time} (hcall : MsgCallAt r y k m) (hkj : k < j)
    (htime : evtTime r k < deadline r y k eff r.1.ΔAC)
    {use : LogEntry (params (Reads.atCut r y j))} (huse : (eventLog r y j)[q]? = some use) :
    ServedBy r y j q (evtTime r i) eff m := by
  obtain ⟨ℓ, ⟨-, e, he, hce⟩, hcase⟩ := hcall
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  cases m with
  | head v => exact served_head hv hsa hp hce hcase hkj htime huse
  | ptc v => exact served_ptc hv hsa hp hce hcase hkj htime huse
  | bid b => exact served_bid hv hp hce hcase hkj htime huse
  | envelope P => exact served_envelope hv hsa hp hce hcase hkj htime huse
  | observation o => exact hsa.1.elim

end Consensus.EpbsGoldilocks

end
