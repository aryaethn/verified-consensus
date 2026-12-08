module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # A ready committee member casts its HEAD

The stored restart time is that of an earlier restart event (`restartTime_atCut`). A ready node
restarted only before its awake window (`ready_restart_event_le`, `ready_restartTime`), so a
committee member ready at the HEAD duty `t_m + Δ` has joined and casts a recorded HEAD of slot
`m` (`ready_seat_casts`, from `seat_casts_by_deadline`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Model

/-- The stored restart time is the time of an earlier restart event, if any. -/
theorem restartTime_atCut (v : V) (i : Nat) :
    (Reads.atCut r v i).node.ac.restartTime = ⊥ ∨
      ∃ k < i, ∃ u, r.2.events[k]? = some (.restart v u) ∧
        (Reads.atCut r v i).node.ac.restartTime = u := by
  change (r.2.stateBefore i v).st.node.ac.restartTime = ⊥ ∨
    ∃ k < i, ∃ u, r.2.events[k]? = some (.restart v u) ∧
      (r.2.stateBefore i v).st.node.ac.restartTime = u
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    have lift : ((r.2.stateBefore i v).st.node.ac.restartTime = ⊥ ∨
        ∃ k < i, ∃ u, r.2.events[k]? = some (.restart v u) ∧
          (r.2.stateBefore i v).st.node.ac.restartTime = u) →
        ∀ R, R = (r.2.stateBefore i v).st.node.ac.restartTime →
        (R = ⊥ ∨ ∃ k < i + 1, ∃ u, r.2.events[k]? = some (.restart v u) ∧ R = u) := by
      rintro (h | ⟨k, hk, u, he, h⟩) R rfl
      · exact Or.inl h
      · exact Or.inr ⟨k, by omega, u, he, h⟩
    cases ht : r.2.events[i]? with
    | none =>
      have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp ht
      have hs : r.2.stateBefore (i + 1) v = r.2.stateBefore i v := by
        unfold Run.stateBefore
        rw [List.take_of_length_le (hlen.trans (Nat.le_succ i)), List.take_of_length_le hlen]
      rw [hs]
      exact lift ih _ rfl
    | some e =>
      rw [r.2.stateBefore_succ ht]
      by_cases hw : e.node = v
      · let Q := fun L : Family.Local ep (pubOf r.1) =>
          L.node.ac.restartTime = (r.2.stateBefore i v).st.node.ac.restartTime
        have ha (L : Family.Local ep (pubOf r.1)) d (h : Q L) : Q (Family.act L d).1 := by
          unfold Q at h ⊢; rwa [act_restartTime]
        have hr (L : Family.Local ep (pubOf r.1)) o ds (h : Q L) :
            Q (Family.recordOwn L o ds) := by
          unfold Q at h ⊢; rwa [recordOwn_restartTime]
        cases e with
        | tick w t =>
          change w = v at hw; subst w
          rw [Run.step, Function.update_self]
          exact lift ih _ (r.2.tick_invariant Q _ v t (fun L d _ => ha L d)
            (fun L o ds _ => hr L o ds) rfl)
        | deliver w o t =>
          change w = v at hw; subst w
          rw [Run.step, Function.update_self]
          exact lift ih _ (r.2.deliver_invariant Q _ v o t
            (fun L d _ => ha L d) (fun L x ds _ => hr L x ds) rfl)
        | restart w t =>
          change w = v at hw; subst w
          rw [Run.step, Function.update_self]
          exact Or.inr ⟨i, Nat.lt_succ_self i, t, ht, rfl⟩
      · have hs : (Run.step r.2 (r.2.stateBefore i) e v) = r.2.stateBefore i v := by
          cases e <;> simp only [Event.node] at hw <;>
            rw [Run.step, Function.update_of_ne (Ne.symm hw)]
        rw [hs]
        exact lift ih _ rfl

/-- **A ready node restarted only before its awake window.** -/
theorem ready_restart_event_le (hv : (epbsSystem ep V).Valid r) {y : V} {u : Time}
    (hy : ReadyRead ep r y u) {j : Nat} {w : Time} (hw : r.2.events[j]? = some (.restart y w))
    (hwu : w ≤ u) : w ≤ max 0 (u - 19 * r.1.ΔAC) := by
  have hc : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
  obtain ⟨-, -, -, hawk⟩ := hy
  obtain ⟨-, -, hsl⟩ := hv.restart_at_wake y w (List.mem_of_getElem? hw)
  by_contra hgt
  push Not at hgt
  have h0 := (le_max_left 0 (u - 19 * r.1.ΔAC)).trans_lt hgt
  have h1 := (le_max_right 0 (u - 19 * r.1.ΔAC)).trans_lt hgt
  have h0' := Int.add_one_le_of_lt h0
  have hlo : max 0 (u - (epbsSystem ep V).cDur (epbsContract ep) r - 1) ≤ w - 1 := by
    rw [hc]; exact max_le (by linarith) (by linarith)
  have h2 : r.1.awake y (w - 1) = true := hawk (w - 1) hlo (by linarith)
  rw [h2] at hsl
  exact Bool.noConfusion hsl

theorem ready_restart_le (hv : (epbsSystem ep V).Valid r) {y : V} {u : Time}
    (hy : ReadyRead ep r y u) {j : Nat} (hR : RestartAt r y j) (hju : evtTime r j ≤ u) :
    evtTime r j ≤ max 0 (u - 19 * r.1.ΔAC) := by
  obtain ⟨w, hw⟩ := Family.restart_event hv hR
  rw [Family.evtTime_of hw] at hju ⊢
  exact ready_restart_event_le hv hy hw hju

/-- **A ready node's restart time at a cut not after its readiness is before its awake
window.** -/
theorem ready_restartTime (hv : (epbsSystem ep V).Valid r) {y : V} {u : Time}
    (hy : ReadyRead ep r y u) {k : Nat} (hk : k ≤ r.2.events.length) (hku : r.2.cutTime k ≤ u) :
    (Reads.atCut r y k).node.ac.restartTime ≤
      ((max 0 (u - 19 * r.1.ΔAC) : Time) : WithBot Time) := by
  rcases restartTime_atCut (r := r) y k with he | ⟨j, hj, w, hw, he⟩
  · rw [he]; exact bot_le
  rw [he, WithBot.coe_le_coe]
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hwk : w ≤ r.2.cutTime k := by
    have := hl.cutTime_mono (j + 1) k hj hk
    change r.2.cutTime (j + 1) ≤ _ at this
    simp only [Model.Run.cutTime, hw] at this
    exact this
  exact ready_restart_event_le hv hy hw (hwk.trans hku)

section Cast

variable (r)

/-- **A committee member ready at the HEAD duty casts a recorded HEAD of the slot.** -/
theorem ready_seat_casts (hv : (epbsSystem ep V).Valid r) {m : Nat} {k' : Fin (Fintype.card V)}
    (hk' : k' ∈ r.2.sel (.c1 m))
    (hrd : r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) (r.2.key k')
      (4 * r.1.ΔAC * m + r.1.ΔAC))
    (hTh : 4 * r.1.ΔAC * m + r.1.ΔAC ≤ r.2.horizon) :
    ∃ (a : HeadVote (Fintype.card V)) (j : Nat), EmittedAt r a j ∧ a.signer = k' ∧
      a.slot = m := by
  have hΔ := r.1.ΔAC_pos
  let v := r.2.key k'
  let T : Time := 4 * r.1.ΔAC * m + r.1.ΔAC
  have hT0 : 0 ≤ T := by positivity
  have hrT : ReadyRead ep r v T := ⟨hT0, hTh, hrd⟩
  have hhon : r.2.point.HonestAt v T := hrd.1
  have hawake : r.1.awake v T = true := hrd.2 T (max_le hT0 (by
    change T - 19 * r.1.ΔAC - 1 ≤ T; linarith)) le_rfl
  obtain ⟨kt, hkt⟩ := List.mem_iff_getElem?.mp (hv.tick_total v T hT0 hTh hhon hawake)
  have hkv : r.2.ownKey v = k' := r.2.key.symm_apply_apply k'
  have hktl : kt < r.2.events.length := (List.getElem?_eq_some_iff.mp hkt).1
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hc := hl.cutTime_mono kt (kt + 1) (Nat.le_succ kt) hktl
  have hct : r.2.cutTime (kt + 1) = T := by simp only [Model.Run.cutTime, hkt]; rfl
  have hjoinT : (Reads.atCut r v kt).node.ac.restartTime ≤
      ((4 * r.1.ΔAC * ((m : Int) - 1) : Time) : WithBot Time) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm1
    · -- slot 0: restarts are at positive times, and the node is awake on `[0, Δ]`
      rcases restartTime_atCut (r := r) v kt with he | ⟨j, hj, w, hw, he⟩
      · rw [he]; exact bot_le
      exfalso
      have hw0 := (hv.restart_at_wake v w (List.mem_of_getElem? hw)).1
      have hwk : w ≤ r.2.cutTime kt := by
        have := hl.cutTime_mono (j + 1) kt hj hktl.le
        change r.2.cutTime (j + 1) ≤ _ at this
        simp only [Model.Run.cutTime, hw] at this
        exact this
      have := ready_restart_event_le hv hrT hw (hwk.trans (hc.trans hct.le))
      have h2 : max 0 (T - 19 * r.1.ΔAC) ≤ 0 :=
        max_le le_rfl (by change 4 * r.1.ΔAC * (m : Int) + r.1.ΔAC - 19 * r.1.ΔAC ≤ 0
                          rw [hm0]; push_cast; linarith)
      linarith
    refine (ready_restartTime hv hrT hktl.le (hc.trans hct.le)).trans (WithBot.coe_le_coe.mpr ?_)
    have hm1' : (1 : Int) ≤ m := by exact_mod_cast hm1
    refine max_le (by nlinarith) ?_
    change 4 * r.1.ΔAC * m + r.1.ΔAC - 19 * r.1.ΔAC ≤ 4 * r.1.ΔAC * ((m : Int) - 1)
    linarith
  obtain ⟨a, j, -, hE, hsg, ham⟩ := seat_casts_by_deadline hv hkt (hkv ▸ hk') hjoinT hhon
  rw [hkv] at hsg
  exact ⟨a, j, hE, hsg, ham⟩

end Cast

end Consensus.EpbsGoldilocks

end
