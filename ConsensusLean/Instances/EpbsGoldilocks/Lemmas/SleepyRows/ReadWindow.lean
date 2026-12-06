module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The update window of a ready read cut

A reader ready at a cut `k` with cut time `T ≥ t_2 + 2Δ` read after an update tick: there is a
slot `m` whose update tick `t_{m+1} + 2Δ` is an event of the reader before the cut, with
`updateTime m ≤ T ≤ updateTime m + 4Δ` and the reader's clock at the cut in
`[updateTime m, updateTime m + 4Δ)`. Usually `m` is the window of `T`; when the cut ends at an
update time before the reader's own tick there, it is the previous window, and the clock is
before `T` (the reader has no other event at `T` before its tick). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The update window of a ready read cut.** -/
theorem readWindow_of_readyCut (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    (hk : ReadyCut r y k) (hT : 10 * r.1.ΔAC ≤ r.2.cutTime k) :
    ∃ m g, r.2.events[g]? = some (.tick y (updateTime r m)) ∧ g < k ∧
      ReadyRead ep r y (r.2.cutTime k) ∧ updateTime r m ≤ r.2.cutTime k ∧
      r.2.cutTime k ≤ updateTime r m + 4 * r.1.ΔAC ∧
      AC.joined (Family.params (Reads.atCut r y g)) (eraseState (Reads.atCut r y g).node.ac)
        (updateTime r m) ∧
      updateTime r m ≤ (Reads.atCut r y k).time ∧
      (Reads.atCut r y k).time < updateTime r m + 4 * r.1.ΔAC ∧
      ∀ j < k, ∀ e, r.2.events[j]? = some e → e.node = y →
        e.time < updateTime r m + 4 * r.1.ΔAC := by
  have hev : r.2.ExecutionValid := hv
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  set T := r.2.cutTime k with hTdef
  have hT0 : 0 ≤ T := hl.cutTime_zero ▸ hl.cutTime_mono 0 k (Nat.zero_le _) hk.1
  have hRead : ReadyRead ep r y T := ⟨hT0, hl.cutTime_le_horizon k hk.1, hk.2⟩
  -- events before the cut are at most `T`
  have hbefore : ∀ j, j < k → ∀ e, r.2.events[j]? = some e → e.time ≤ T := by
    intro j hj e he
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
    have h1 : r.2.cutTime (j + 1) = e.time := by simp only [Model.Run.cutTime, he]
    rw [← h1]
    exact hl.cutTime_mono (j + 1) k (by omega) hk.1
  -- the last event before the cut is at `T`
  have hk0 : 0 < k := by
    by_contra h
    have : k = 0 := by omega
    have h0 : T = 0 := by rw [hTdef, this]; exact hl.cutTime_zero
    linarith
  obtain ⟨e₀, he₀⟩ : ∃ e₀, r.2.events[k - 1]? = some e₀ :=
    Option.isSome_iff_exists.mp (by
      rw [List.getElem?_eq_getElem (by have := hk.1; omega)]; rfl)
  have he₀T : e₀.time = T := by
    have h1 : r.2.cutTime (k - 1 + 1) = e₀.time := by simp only [Model.Run.cutTime, he₀]
    rw [← h1, Nat.sub_add_cancel hk0]
  -- an event at a time below `T` is before the cut
  have hlt_of_time : ∀ g t, r.2.events[g]? = some (.tick y t) → t < T → g < k := by
    intro g t hg ht
    by_contra hn
    have hgl : g < r.2.events.length := (List.getElem?_eq_some_iff.mp hg).1
    have := Family.evtTime_le_evtTime hv (show k - 1 ≤ g by omega) hgl
    rw [Family.evtTime_of he₀, Family.evtTime_of hg, he₀T] at this
    exact absurd this (not_le.mpr ht)
  -- the window of `T`
  have h4 : (0 : Int) < 4 * r.1.ΔAC := by linarith
  set m : Nat := ((T - 6 * r.1.ΔAC) / (4 * r.1.ΔAC)).toNat with hmdef
  have hq : 0 ≤ (T - 6 * r.1.ΔAC) / (4 * r.1.ΔAC) := Int.ediv_nonneg (by linarith) h4.le
  have hmq : (m : Int) = (T - 6 * r.1.ΔAC) / (4 * r.1.ΔAC) := Int.toNat_of_nonneg hq
  have hlo : 4 * r.1.ΔAC * m ≤ T - 6 * r.1.ΔAC := by
    rw [hmq]; exact Int.mul_ediv_self_le h4.ne'
  have hhi : T - 6 * r.1.ΔAC < 4 * r.1.ΔAC * m + 4 * r.1.ΔAC := by
    rw [hmq]
    have := Int.emod_lt_of_pos (T - 6 * r.1.ΔAC) h4
    have := Int.mul_ediv_add_emod (T - 6 * r.1.ΔAC) (4 * r.1.ΔAC)
    linarith
  have hum : updateTime r m ≤ T := by unfold updateTime; linarith
  have hmu : T < updateTime r m + 4 * r.1.ΔAC := by unfold updateTime; linarith
  obtain ⟨g, hg, hjoin⟩ := update_tick hv hRead hum hmu.le
  by_cases hgk : g < k
  · obtain ⟨h1, h2⟩ := readClock_at hv hg hgk hum
      (fun j _ hj e he _ => hbefore j hj e he)
    exact ⟨m, g, hg, hgk, hRead, hum, hmu.le, hjoin, h1, h2.trans_lt hmu,
      fun j hj e he _ => (hbefore j hj e he).trans_lt hmu⟩
  -- the cut ends at the update time, before the reader's tick there
  have hgT : updateTime r m = T := by
    rcases lt_or_eq_of_le hum with h | h
    · exact absurd (hlt_of_time g _ hg h) hgk
    · exact h
  have hm1 : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    rw [this] at hgT
    unfold updateTime at hgT
    push_cast at hgT
    linarith
  have hprev : updateTime r (m - 1) + 4 * r.1.ΔAC = T := by
    rw [← hgT]; unfold updateTime
    rw [Nat.cast_sub hm1]; push_cast; linarith
  obtain ⟨g', hg', hjoin'⟩ := update_tick hv hRead (by linarith) hprev.ge
  have hg'k : g' < k := hlt_of_time g' _ hg' (by linarith)
  -- the reader has no event at `T` before the cut
  have hno : ∀ j, g' < j → j < k → ∀ e, r.2.events[j]? = some e → e.node = y →
      e.time ≤ T - 1 := by
    intro j _ hj e he hn
    have hle := hbefore j hj e he
    by_contra hne
    have heT : e.time = T :=
      le_antisymm hle (by have := Int.add_one_le_of_lt (not_le.mp hne); linarith)
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
    have hgl : g < r.2.events.length := (List.getElem?_eq_some_iff.mp hg).1
    have hjg : j < g := by omega
    have hsort := List.pairwise_iff_getElem.mp hev.sorted j g hjl hgl hjg
    rw [(List.getElem?_eq_some_iff.mp he).2, (List.getElem?_eq_some_iff.mp hg).2] at hsort
    cases e with
    | tick w t =>
      change w = y at hn
      change t = T at heT
      subst hn heT
      rw [← hgT] at he
      have := (List.Nodup.getElem_inj_iff hev.nodup).mp
        ((List.getElem?_eq_some_iff.mp he).2.trans (List.getElem?_eq_some_iff.mp hg).2.symm)
      omega
    | deliver w o t =>
      change t = T at heT
      rcases hsort with h | ⟨-, h⟩
      · change t < updateTime r m at h; linarith
      · change 2 ≤ 1 at h; omega
    | restart w t =>
      change w = y at hn
      change t = T at heT
      subst hn heT
      obtain ⟨-, -, hsl⟩ := hev.restart_at_wake w T (List.mem_of_getElem? he)
      have hc : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
      have h2 : r.1.awake w (T - 1) = true :=
        hk.2.2 (T - 1) (max_le (by linarith) (by rw [hc]; linarith)) (by linarith)
      rw [h2] at hsl
      exact Bool.noConfusion hsl
  obtain ⟨h1, h2⟩ := readClock_at hv hg' hg'k (by linarith) hno
  refine ⟨m - 1, g', hg', hg'k, hRead, by linarith, hprev.ge, hjoin', h1, by linarith,
    fun j hj e he hn => ?_⟩
  rw [hprev]
  rcases Nat.lt_or_ge g' j with hgj | hjg
  · have := hno j hgj hj e he hn; linarith
  · have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
    have hg'l : g' < r.2.events.length := (List.getElem?_eq_some_iff.mp hg').1
    have := Family.evtTime_le_evtTime hv hjg hg'l
    rw [Family.evtTime_of he, Family.evtTime_of hg'] at this
    change e.time ≤ updateTime r (m - 1) at this
    linarith

end Consensus.EpbsGoldilocks

end
