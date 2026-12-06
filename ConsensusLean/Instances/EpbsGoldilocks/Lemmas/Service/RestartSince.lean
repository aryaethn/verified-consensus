module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Awake since the stored restart

A restart event stamps the node's restart time with its own time, and no other step changes it,
so the stored restart time at a cut bounds every earlier restart event from above
(`le_restartTime_atCut`). A node that ticks at `t` with every earlier restart at or before `w`
has been awake on `[w, t]`: a sleep in that interval ends in a wake, and every honest wake is a
restart event before the tick (`awake_since_of_restarts`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The stored restart time is at least every earlier restart event's time.** -/
theorem le_restartTime_atCut (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) :
    ∀ k < i, ∀ u, r.2.events[k]? = some (.restart y u) →
      (u : WithBot Time) ≤ (Reads.atCut r y i).node.ac.restartTime := by
  let Q (i : Nat) := fun L : Family.Local ep (Model.pubOf r.1) =>
    ∀ k < i, ∀ u, r.2.events[k]? = some (.restart y u) → (u : WithBot Time) ≤ L.node.ac.restartTime
  change Q i (r.2.stateBefore i y).st
  induction i with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ i ih =>
    cases he : r.2.events[i]? with
    | none =>
      have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
      have hst : r.2.stateBefore (i + 1) = r.2.stateBefore i := by
        unfold Model.Run.stateBefore
        rw [List.take_of_length_le (hlen.trans (Nat.le_succ i)), List.take_of_length_le hlen]
      rw [hst]
      intro k hk u hu
      have : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hu).1
      exact ih k (by omega) u hu
    | some ev =>
      rw [r.2.stateBefore_succ he]
      have ha (L : Family.Local ep (Model.pubOf r.1)) d (h : Q i L) :
          Q i (Family.act L d).1 := by
        intro k hk u hu; rw [act_restartTime]; exact h k hk u hu
      have hr (L : Family.Local ep (Model.pubOf r.1)) o ds (h : Q i L) :
          Q i (Family.recordOwn L o ds) := by
        intro k hk u hu; rw [recordOwn_restartTime]; exact h k hk u hu
      -- an earlier event below `i` keeps its bound through a step that leaves the stamp
      have keep (L L' : Family.Local ep (Model.pubOf r.1))
          (hL : L'.node.ac.restartTime = L.node.ac.restartTime) (h : Q i L)
          (hi : ∀ u, ev ≠ .restart y u) : Q (i + 1) L' := by
        intro k hk u hu
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact hL ▸ h k hk u hu
        · rw [he] at hu; exact absurd (Option.some.inj hu) (hi u)
      by_cases hw : ev.node = y
      · cases ev with
        | tick w t =>
          change w = y at hw
          subst w
          rw [Model.Run.step, Function.update_self]
          refine keep _ _ rfl ?_ (fun _ h => by cases h)
          exact r.2.tick_invariant (Q i) _ y t (fun L d _ => ha L d)
            (fun L o ds _ => hr L o ds) ih
        | deliver w o t =>
          change w = y at hw
          subst w
          rw [Model.Run.step, Function.update_self]
          refine keep _ _ rfl ?_ (fun _ h => by cases h)
          exact r.2.deliver_invariant (Q i) _ y o t (fun L d _ => ha L d)
            (fun L x ds _ => hr L x ds) ih
        | restart w u' =>
          change w = y at hw
          subst w
          rw [Model.Run.step, Function.update_self]
          intro k hk u hu
          change (u : WithBot Time) ≤ (u' : WithBot Time)
          rw [WithBot.coe_le_coe]
          have hi : i < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
          have hmono := evtTime_mono hv (Nat.lt_succ_iff.mp hk) hi
          simpa only [evtTime, Model.Run.cutTime, hu, he, Model.Event.time] using hmono
      · intro k hk u hu
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · cases ev <;> simp only [Model.Event.node] at hw <;>
            rw [Model.Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact ih k hk u hu
        · rw [he] at hu
          cases Option.some.inj hu
          exact absurd rfl hw

/-- **A ticking node with no restart after `w` has been awake since `w`.** Its last restart
before the tick is at or before `w`, and it has been awake on `[w, t]`: a sleep there ends in a
wake at most `t`, which is an honest restart event ordered before the tick. -/
theorem awake_since_of_restarts (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat} {t w : Time}
    (he : r.2.events[j]? = some (.tick y t)) (hw : 0 ≤ w)
    (bound : ∀ k < j, ∀ u, r.2.events[k]? = some (.restart y u) → u ≤ w) :
    (∀ u, lastRestart r y j = some u → u ≤ w) ∧ r.2.point.AwakeOnClosed y w t := by
  have valid : r.2.ExecutionValid := hv
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hmem := List.mem_of_getElem? he
  have hawake : r.1.awake y t = true := hv.tick_awake _ _ hmem
  have hhon : r.2.point.HonestAt y t := valid.honest_only _ hmem
  have hhor : t ≤ r.2.horizon := (valid.in_horizon _ hmem).2
  -- a restart event of `y` at a time `≤ t` comes before the tick
  have before {k : Nat} {u : Time} (hk : r.2.events[k]? = some (.restart y u)) (hut : u ≤ t) :
      k < j := by
    by_contra! hjk
    rcases hjk.lt_or_eq with hjk | rfl
    · have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
      have hs := List.pairwise_iff_getElem.mp valid.sorted j k hj hkl hjk
      rw [(List.getElem?_eq_some_iff.mp he).2] at hs
      rw [(List.getElem?_eq_some_iff.mp hk).2] at hs
      rcases hs with h | ⟨h, h'⟩
      · exact absurd hut (not_le.mpr h)
      · exact absurd h' (by simp [Model.Event.phase])
    · rw [he] at hk; cases hk
  refine ⟨fun u hu => ?_, fun v hwv hvt => ?_⟩
  · obtain ⟨k, hkj, hR, rfl⟩ := lastRestart_spec hu
    obtain ⟨u, hk⟩ := Family.restart_event hv hR
    have hkt : evtTime r k = u := Family.evtTime_of hk
    rcases hkj.lt_or_eq with hkj | rfl
    · exact hkt ▸ bound k hkj u hk
    · rw [he] at hk; cases hk
  · by_contra hv'
    have hv0 : r.1.awake y v = false := Bool.eq_false_iff.mpr hv'
    -- the first wake after `v`
    have wake : ∀ n : Nat, ∀ q, r.1.awake y q = true → q - v = n → v < q →
        ∃ q', v < q' ∧ q' ≤ q ∧ Wakes r.1 y q' := by
      intro n
      induction n with
      | zero => intro q _ hn hq; unfold Time at *; omega
      | succ n ih =>
        intro q hq hn hvq
        cases hp : r.1.awake y (q - 1) with
        | false => exact ⟨q, hvq, le_rfl, hq, hp⟩
        | true =>
          have hne : q - 1 ≠ v := fun h => by rw [h, hv0] at hp; cases hp
          unfold Time at *
          obtain ⟨q', h1, h2, h3⟩ := ih (q - 1) hp (by omega) (by omega)
          exact ⟨q', h1, by omega, h3⟩
    unfold Time at *
    obtain ⟨q, hvq, hqt, hwake⟩ :=
      wake (t - v).toNat t hawake (Int.toNat_of_nonneg (by omega)).symm
      (lt_of_le_of_ne hvt (fun h => by rw [h, hawake] at hv0; cases hv0))
    have hmemq := valid.wake_restart y q (lt_of_le_of_lt (hw.trans hwv) hvq) (hqt.trans hhor)
      (fun hf => hhon (r.2.faultyAt_mono hqt hf)) hwake
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmemq
    have := bound k (before hk hqt) q hk
    omega

end Consensus.EpbsGoldilocks

end
