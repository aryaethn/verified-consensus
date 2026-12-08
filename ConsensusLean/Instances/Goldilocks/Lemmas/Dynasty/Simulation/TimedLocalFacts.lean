module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedGrouped
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFGRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.VoteProvenance

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

theorem projectedTrace_event (k : Nat) :
    (projectedTrace S epochOf rho hn).event k = (nativeTrace S epochOf rho hn).event k := by
  have h := congrArg (fun tr => tr.event k) (projectedTrace_projAC S epochOf rho hn)
  simpa only [RunTrace.projAC, nativeACTrace_event_eq] using h

/-- The native finite engine history has only finitely many labelled cuts. -/
theorem nativeTrace_finite (T : Time) :
    {k | (nativeTrace S epochOf rho hn).label k ≠ none ∧
      (nativeTrace S epochOf rho hn).time k ≤ T}.Finite := by
  apply (Set.finite_Iio (nativeAddresses S epochOf rho hn rho.events.length).length).subset
  intro k hk
  change k < (nativeAddresses S epochOf rho hn rho.events.length).length
  by_contra! h
  have hn : (nativeAddresses S epochOf rho hn rho.events.length)[k]? = none := by
    simp only [List.getElem?_eq_none_iff]
    exact h
  have hl := hk.1
  rw [nativeTrace_label_eq, hn] at hl
  exact hl rfl

theorem projectedTrace_finite (T : Time) :
    {k | (projectedTrace S epochOf rho hn).label k ≠ none ∧
      (projectedTrace S epochOf rho hn).time k ≤ T}.Finite := by
  simpa only [projectedTrace_label, projectedTrace_time] using
    nativeTrace_finite S epochOf rho hn T

/-- Registry erasure retains each complete native event group. -/
theorem projectedTrace_grouped (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {k : Nat}
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).CallAt y k c) :
    ∃ j tag, (projectedTrace S epochOf rho hn).InGroupWith
      (nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg)
      y j k ((projectedTrace S epochOf rho hn).time k) tag := by
  exact nativeTrace_grouped S epochOf rho hn (projectedTrace S epochOf rho hn)
    (projectedTrace_node S epochOf rho hn) (projectedTrace_time S epochOf rho hn)
    (projectedTrace_event S epochOf rho hn)
    (projectedTrace_pos S epochOf rho hn) (projectedTrace_label S epochOf rho hn)
    hv proposer dg hc

/-- The projected local law is the selected dynasty law, not stock admission. -/
theorem projectedTrace_cutStepWith {y : Fin (Fintype.card V)} {k : Nat}
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (projectedTrace S epochOf rho hn).CallAt y k c) :
    Goldilocks.Node.CutStepWith
      (OnBlockLaw.dynasty (canonicalRegistry (Fintype.card V) epochOf)
        (AsChainShape.encodeAC (sp := S.params (pubOf E) hn)))
      y ((projectedTrace S epochOf rho hn).time k)
      ((projectedTrace S epochOf rho hn).state y k) c ((projectedTrace S epochOf rho hn).post k) :=
          by
  have hcn := (projectedTrace_callAt S epochOf rho hn y k c).mp hc
  have h := nativeTrace_cutStepWith S epochOf rho hn hcn.2
  rw [hcn.1] at h
  rw [projectedTrace_time, projectedTrace_state, projectedTrace_post]
  exact h

theorem projectedTrace_time_nonneg (hv : rho.ExecutionValid) (k : Nat) :
    0 ≤ (projectedTrace S epochOf rho hn).time k := by
  rw [projectedTrace_time]
  exact nativeTrace_time_nonneg S epochOf rho hn hv k

theorem projectedTrace_time_mono (hv : rho.ExecutionValid) :
    Monotone (projectedTrace S epochOf rho hn).time := by
  intro i j hij
  rw [projectedTrace_time, projectedTrace_time]
  exact nativeTrace_time_mono S epochOf rho hn hv hij

theorem projectedTrace_awake_of_call (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    (hc : (projectedTrace S epochOf rho hn).IsCall y k) :
    (projectedTrace S epochOf rho hn).awake y ((projectedTrace S epochOf rho hn).time k) := by
  obtain ⟨c, hc⟩ := hc
  rw [projectedTrace_awake, projectedTrace_time]
  exact nativeTrace_awake_of_call S epochOf rho hn hv
    ((projectedTrace_callAt S epochOf rho hn y k c).mp hc)

/-- Honest received AC messages have an earlier emission in the same native
history, including delayed emissions released from durable queues. -/
theorem projectedTrace_msg_unforgeable (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {m : AC.Vote (Fintype.card V)}
    (hc : (projectedTrace S epochOf rho hn).MsgCallAt y k m)
    (hh : rho.key m.val ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k)) :
    ∃ j < k, (projectedTrace S epochOf rho hn).EmitAt m.val j m := by
  obtain ⟨l, hc, hm⟩ := hc
  have hca := (nativeACTrace_callAt S epochOf rho hn y k l).mpr
    ((projectedTrace_callAt S epochOf rho hn y k _).mp hc)
  obtain ⟨j, hj, em, hem, hmsg⟩ :=
    nativeACTrace_message_vote S epochOf rho hn hv y k l m hca hm
      (by simpa only [nativeACTrace_time_eq, projectedTrace_time] using hh)
  obtain ⟨l', hc', he⟩ := hem
  refine ⟨j, hj, l', ?_, em, he, hmsg⟩
  exact (projectedTrace_callAt S epochOf rho hn _ _ _).mpr
    ((nativeACTrace_callAt S epochOf rho hn _ _ _).mp hc')

theorem projectedTrace_tick_public (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    (hg : (projectedTrace S epochOf rho hn).TickAtWith
      (nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg) y j t) :
    (S.params (pubOf E) hn).toParams.IsPublic t := by
  obtain ⟨x, due, hg⟩ := hg
  obtain ⟨i, hi⟩ := nativeTrace_tick_origin S epochOf rho hn hv (projectedTrace S epochOf rho hn)
    (projectedTrace_node S epochOf rho hn) (projectedTrace_time S epochOf rho hn)
    (projectedTrace_event S epochOf rho hn) (projectedTrace_pos S epochOf rho hn)
    (projectedTrace_label S epochOf rho hn) _
    (nativeEventLabels_tickCalendar S epochOf rho hn hv _ proposer dg) hg
  exact ((nativeTickQuery_iff S epochOf rho hn y j t due i).mp hi).2.2.1

theorem projectedTrace_tick_unique (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {j j' : Nat} {t : Time}
    (hg : (projectedTrace S epochOf rho hn).TickAtWith
      (nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg) y j t)
    (hg' : (projectedTrace S epochOf rho hn).TickAtWith
      (nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg) y j' t) :
    j = j' := by
  exact nativeTrace_tick_unique S epochOf rho hn hv (projectedTrace S epochOf rho hn)
    (projectedTrace_node S epochOf rho hn) (projectedTrace_time S epochOf rho hn)
    (projectedTrace_event S epochOf rho hn) (projectedTrace_pos S epochOf rho hn)
    (projectedTrace_label S epochOf rho hn) _
    (nativeEventLabels_tickCalendar S epochOf rho hn hv _ proposer dg) hg hg'

theorem projectedTrace_tick_of_awake (hv : rho.ExecutionValid)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {t : Time}
    (hh : rho.key y ∉ rho.faultyAt t)
    (hp : (S.params (pubOf E) hn).toParams.IsPublic t)
    (hw : (projectedTrace S epochOf rho hn).awake y t) :
    ∃ j, (projectedTrace S epochOf rho hn).TickAtWith
      (nativeEventLabels S epochOf rho hn (projectedTrace S epochOf rho hn) proposer dg) y j t := by
  obtain ⟨haw, ht, hhor⟩ := (nativeTrace_awake_iff S epochOf rho hn y t).mp
    ((projectedTrace_awake S epochOf rho hn y t).mp hw)
  obtain ⟨i, he⟩ := List.mem_iff_getElem?.mp (hv.tick_total (rho.key y) t ht hhor hh haw)
  have hg := nativeTrace_actual_tick_groupAt S epochOf rho hn hv (projectedTrace S epochOf rho hn)
    (projectedTrace_node S epochOf rho hn) (projectedTrace_time S epochOf rho hn)
    (projectedTrace_event S epochOf rho hn) (projectedTrace_pos S epochOf rho hn)
    (projectedTrace_label S epochOf rho hn) proposer dg he hp
  refine ⟨nativeCutMap S epochOf rho hn i,
    Blocks.encodeTxs (Model.mempool rho.inbox (rho.key y) t), S.sign (pubOf E) y t, ?_⟩
  simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using hg

theorem projectedTrace_restart_at_wake (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {u v : Time}
    (hy : rho.key y ∉ rho.faultyAt v) (hu : 0 ≤ u) (huv : u < v)
    (hs : ¬ (projectedTrace S epochOf rho hn).awake y u)
    (hw : (projectedTrace S epochOf rho hn).awake y v) :
    ∃ k, (projectedTrace S epochOf rho hn).RestartAt y k ∧
      u < (projectedTrace S epochOf rho hn).time k ∧
      (projectedTrace S epochOf rho hn).time k ≤ v := by
  have haw (t : Time) : (projectedTrace S epochOf rho hn).awake y t ↔
      (nativeACTrace S epochOf rho hn).awake y t :=
    (projectedTrace_awake S epochOf rho hn y t).trans
      (nativeACTrace_awake_iff S epochOf rho hn y t).symm
  obtain ⟨k, ⟨l, hc, hr⟩, hlo, hhi⟩ :=
    nativeACTrace_restart_at_wake S epochOf rho hn hv hy hu huv
      (fun h => hs ((haw u).mpr h)) ((haw v).mp hw)
  refine ⟨k, ⟨l, ?_, hr⟩, ?_, ?_⟩
  · exact (projectedTrace_callAt S epochOf rho hn _ _ _).mpr
      ((nativeACTrace_callAt S epochOf rho hn _ _ _).mp hc)
  · simpa only [nativeACTrace_time_eq, projectedTrace_time] using hlo
  · simpa only [nativeACTrace_time_eq, projectedTrace_time] using hhi

theorem projectedTrace_sleep_of_restart (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    (hr : (projectedTrace S epochOf rho hn).RestartAt y k) :
    ∃ u : Time, 0 ≤ u ∧ u < (projectedTrace S epochOf rho hn).time k ∧
      ¬ (projectedTrace S epochOf rho hn).awake y u ∧
      ∀ j < k, (projectedTrace S epochOf rho hn).IsCall y j →
        (projectedTrace S epochOf rho hn).time j < u := by
  obtain ⟨l, hc, hl⟩ := hr
  have hca := (nativeACTrace_callAt S epochOf rho hn y k l).mpr
    ((projectedTrace_callAt S epochOf rho hn y k _).mp hc)
  obtain ⟨i, t, he, hk, ht⟩ := nativeACTrace_restart_origin S epochOf rho hn ⟨l, hca, hl⟩
  obtain ⟨ht0, _, hs⟩ := hv.restart_at_wake _ _ (List.mem_of_getElem? he)
  have htk : (projectedTrace S epochOf rho hn).time k = t := by
    simpa only [nativeACTrace_time_eq, projectedTrace_time] using ht
  refine ⟨t - 1, Int.le_sub_one_of_lt ht0, ?_, ?_, ?_⟩
  · rw [htk]; exact sub_one_lt t
  · intro hw
    have haw := ((nativeTrace_awake_iff S epochOf rho hn y _).mp
      ((projectedTrace_awake S epochOf rho hn y _).mp hw)).1
    rw [hs] at haw
    cases haw
  · intro j hj hjc
    obtain ⟨c, hjc⟩ := hjc
    have hcn := (projectedTrace_callAt S epochOf rho hn y j c).mp hjc
    have hbefore := nativeTrace_before_restart S epochOf rho hn hv hcn (hk ▸ hj) he
    have hw := ((nativeTrace_awake_iff S epochOf rho hn y _).mp
      (nativeTrace_awake_of_call S epochOf rho hn hv hcn)).1
    have hne : (nativeTrace S epochOf rho hn).time j ≠ t - 1 := by
      intro heq
      rw [heq, hs] at hw
      cases hw
    rw [projectedTrace_time]
    unfold Time at *
    omega

theorem projectedTrace_restart_of_sleep (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {u : Time}
    (hy : rho.key y ∉ rho.faultyAt ((projectedTrace S epochOf rho hn).time k))
    (hc : (projectedTrace S epochOf rho hn).IsCall y k) (hu : 0 ≤ u)
    (huk : u < (projectedTrace S epochOf rho hn).time k)
    (hs : ¬ (projectedTrace S epochOf rho hn).awake y u)
    (hp : ∀ j < k, (projectedTrace S epochOf rho hn).IsCall y j →
      (projectedTrace S epochOf rho hn).time j < u) :
    (projectedTrace S epochOf rho hn).RestartAt y k := by
  obtain ⟨r, hr, hur, hrk⟩ := projectedTrace_restart_at_wake S epochOf rho hn hv hy hu huk hs
    (projectedTrace_awake_of_call S epochOf rho hn hv hc)
  have hkr : k ≤ r := by
    by_contra! h
    obtain ⟨l, hl, _⟩ := hr
    have := hp r h ⟨.ac l, hl⟩
    exact (not_lt_of_ge hur.le) this
  have heq : k = r := by
    by_contra hne
    obtain ⟨l, hl, hrestart⟩ := hr
    have hca := (nativeACTrace_callAt S epochOf rho hn y r l).mpr
      ((projectedTrace_callAt S epochOf rho hn y r _).mp hl)
    obtain ⟨i, t, he, hri, hrt⟩ := nativeACTrace_restart_origin S epochOf rho hn ⟨l, hca, hrestart⟩
    obtain ⟨c, hc⟩ := hc
    have hbefore := nativeTrace_before_restart S epochOf rho hn hv
      ((projectedTrace_callAt S epochOf rho hn y k c).mp hc)
      (hri ▸ (lt_of_le_of_ne hkr hne)) he
    have htr : (projectedTrace S epochOf rho hn).time r = t := by
      simpa only [nativeACTrace_time_eq, projectedTrace_time] using hrt
    rw [htr, projectedTrace_time] at hrk
    exact (not_lt_of_ge hrk) hbefore
  exact heq ▸ hr

theorem projectedTrace_awake_in_horizon {y : Fin (Fintype.card V)} {t : Time}
    (hw : (projectedTrace S epochOf rho hn).awake y t) :
    (projectedTrace S epochOf rho hn).InHorizon t := by
  have hbound := ((nativeTrace_awake_iff S epochOf rho hn y t).mp
    ((projectedTrace_awake S epochOf rho hn y t).mp hw)).2.2
  let k := (nativeAddresses S epochOf rho hn rho.events.length).length
  have hend : (nativeAddresses S epochOf rho hn rho.events.length)[k]? = none := by
    simp only [k, List.getElem?_eq_none_iff, le_refl]
  have hl : (nativeTrace S epochOf rho hn).label k = none := by
    rw [nativeTrace_label_eq, hend]
    rfl
  refine ⟨k, Or.inr ⟨rho.horizon, ?_, hbound⟩, ?_⟩
  · have h := congrArg (fun tr => tr.observationHorizon) (projectedTrace_projAC S epochOf rho hn)
    simpa only [RunTrace.projAC, nativeACTrace_observationHorizon_eq] using h
  · rw [projectedTrace_time, nativeTrace_time_none S epochOf rho hn hl]
    exact hbound.trans (le_add_of_nonneg_right (by decide))

end Consensus.Goldilocks.Dynasty.Simulation

end
