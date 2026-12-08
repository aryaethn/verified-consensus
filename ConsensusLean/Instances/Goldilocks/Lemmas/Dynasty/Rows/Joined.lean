module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ProjectedTrace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.GenericPremises
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Premises
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRestartOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Restart

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem native_restartTime_le (hv : rho.ExecutionValid)
    (y : Fin (Fintype.card V)) (x : Time) (i : Nat) :
    ((Simulation.nativeACTrace S epochOf rho hn).state y i).restartTime ≤ x ↔
      ∀ k < i, (Simulation.nativeACTrace S epochOf rho hn).RestartAt y k →
        (Simulation.nativeACTrace S epochOf rho hn).time k ≤ x := by
  classical
  induction i with
  | zero =>
    obtain ⟨m, hm⟩ := AC.voteStart_iff.mp (nativeACTrace_voteStart S epochOf rho hn y)
    simp only [Trace.state, hm, AC.ACState.initial, bot_le, Nat.not_lt_zero, IsEmpty.forall_iff,
      implies_true]
  | succ i ih =>
    let tr := Simulation.nativeACTrace S epochOf rho hn
    by_cases hc : ∃ l, tr.CallAt y i l
    · obtain ⟨l, hc⟩ := hc
      have he := Simulation.nativeACTrace_exec S epochOf rho hn hc.2
      rw [hc.1] at he
      have hp := congrArg Prod.fst he
      dsimp only at hp
      rw [Trace.state_succ_of_call _ hc, ← hp]
      by_cases hr : l.call = .restart
      · rw [hr]
        have ht := (AC.restart_state (S.params (Model.pubOf E) hn) _ y (tr.state y i) l.frame
          (tr.time i) (nativeACTrace_frame_ok S epochOf rho hn hc)
          (by rw [Simulation.nativeACTrace_time_eq];
              exact Simulation.nativeTrace_time_nonneg S epochOf rho hn hv i)).2.2.2.2.2.1
        change (AC.acRestart _ y (tr.state y i) l.frame (tr.time i)).1.restartTime ≤ x ↔ _
        rw [ht, WithBot.coe_le_coe]
        refine ⟨fun hi k hk _ => ?_, fun h => h i (by omega) ⟨l, hc, hr⟩⟩
        apply le_trans ?_ hi
        rw [Simulation.nativeACTrace_time_eq, Simulation.nativeACTrace_time_eq]
        exact Simulation.nativeTrace_time_mono S epochOf rho hn hv (show k ≤ i by omega)
      · rw [AC.step_restartTime y _ l.frame _ l.call hr, ih]
        refine ⟨fun h k hk hk' => ?_, fun h k hk hk' => h k (by omega) hk'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact h k hk hk'
        · obtain ⟨l', hc', hr'⟩ := hk'
          cases Option.some.inj (hc.2.symm.trans hc'.2)
          exact (hr hr').elim
    · rw [Trace.state_succ_of_not _ (fun l hl => hc ⟨l, hl⟩), ih]
      refine ⟨fun h k hk hk' => ?_, fun h k hk hk' => h k (by omega) hk'⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact h k hk hk'
      · obtain ⟨l, hl, _⟩ := hk'
        exact (hc ⟨l, hl⟩).elim

/-- Joining on the projected execution reads precisely the native AC restarts. -/
theorem projectedTrace_joined_iff (hv : rho.ExecutionValid)
    (y : Fin (Fintype.card V)) (t : Time) :
    (projectedTrace S epochOf rho hn).JoinedAt y t ↔
      AC.JoinedAt (Simulation.nativeACTrace S epochOf rho hn) y t := by
  rw [← projectedTrace_projAC S epochOf rho hn]
  exact Compose.projAC_joinedAt_iff (tr := projectedTrace S epochOf rho hn)
    (fun k => (projectedTrace_time S epochOf rho hn k).symm ▸
      Simulation.nativeTrace_time_nonneg S epochOf rho hn hv k) y t

/-- At an ordinary native AC call, the state's restart clock tests exactly
the actual restart history, including restarts ordered first at the same time. -/
theorem nativeACTrace_joined_state (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i : Nat}
    {l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn))}
    (hc : (Simulation.nativeACTrace S epochOf rho hn).CallAt y i l)
    (hnr : ¬ (Simulation.nativeACTrace S epochOf rho hn).RestartAt y i) :
    AC.JoinedAt (Simulation.nativeACTrace S epochOf rho hn) y
        ((Simulation.nativeACTrace S epochOf rho hn).time i) ↔
      AC.joined (S.params (Model.pubOf E) hn)
        ((Simulation.nativeACTrace S epochOf rho hn).state y i)
        ((Simulation.nativeACTrace S epochOf rho hn).time i) := by
  let tr := Simulation.nativeACTrace S epochOf rho hn
  have hset : ∀ k, tr.RestartAt y k → (tr.time k ≤ tr.time i ↔ k < i) := by
    intro k hk
    refine ⟨fun hkt => ?_, fun hki => ?_⟩
    · by_contra! hik
      rcases lt_or_eq_of_le hik with hik | rfl
      · obtain ⟨j, t, he, hj, ht⟩ := Simulation.nativeACTrace_restart_origin S epochOf rho hn hk
        have hbefore := Simulation.nativeTrace_before_restart S epochOf rho hn hv
          ((Simulation.nativeACTrace_callAt S epochOf rho hn y i l).mp hc)
          (by omega) he
        rw [← Simulation.nativeACTrace_time_eq S epochOf rho hn i, ← ht] at hbefore
        exact (not_lt_of_ge hkt) hbefore
      · exact hnr hk
    · rw [Simulation.nativeACTrace_time_eq, Simulation.nativeACTrace_time_eq]
      exact Simulation.nativeTrace_time_mono S epochOf rho hn hv hki.le
  unfold AC.joined
  rw [native_restartTime_le S epochOf rho hn hv]
  exact ⟨fun h k hk hr => h k hr ((hset k hr).mpr hk),
    fun h k hr ht => h k ((hset k hr).mp ht) hr⟩

/-- Fault-bound populations agree exactly: both use the same awake intervals
and actual restart-based joining test. -/
theorem projectedTrace_honestAwakeJoined (hv : rho.ExecutionValid)
    (H : Set (Fin (Fintype.card V))) (t : Time) :
    (projectedTrace S epochOf rho hn).honestAwakeJoined H t =
      AC.honestAwakeJoined (Simulation.nativeACTrace S epochOf rho hn) H t := by
  unfold RunTrace.honestAwakeJoined AC.honestAwakeJoined
  congr 1
  ext y
  have ha : (projectedTrace S epochOf rho hn).awake y t ↔
      (Simulation.nativeTrace S epochOf rho hn).awake y t :=
    projectedTrace_awake S epochOf rho hn y t
  exact Iff.rfl.and ((ha.trans (Simulation.nativeACTrace_awake_iff S epochOf rho hn y t).symm).and
    (projectedTrace_joined_iff S epochOf rho hn hv y t))

end Consensus.Goldilocks.Dynasty
end
