module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSync
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRelay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline

public section

/-! # Native sleepy service from synchrony at genesis -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Compose.Growing

/-- Native message synchrony and native acceptance relay supply the finite
sleepy service on the original projected history and historical honest set. -/
theorem native_sleepyServiceBefore {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    (hnet : rho.log.PSync rho.point 0) :
    SleepyServiceBefore (projectedTrace S P rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t})
      (S.params (Model.pubOf E) hn).Δ rho.horizon := by
  have hr := Simulation.projectedTrace_goldilocksRun S P rho hn hv hcol
  have hs := Simulation.nativeACTrace_syncACAt S P rho hn hv hcol hnet
  rw [← projectedTrace_projAC S P rho hn] at hs
  apply SleepyKernel.sleepyServiceBefore_of_message_relay_at
    (Simulation.nativeEventLabels_eventPairing S P rho hn _ _ _) hr
  · intro x i m hx hm h0 y j l hy hc hb hd
    rw [AC.messageServedBefore_iff]
    apply Or.inl
    apply hs.1 x i m hx hm h0 _ y j l hy hc hd
    have hΔ := (S.params (Model.pubOf E) hn).toParams.hΔ
    have hbound := (projectedTrace S P rho hn).self_add_le_deadline y j
      ((projectedTrace S P rho hn).time i) (S.params (Model.pubOf E) hn).Δ
    rw [Compose.projAC_deadline] at hb
    exact (le_add_of_nonneg_right hΔ.le).trans (hbound.trans hb)
  · intro x i B hx ha h0 y j hy hc _ hd hF
    simpa only [max_eq_left h0] using
      Simulation.projectedTrace_relay S P rho hn hv hcol hnet
        x i B hx ha h0 y j hy hc (by simpa only [max_eq_left h0] using hd) hF

end Consensus.Goldilocks.Dynasty
end
