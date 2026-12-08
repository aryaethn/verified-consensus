module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSync
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRelay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Service

public section

/-! # Native sleepy service from synchrony at genesis -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Compose.Growing

/-- Native message synchrony and native acceptance relay supply the finite
sleepy service on the original projected history and historical honest set, up
to any deadline bound `b` at which delivery holds. -/
theorem native_sleepyServiceBefore_upTo {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {b : Time} (hbh : b ≤ rho.horizon)
    (hnet : rho.log.Delivers rho.point
      (fun a => max a 0 + E.ΔAC - 1) (fun a => max a 0 + E.ΔFG - 1) b) :
    SleepyServiceBefore (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t})
      (S.params (Model.pubOf E) hn).Δ b := by
  have hr := Simulation.projectedTrace_goldilocksRun S epochOf rho hn hv hcol
  have hs := Simulation.nativeACTrace_message_upTo S epochOf rho hn hv hnet
  rw [← projectedTrace_projAC S epochOf rho hn] at hs
  apply SleepyKernel.sleepyServiceBefore_of_message_relay_at
    (Simulation.nativeEventLabels_eventPairing S epochOf rho hn _ _ _) hr
  · intro x i m hx hm h0 y j l hy hc hb hd
    rw [AC.messageServedBefore_iff]
    exact Or.inl (hs x i m hx hm h0 y j l hy hc hb hd)
  · intro x i B hx ha h0 y j hy hc hb hd hF
    simpa only [max_eq_left h0] using
      Simulation.projectedTrace_relay_upTo S epochOf rho hn hv hcol hbh hnet
        x i B hx ha y j hy hc (by simpa only [max_eq_left h0] using hb)
        (by simpa only [max_eq_left h0] using hd) hF

/-- `native_sleepyServiceBefore_upTo` at the horizon, from synchrony. -/
theorem native_sleepyServiceBefore {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (hn : 1 ≤ Fintype.card V) (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    (hnet : rho.log.PSync rho.point 0) :
    SleepyServiceBefore (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t})
      (S.params (Model.pubOf E) hn).Δ rho.horizon :=
  native_sleepyServiceBefore_upTo S epochOf rho hn hv hcol le_rfl hnet

end Consensus.Goldilocks.Dynasty
end
