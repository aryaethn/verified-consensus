module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SignedRowService
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.HeldTick
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A release gap publishes an actual signature from any later healthy start.
No wakefulness before that start is required, even when signing preceded GST. -/
theorem projectedTrace_sign_released_by_gap (hv : rho.ExecutionValid) {R : Nat}
    (hgap : ReleaseGapAt (S.params (pubOf E) hn).toParams (S.release (pubOf E)) R 0)
    {y : Fin (Fintype.card V)} {i : Nat} {a : FG.Att (Fintype.card V)}
    (hsign : (projectedTrace S epochOf rho hn).SignAt y i a)
    {b : Time} (hb0 : 0 ≤ b) (hsb : (projectedTrace S epochOf rho hn).time i ≤ b)
    (hhor : b + (R : Time) * E.ΔAC ≤ rho.horizon)
    (hh : rho.point.HonestAt (rho.key y) (b + (R : Time) * E.ΔAC))
    (hawake : rho.point.AwakeOnClosed (rho.key y) b (b + (R : Time) * E.ΔAC)) :
    ∃ u ≤ b + (R : Time) * E.ΔAC,
      rho.releases (rho.key y) (attObj (binding := S.vote) a) u := by
  obtain ⟨t, hbt, htb, hrelease⟩ := hgap y b hb0
  have htb' : t ≤ b + (R : Time) * E.ΔAC := htb
  have hst := hsb.trans hbt
  rcases hst.eq_or_lt with heq | hlt
  · exact ⟨_, hst.trans htb',
      projectedTrace_sign_released S epochOf rho hn hv hsign (heq ▸ hrelease)⟩
  · obtain ⟨u, hut, hu⟩ := projectedTrace_sign_released_by_awake S epochOf rho hn hv hsign hlt
      (hb0.trans hbt) (htb'.trans hhor)
      (fun hf => hh (rho.faultyAt_mono htb' hf)) (hawake t hbt htb') hrelease
    exact ⟨u, hut.trans htb', hu⟩

/-- Rows signed by a report bound reach an actual later reader within the
release-gap plus network budget. The reader endpoint remains non-strict;
the network's one-unit holding margin gives a strictly earlier processing cut. -/
theorem signed_attestation_gap_processed_before_reader_psync (hv : rho.ExecutionValid)
    {R : Nat}
    (hgap : ReleaseGapAt (S.params (pubOf E) hn).toParams (S.release (pubOf E)) R 0)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    {y : Fin (Fintype.card V)} {i : Nat} {a : FG.Att (Fintype.card V)}
    (hsign : (projectedTrace S epochOf rho hn).SignAt y i a)
    (hwf : a.WellFormed) (hrow : rho.log.fgAtt (attObj (binding := S.vote) a))
    {b : Time} (hb0 : 0 ≤ b) (hgb : g ≤ b)
    (hsb : (projectedTrace S epochOf rho hn).time i ≤ b)
    (hsourceHor : b + (R : Time) * E.ΔAC ≤ rho.horizon)
    (hsource : rho.point.HonestAt (rho.key y) (b + (R : Time) * E.ΔAC))
    (hsourceAwake : rho.point.AwakeOnClosed (rho.key y) b (b + (R : Time) * E.ΔAC))
    {w : V} (hhor : b + (R : Time) * E.ΔAC + E.ΔFG - 1 ≤ rho.point.horizon)
    (hh : rho.point.HonestAt w (b + (R : Time) * E.ΔAC + E.ΔFG - 1))
    (hawake : rho.point.AwakeOnClosed w (b + (R : Time) * E.ΔAC)
      (b + (R : Time) * E.ΔAC + E.ΔFG - 1))
    {j : Nat} {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hreader : (projectedTrace S epochOf rho hn).CallAt (rho.ownKey w) j c)
    (hread : b + (R : Time) * E.ΔAC + E.ΔFG ≤ (projectedTrace S epochOf rho hn).time j) :
    ∃ k < j, (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey w) k a ∧
      (projectedTrace S epochOf rho hn).time k < b + (R : Time) * E.ΔAC + E.ΔFG := by
  obtain ⟨u, hub, hrelease⟩ := projectedTrace_sign_released_by_gap S epochOf rho hn hv hgap
    hsign hb0 hsb hsourceHor hsource hsourceAwake
  have hbg : g ≤ b + (R : Time) * E.ΔAC :=
    hgb.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) E.ΔAC_pos.le))
  simpa only [max_eq_left hbg] using
    publication_attestation_processed_before_reader_psync S epochOf rho hn hv hnet hrelease
      (fun hf => hsource (rho.faultyAt_mono hub hf)) hrow hwf hub
      (by simpa only [max_eq_left hbg] using hhor)
      (by simpa only [max_eq_left hbg] using hh)
      (by simpa only [max_eq_left hbg] using hawake) hreader
      (by simpa only [max_eq_left hbg] using hread)

end Consensus.Goldilocks.Dynasty.Simulation

end
