module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HistoricalFrontier
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.PopulationBounds
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Service
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.CorrectLocal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.ReceiverService
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The outage regime on the native dynasty run

The run-level outage premises (`OutageNet b₀ b₁`, η-sleepy population and selected-committee
participation) give, on the native projected history and historical honest set:

* `native_outage_services`: the finite sleepy service through `b₀` and the receiver service
  after GST `b₁`;
* `native_outage_bounds`, `native_outage_committee_bounds`: the population and committee count
  shapes through any `b ≤ horizon`;
* `native_outage_sleepy_invariant`: the sleepy invariant through `min b₀ horizon`, without
  synchrony to the horizon, under the consumption-time pair budget only. -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Compose.Growing

/-- Synchrony up to `b` is delivery with GST zero up to every earlier cut. -/
theorem syncUntil_delivers_gst_zero {V M : Type} {p : EnvPoint V} {L : CommLog V M}
    {b b' : Time} (h : L.SyncUntil p b) (hb : b' ≤ b) :
    L.Delivers p (fun a => max a 0 + p.env.ΔAC - 1) (fun a => max a 0 + p.env.ΔFG - 1) b' :=
  h.reindex (fun a => le_max_left a 0) (fun _ => rfl) (fun _ => rfl) hb

/-- The outage's committee participation at selection lag zero, read on the actual role
selection: committee participation on `[0, b]`. -/
theorem outage_committee_lag_zero {V : Type} [Fintype V] [DecidableEq V] {p : EnvPoint V}
    {θ : ℚ} {η c W b : Time} {Sel : Time → Finset V}
    (hη : 0 ≤ η)
    (hsl : ∀ δ : Time, 0 ≤ δ → δ ≤ η →
      p.CommitteeSleepyOn (fun t => Sel (max 0 (t - δ))) θ η c W 0 b) :
    p.CommitteeSleepyOn Sel θ η c W 0 b := by
  intro t ht htb hne
  have h := hsl 0 le_rfl hη t ht htb
  simp only [sub_zero, max_eq_right ht] at h
  exact h hne

section Run

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Pre-outage service through the start, saturating at the horizon: only actual reader
calls, all at or before the horizon, require service. -/
theorem native_outage_sleepyService (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {b₀ : Time} (hnet : rho.log.SyncUntil rho.point b₀) :
    SleepyServiceBefore (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) (S.params (Model.pubOf E) hn).Δ b₀ := by
  have service := native_sleepyServiceBefore_upTo S epochOf rho hn hv hcol
    (min_le_right b₀ rho.horizon) (syncUntil_delivers_gst_zero hnet (min_le_left _ _))
  have hcall {y j} (hj : (projectedTrace S epochOf rho hn).IsCall y j) :=
    Simulation.projectedTrace_call_le_horizon S epochOf rho hn hv hj
  refine ⟨service.deltaF, ?_, ?_, ?_⟩
  · intro x i m hx hi h0 y j l hy hj hb hd
    exact service.message x i m hx hi h0 y j l hy hj
      (le_min hb (hd.trans (hcall ⟨_, Compose.projAC_callAt.mp hj⟩))) hd
  · intro x i B hx hi h0 y j l hy hj hb hd hF
    exact service.acRelay x i B hx hi h0 y j l hy hj
      (le_min hb (hd.trans (hcall ⟨_, Compose.projAC_callAt.mp hj⟩))) hd hF
  · intro x i B hx hi h0 y j hy hj hb hd hF
    exact service.relay x i B hx hi h0 y j hy hj (le_min hb (hd.trans (hcall hj))) hd hF

/-- Partial synchrony with GST `g` gives post-stop service on the native projected history,
including sources before GST. -/
theorem native_postStopService (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g : Time} (hnet : rho.log.PSync rho.point g) :
    Generic.PostStopService (projectedTrace S epochOf rho hn)
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) g := by
  refine ⟨fun x i m hx hm y j hy hj hd => ?_, fun x i B hx ha y j hy hj hd hF => ?_⟩
  · apply Simulation.projectedTrace_message_service S epochOf rho hn hv hnet x i m ?_ hm y j ?_ hj
      hd
    · rw [NodeAsChainShape.CanonicalTrace.mem_honestKeysAt_iff]
      exact fun hf => hx (rho.faultyAt_mono (min_le_left _ _) hf)
    · rw [NodeAsChainShape.CanonicalTrace.mem_honestKeysAt_iff]
      exact fun hf => hy (rho.faultyAt_mono (min_le_left _ _) hf)
  · exact Simulation.projectedTrace_relay_upTo S epochOf rho hn hv hcol le_rfl hnet x i B hx ha y j
      hy hj (hd.trans (Simulation.projectedTrace_call_le_horizon S epochOf rho hn hv hj)) hd hF

/-- **The outage network on the native run**: the finite sleepy service through the outage
start and, for every receiver, the strict AC service after the outage stop. -/
theorem native_outage_services (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {b₀ b₁ : Time} (hnet : rho.log.OutageNet rho.point b₀ b₁) :
    let tr := projectedTrace S epochOf rho hn
    let H := fun t => {y | rho.key y ∉ rho.faultyAt t}
    SleepyServiceBefore tr H (S.params (Model.pubOf E) hn).Δ b₀ ∧
      ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) b₁ y tr.projAC :=
  ⟨native_outage_sleepyService S epochOf rho hn hv hcol hnet.1,
    Goldilocks.Simulation.receiverServiceAfterAt_of_postStopWith
      (Simulation.nativeEventLabels_eventPairing S epochOf rho hn _ _ _)
      (Simulation.projectedTrace_goldilocksRun S epochOf rho hn hv hcol)
      (native_postStopService S epochOf rho hn hv hcol hnet.2)⟩

/-- η-sleepy population participation through `b` gives the population count shapes through
`b` from genesis. -/
theorem native_outage_bounds (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {θ : ℚ} {η c W b : Time} (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1)
    (hc : 8 * (S.params (Model.pubOf E) hn).Δ ≤ c + 1)
    (hW : 5 * (S.params (Model.pubOf E) hn).Δ ≤ W) (hb : b ≤ rho.horizon)
    (hsl : rho.point.EtaSleepyOn θ η c W 0 b) :
    SleepyBoundsFrom (projectedTrace S epochOf rho hn)
      (fun d => {y | rho.key y ∉ rho.faultyAt d}) 0 b := by
  have hΔ := (S.params (Model.pubOf E) hn).toParams.hΔ
  exact native_population_bounds_eta S epochOf rho hn hv hcol hθ hθ1 hc hW hb hsl
    (by simp only [AC.ACParams.ts, Nat.cast_zero, mul_zero]; linarith) (le_max_right _ _)

/-- The outage's committee participation through `b` gives the committee count shapes
through `b` from genesis, at the native committee dictionary. -/
theorem native_outage_committee_bounds (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {θ : ℚ} {η c W b : Time} (hθ : 1 / 2 ≤ θ)
    (hc : 8 * (S.params (Model.pubOf E) hn).Δ ≤ c + 1)
    (hW : 5 * (S.params (Model.pubOf E) hn).Δ ≤ W) (hb : b ≤ rho.horizon) (hη : 0 ≤ η)
    (hsl : ∀ δ : Time, 0 ≤ δ → δ ≤ η → rho.point.CommitteeSleepyOn
      (fun t => (rho.sel (S.vote.voteRole ((S.params (Model.pubOf E) hn).slot
        (max 0 (t - δ))))).map rho.key.toEmbedding) θ η c W 0 b) :
    CommitteeBoundsFrom (projectedTrace S epochOf rho hn)
      (fun d => {y | rho.key y ∉ rho.faultyAt d}) (voteK S epochOf rho) 0 b := by
  have hΔ := (S.params (Model.pubOf E) hn).toParams.hΔ
  exact native_committee_bounds S epochOf rho hn hv hcol hθ hc hW hb
    (outage_committee_lag_zero hη hsl)
    (by simp only [AC.ACParams.ts, Nat.cast_zero, mul_zero]; linarith) (le_max_right _ _)

end Run

section Invariant

variable {V : Type} [Fintype V] [DecidableEq V]
  (S : Setup) (epochOf : Nat → Nat)
  (run : (WSys (AsChainShape.goldilocks S epochOf) V).Run)
  (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
  (hcol : ¬ run.2.HashCollision) (ahead : Time) (hahead : 0 ≤ ahead)
  (hb : Valset.PairBudget _ (AsChainShape.interface S epochOf) ahead run)

include hv hcol hahead hb

/-- **The pre-outage sleepy invariant on the native run**: synchrony before the outage start
and committee participation give the sleepy invariant through `min b₀ horizon`, with no
synchrony after `b₀` and only the consumption-time pair budget. -/
theorem native_outage_sleepy_invariant {b₀ : Time} (hb₀ : 0 ≤ b₀)
    (hnet : run.2.log.SyncUntil run.2.point b₀)
    {θ : ℚ} {η c W : Time} (hθ : 1 / 2 ≤ θ)
    (hc : 8 * (S.params (Model.pubOf run.1) hn).Δ ≤ c + 1)
    (hW : 5 * (S.params (Model.pubOf run.1) hn).Δ ≤ W)
    (hsl : run.2.point.CommitteeSleepyOn
      (fun t => (run.2.sel (S.vote.voteRole
        ((S.params (Model.pubOf run.1) hn).slot t))).map run.2.key.toEmbedding)
      θ η c W 0 run.2.horizon) :
    SleepyInvariantUpTo (projectedTrace S epochOf run.2 hn)
      (fun t => {y | run.2.key y ∉ run.2.faultyAt t}) (min b₀ run.2.horizon) :=
  sleepy_invariant_of_native_pair_regime_upTo S epochOf run hn hv hcol ahead hahead hb
    (le_min hb₀ hv.horizon_nonneg) (min_le_right _ _)
    (syncUntil_delivers_gst_zero hnet (min_le_left _ _)) hθ hc hW
    (fun t ht htb => hsl t ht (htb.trans (min_le_right _ _)))

end Invariant

end Consensus.Goldilocks.Dynasty
end
