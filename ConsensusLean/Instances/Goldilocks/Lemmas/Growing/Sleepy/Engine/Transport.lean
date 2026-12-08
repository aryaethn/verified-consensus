module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Simulates
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Service
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.Growing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Regimes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.EngineRepresentation
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMap
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SleepyCommitteeCount
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.CommitteeBounds

public section

/-! # Transport of the sleepy premises to the canonical growing trace

The engine-side premises of the finite sleepy rows under growing faults, read on the canonical
trace `simTraceAt` with the time-indexed honest keys `honestKeysAt`:

* `ready_transport_at`: an engine node ready at `t ≤ horizon` is ready at `t` in the trace, with
  honesty read at `t` (no constant-fault premise);
* `committee_faultBoundAt` (the one transport): committee η-sleepy participation for a selection
  `Sel` (`EnvPoint.CommitteeSleepyOn`, look-ahead `W ≥ 5Δ`) gives, at every `t ∈ [max a 0, b]`,
  `b ≤ horizon`, the count among the keys selected at `t` charged at `d = min (t + 5Δ) b`;
* `committee_bounds_at`: with the slot committees the selections (`hK`), the committee count
  shapes `CommitteeBoundsFrom σ₀` through `b`;
* `sleepy_bounds_at`: the L0 sleepy budget with look-ahead `5Δ` on `[a, b]`
  (`EnvPoint.SleepyOn` on the view retained through `lookAhead (5Δ) t`) gives the population count
  `FaultBoundAt t d` (the `Sel = univ`, `η = 0` instance of `committee_faultBoundAt`), hence the
  count shapes `SleepyBoundsFrom σ₀` through `b`, for the slots whose slot point `t_s + Δ` is at
  or after `a`.

The finite service comes from `sleepyServiceBefore_of_syncUntil_at`. -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation
open Shape Generic
open Consensus.Model (pubOf)

section GoldilocksReady

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

set_option linter.unusedVariables false in
/-- **Engine readiness under growing faults.** An engine node ready at `t ∈ [0, horizon]` is ready
at `t` in the canonical trace: its key is honest at `t` and awake throughout the catch-up window.
The validity premise supplies the canonical run map. -/
theorem ready_transport_at (hv : rho.ExecutionValid) {c : Time} {v : V} {t : Time}
    (ht : 0 ≤ t) (hth : t ≤ rho.horizon) (hr : rho.point.Ready c v t) :
    Regimes.Growing.ReadyAt (simTraceAt S rho hn) (honestKeysAt S rho) c (rho.ownKey v) t := by
  simpa only [Regimes.Growing.ReadyAt, Model.Run.ownKey, goldilocksRunMap_validator,
    goldilocksRunMap_trace, goldilocksRunMap_honest] using
    (goldilocksRunMap S rho hn hv).readyAt hth hr

end GoldilocksReady

section Map

variable {sp : AC.ACParams} {A : NodeAC sp.toParams} {O : OutputSchema} {I : Type}
  [DecidableEq I] [Countable I] {F : ChainShapeFamily O I} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {rho : Model.Run (compiled F) E} {payload : A.Blk → Set Nat} (M : RunMap rho payload)

/-- **The committee sleepy counts under growing faults (the one transport).** Under committee
η-sleepy participation for the selection `Sel` on `[a, b]` (`b ≤ horizon`) with `θ ≥ 1/2`, a
catch-up `c` that covers joining (`8Δ ≤ c + 1`) and a look-ahead `W ≥ 5Δ`, at every
`t ∈ [max a 0, b]` with `Sel t` nonempty, the keys selected at `t` compromised by `min (t + 5Δ) b`
are fewer than those honest then, awake and joined at `t`. The engine count is charged at
`lookAhead W t ≥ min (t + 5Δ) b` (its η-look-back form only enlarges the denominator); compromise
only grows, and a ready node is honest, awake and (by its catch-up) joined at `t`. The population
count `sleepy_faultBoundAt` is its `Sel = univ`, `η = 0` instance. -/
private theorem _root_.Consensus.Goldilocks.Generic.RunMap.committee_faultBoundAt {ini}
    (hrun : Consensus.Goldilocks.Growing.LocalRun M.proposer M.digest M.honest M.signer M.trace ini)
    {Sel : Time → Finset V} {θ : ℚ} {η c W a b : Time} (hθ : 1 / 2 ≤ θ)
    (hc : 8 * sp.Δ ≤ c + 1) (hW : 5 * sp.Δ ≤ W)
    (hb : b ≤ rho.horizon) (hsl : rho.point.CommitteeSleepyOn Sel θ η c W a b)
    {t : Time} (ht : 0 ≤ t) (hat : a ≤ t) (htb : t ≤ b) (hne : (Sel t).Nonempty) :
    (M.validator ⁻¹' ↑(Sel t) ∩ (M.honest (min (t + 5 * sp.Δ) b))ᶜ).ncard <
      (M.validator ⁻¹' ↑(Sel t) ∩
        {y | y ∈ M.honest (min (t + 5 * sp.Δ) b) ∧
          M.trace.awake y t ∧ M.trace.JoinedAt y t}).ncard := by
  apply sleepy_committee_count rho M.validator M.honest
    (fun y u => M.trace.awake y u ∧ M.trace.JoinedAt y u)
    (fun y d hd => by simpa only [EnvPoint.HonestAt, Model.Run.point] using
      (M.honest_iff_of_le hd (y := y))) hθ hW hb hsl hat htb
    (by have := sp.toParams.hΔ; linarith) ?_ hne
  intro v hr
  have hready := M.readyAt (htb.trans hb) hr
  exact ready_implies_joined_at hrun hready.1 ht hc hready.2

/-- The population sleepy count is the full-selection case of the committee count. -/
theorem _root_.Consensus.Goldilocks.Generic.RunMap.sleepy_faultBoundAt {ini}
    (hrun : Consensus.Goldilocks.Growing.LocalRun M.proposer M.digest M.honest M.signer M.trace ini)
    {a b : Time} (hb : b ≤ rho.horizon)
    (hhalf : rho.point.SleepyOn (1 / 2) (Regimes.catchUp sp) (5 * sp.Δ) a b)
    {t : Time} (ht : 0 ≤ t) (hat : a ≤ t) (htb : t ≤ b) :
    M.trace.FaultBoundAt M.honest t (min (t + 5 * sp.Δ) b) := by
  have hΔ := sp.toParams.hΔ
  have hsl : rho.point.EtaSleepyOn (1 / 2) 0 (Regimes.catchUp sp) (5 * sp.Δ) a b :=
    fun u hau hub => EnvPoint.etaReadyAbove_zero_iff.2 (hhalf u hau hub)
  have h := M.committee_faultBoundAt hrun (Sel := fun _ => Finset.univ) le_rfl
    (by dsimp [Regimes.catchUp]; linarith) le_rfl hb
    (hsl.committee_univ le_rfl (by norm_num) (by norm_num)) ht hat htb
    ⟨M.validator ⟨0, sp.toParams.hn⟩, Finset.mem_univ _⟩
  simpa only [RunTrace.FaultBoundAt, Finset.coe_univ, Set.preimage_univ, Set.univ_inter] using h

end Map

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- Specialize the selected sleepy count to the Goldilocks run's validator keys. -/
private theorem committee_faultBoundAt (hv : rho.ExecutionValid) {ini}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun (runProposer S rho hn) (digestOf S rho)
      (honestKeysAt S rho) (simTraceAt S rho hn) ini)
    {Sel : Time → Finset V} {θ : ℚ} {η c W a b : Time} (hθ : 1 / 2 ≤ θ)
    (hc : 8 * (S.params (pubOf E) hn).Δ ≤ c + 1) (hW : 5 * (S.params (pubOf E) hn).Δ ≤ W)
    (hb : b ≤ rho.horizon) (hsl : rho.point.CommitteeSleepyOn Sel θ η c W a b)
    {t : Time} (ht : 0 ≤ t) (hat : a ≤ t) (htb : t ≤ b) (hne : (Sel t).Nonempty) :
    (rho.key ⁻¹' ↑(Sel t) ∩
        (honestKeysAt S rho (min (t + 5 * (S.params (pubOf E) hn).Δ) b))ᶜ).ncard <
      (rho.key ⁻¹' ↑(Sel t) ∩
        {y | y ∈ honestKeysAt S rho (min (t + 5 * (S.params (pubOf E) hn).Δ) b) ∧
          (simTraceAt S rho hn).awake y t ∧ (simTraceAt S rho hn).JoinedAt y t}).ncard := by
  let M := goldilocksRunMap S rho hn hv
  have hlocal : Consensus.Goldilocks.Growing.LocalRun M.proposer M.digest M.honest
      M.signer M.trace ini := by
    simpa only [M, goldilocksRunMap_proposer, goldilocksRunMap_digest, goldilocksRunMap_honest,
      goldilocksRunMap_signer, goldilocksRunMap_trace] using hrun.toLocalRun
  simpa only [M, goldilocksRunMap_validator, goldilocksRunMap_honest, goldilocksRunMap_trace] using
    M.committee_faultBoundAt hlocal hθ hc hW hb hsl ht hat htb hne

/-- **The sleepy counts under growing faults.** Under the L0 sleepy budget with look-ahead `5Δ`
on `[a, b]` (`b ≤ horizon`), at every `t ∈ [max a 0, b]` the keys compromised by
`min (t + 5Δ) b` are fewer than the keys honest then, awake and joined at `t`: the full-selection
(`Sel = univ`, `η = 0`) instance of `committee_faultBoundAt`. -/
theorem sleepy_faultBoundAt (hv : rho.ExecutionValid)
    {a b : Time} (hb : b ≤ rho.horizon)
    (hhalf : rho.point.SleepyOn (1 / 2) (Regimes.catchUp (S.params (pubOf E) hn))
      (5 * (S.params (pubOf E) hn).Δ) a b)
    {t : Time} (ht : 0 ≤ t) (hat : a ≤ t) (htb : t ≤ b) :
    (simTraceAt S rho hn).FaultBoundAt (honestKeysAt S rho) t
      (min (t + 5 * (S.params (pubOf E) hn).Δ) b) := by
  let M := goldilocksRunMap S rho hn hv
  have hlocal : Consensus.Goldilocks.Growing.LocalRun M.proposer M.digest M.honest
      M.signer M.trace (simIni S rho hn) := by
    simpa only [M, goldilocksRunMap_proposer, goldilocksRunMap_digest, goldilocksRunMap_honest,
      goldilocksRunMap_signer, goldilocksRunMap_trace] using
      (simTraceAt_goldilocksRun S rho hn hv).toLocalRun
  simpa only [M, goldilocksRunMap_trace, goldilocksRunMap_honest] using
    M.sleepy_faultBoundAt hlocal hb hhalf ht hat htb

/-- **The sleepy count shapes under growing faults** through `b ≤ horizon`, from the L0 sleepy
budget with look-ahead `5Δ` on `[a, b]`, for the slots `s ≥ σ₀` with `a ≤ t_{σ₀} + Δ` (and
`a ≤ b` unless `a ≤ 0`). -/
theorem sleepy_bounds_at (hv : rho.ExecutionValid)
    {a b : Time} (hb : b ≤ rho.horizon)
    (hhalf : rho.point.SleepyOn (1 / 2) (Regimes.catchUp (S.params (pubOf E) hn))
      (5 * (S.params (pubOf E) hn).Δ) a b)
    {σ₀ : Nat} (hσ : a ≤ (S.params (pubOf E) hn).ts σ₀ + (S.params (pubOf E) hn).Δ)
    (hab : a ≤ max b 0) :
    Compose.Growing.SleepyBoundsFrom (simTraceAt S rho hn) (honestKeysAt S rho) σ₀ b :=
  sleepyBoundsFrom_of_faultBoundAt (honestKeysAt_antitone S rho) hσ hab
    fun _ ht hat htb => sleepy_faultBoundAt S rho hn hv hb hhalf ht hat htb

/-- **The committee count shapes under growing faults** through `b ≤ horizon`, for a slot
dictionary `K` whose slot-`slot t` committee is the selection at `t` (`hK`, nonempty committees),
from committee η-sleepy participation on `[a, b]` (`committee_faultBoundAt`), for the slots
`s ≥ σ₀` with `a ≤ t_{σ₀} + Δ`: CS at `d ∈ [t_s + Δ, min b (t_s + 6Δ)]` from the count at
`t_s + Δ`, and CS2 at `d ∈ [t_s, min b (t_s + 2Δ)]` from the count at `min (t_s + Δ) b`, both
charged at a time `≥ d` (compromise only grows). -/
theorem committee_bounds_at (hv : rho.ExecutionValid) {ini}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun (runProposer S rho hn) (digestOf S rho)
      (honestKeysAt S rho) (simTraceAt S rho hn) ini)
    {Sel : Time → Finset V} {K : AC.CommitteeDict (Fintype.card V)}
    (hK : ∀ t, 0 ≤ t → ∀ y,
      y ∈ K.committee ((S.params (pubOf E) hn).slot t) ↔ rho.key y ∈ Sel t)
    (hne : ∀ s, (K.committee s).Nonempty)
    {θ : ℚ} {η c W a b : Time} (hθ : 1 / 2 ≤ θ) (hc : 8 * (S.params (pubOf E) hn).Δ ≤ c + 1)
    (hW : 5 * (S.params (pubOf E) hn).Δ ≤ W) (hb : b ≤ rho.horizon)
    (hsl : rho.point.CommitteeSleepyOn Sel θ η c W a b)
    {σ₀ : Nat} (hσ : a ≤ (S.params (pubOf E) hn).ts σ₀ + (S.params (pubOf E) hn).Δ)
    (hab : a ≤ max b 0) :
    Compose.Growing.CommitteeBoundsFrom (simTraceAt S rho hn) (honestKeysAt S rho) K σ₀ b := by
  set sp := S.params (pubOf E) hn
  have hanti := honestKeysAt_antitone S rho
  -- the count at a time `t ∈ [max a 0, b]`, on the committee of its slot
  have hcnt : ∀ (t : Time), 0 ≤ t → a ≤ t → t ≤ b →
      (K.committee (sp.slot t) ∩ (honestKeysAt S rho (min (t + 5 * sp.Δ) b))ᶜ).ncard <
        (K.committee (sp.slot t) ∩ {y | y ∈ honestKeysAt S rho (min (t + 5 * sp.Δ) b) ∧
          (simTraceAt S rho hn).awake y t ∧ (simTraceAt S rho hn).JoinedAt y t}).ncard := by
    intro t ht hat htb
    have hKS : K.committee (sp.slot t) = rho.key ⁻¹' ↑(Sel t) :=
      Set.ext fun y => (hK t ht y).trans Iff.rfl
    obtain ⟨y, hy⟩ := hne (sp.slot t)
    rw [hKS]
    exact committee_faultBoundAt S rho hn hv hrun hθ hc hW hb hsl ht hat htb
      ⟨rho.key y, (hK t ht y).1 hy⟩
  exact Compose.Growing.SleepyKernel.committee_bounds_of_count hanti
    (fun _ _ h => (Compose.Growing.mem_awakeJoined_projAC hrun).2 h) hcnt hσ hab

end Consensus.Goldilocks.Obligations.Growing

end
