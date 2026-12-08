module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSync
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeCatchRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.PrefixWindow
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.CatchProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedReaderCarrier
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockValidity
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceInput
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockInput
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run

public section

/-! # Native AC contracts on the honest read prefix -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

theorem nativeACTrace_init_committeeStart (hv : rho.ExecutionValid) :
    (nativeACTrace S epochOf rho hn).init =
      AC.committeeStart (S.params (pubOf E) hn).genesisRoot (voteK S epochOf rho) := by
  classical
  funext y
  obtain ⟨m, hm⟩ := nativeACTrace_voteStart S epochOf rho hn y
  have hgate := nativeACTrace_init_gate S epochOf rho hn hv y
  rw [hm] at hgate ⊢
  have heq : m = fun s => decide (y ∈ (voteK S epochOf rho).committee s) := by
    funext s
    exact Bool.eq_iff_iff.mpr (by simpa using hgate s)
  rw [heq]
  rfl

/-- Restrict native frames directly to the prefix's holdings; no global-universe
AC run is substituted for the local-universe contract. -/
theorem projectedTrace_acRun_upTo (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {d : Time} (hd0 : 0 ≤ d) :
    AC.ACRun (NodeAsChainShape.CanonicalTrace.runProposer rho hn)
      ((projectedTrace S epochOf rho hn).projAC.upTo d)
      {y | rho.key y ∉ rho.faultyAt d}
      (((projectedTrace S epochOf rho hn).upTo d).HonestBlocks
        {y | rho.key y ∉ rho.faultyAt d})
      (AC.committeeStart (S.params (pubOf E) hn).genesisRoot (voteK S epochOf rho)) := by
  classical
  let tr := projectedTrace S epochOf rho hn
  let H : Time → Set (Fin (Fintype.card V)) := fun t => {y | rho.key y ∉ rho.faultyAt t}
  let U := (tr.upTo d).HonestBlocks (H d)
  let Hcut : Time → Set (Fin (Fintype.card V)) := fun t => if t ≤ d then H d else ∅
  have hg := Dynasty.projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hm : Monotone tr.time := hg.localRun.time_mono
  have hco : Coherent U := hg.localRun.coherent.mono
    (RunTrace.honestBlocks_upTo_subset hm hd0)
  have hcut : ∀ {y t}, y ∈ Hcut t → t ≤ d ∧ y ∈ H d := by
    intro y t hy
    by_cases ht : t ≤ d
    · exact ⟨ht, by simpa only [Hcut, ite_eq_left ht] using hy⟩
    · simp only [Hcut, ite_eq_right ht, Set.mem_empty_iff_false] at hy
  have hlocal := nativeACTrace_localRun S epochOf rho hn hv Hcut U
    (by
      intro t u htu y hy
      obtain ⟨hud, hy⟩ := hcut hy
      simpa only [Hcut, ite_eq_left (htu.trans hud)] using hy)
    hco
    (by
      intro y t hy hf
      obtain ⟨htd, hy⟩ := hcut hy
      exact hy (rho.faultyAt_mono htd hf))
    (by
      intro y k hy B hB
      obtain ⟨_, hy⟩ := hcut hy
      refine ⟨y, hy, 0, ?_⟩
      change B ∈ ((projectedTrace S epochOf rho hn).state y 0).fg.tree
      rw [projectedTrace_state, project_eq]
      exact hB)
    (by
      intro y k hy B hB
      obtain ⟨hkd, hy⟩ := hcut hy
      have hkd' : tr.time k ≤ d := by
        simpa only [tr, projectedTrace_time, nativeACTrace_time_eq] using hkd
      refine ⟨y, hy, k, ?_⟩
      rw [Trace.upTo_state tr y (fun q hq => (hm hq.le).trans hkd')]
      rw [projectedTrace_state, project_eq]
      exact hB)
    (fun _ _ _ _ hc B hB => nativeACTrace_block_payload_valid S epochOf rho hn hv hc B hB)
  have hp := hlocal.upTo hd0
  have hr := hg.upTo hd0
  have hc : Hcut d = H d := by simp only [Hcut, ite_eq_left le_rfl]
  rw [hc] at hp
  rw [projectedTrace_projAC] at hr ⊢
  rw [← nativeACTrace_init_committeeStart S epochOf rho hn hv]
  exact ⟨hp, hr.honest, hr.vstart⟩

theorem projectedTrace_sync_window_before (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g d : Time} (hnet : rho.log.PSync rho.point g)
    (hd0 : 0 ≤ d) (hd : d ≤ rho.horizon) :
    SyncACWindowBefore {y | rho.key y ∉ rho.faultyAt d}
      (((projectedTrace S epochOf rho hn).upTo d).HonestBlocks
        {y | rho.key y ∉ rho.faultyAt d}) (AC.gbar g) d
      ((projectedTrace S epochOf rho hn).projAC.upTo d) := by
  have hm : Monotone (projectedTrace S epochOf rho hn).time := by
    intro i j hij
    simp only [projectedTrace_time]
    exact nativeTrace_time_mono S epochOf rho hn hv hij
  apply syncACAt_window_before (H := fun t => {y | rho.key y ∉ rho.faultyAt t}) hm
    (fun _ _ htu _ hy hf => hy (rho.faultyAt_mono htu hf)) _ hd0
  have hs := nativeACTrace_syncACAt S epochOf rho hn hv hcol hnet
  rw [← projectedTrace_projAC] at hs
  constructor
  · intro x i m hx hi hgi hid y j ℓ hy hj ht
    exact hs.1 x i m hx hi ((le_max_left g 0).trans hgi) (hid.trans hd) y j ℓ hy hj ht
  · intro x i B hx hi hgi hid y j ℓ hy hj ht hF
    exact hs.2 x i B hx hi ((le_max_left g 0).trans hgi) (hid.trans hd) y j ℓ hy hj ht hF

theorem projectedTrace_catch_window_before (hv : rho.ExecutionValid)
    (hcol : ¬ rho.HashCollision) {g d : Time} (hnet : rho.log.PSync rho.point g)
    (hawake : ∀ v u, max g 0 ≤ u → u ≤ rho.horizon →
      u ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt u → E.awake v u = true)
    (hd0 : 0 ≤ d) :
    CatchACWindowBefore ((projectedTrace S epochOf rho hn).projAC.upTo d)
      {y | rho.key y ∉ rho.faultyAt d}
      (((projectedTrace S epochOf rho hn).upTo d).HonestBlocks
        {y | rho.key y ∉ rho.faultyAt d}) (AC.gbar g)
      (2 * (S.params (pubOf E) hn).Δ) d := by
  let tr := projectedTrace S epochOf rho hn
  let H : Time → Set (Fin (Fintype.card V)) := fun t => {y | rho.key y ∉ rho.faultyAt t}
  have hr := Dynasty.projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hm : Monotone tr.time := hr.localRun.time_mono
  have ha : Antitone H := hr.localRun.antitone
  apply catchAC_window_before hm ha _ hd0
  intro x i B hx hi hit y j ℓ hy hj hjt hF
  apply acCatchAt_of_trace ha hm (g := g) (κ := 2 * (S.params (pubOf E) hn).Δ)
    (hc := projectedTrace_catchRun S epochOf rho hn hv hcol hnet hawake)
    (hx := hx) (hi := hi) (hit := hit) (hy := hy) (hj := hj) (hjt := hjt) (hF := hF)
  · intro y i j hy hij
    have hF := nativeTrace_finalized_anc S epochOf rho hn y hij
    rw [projectedTrace_state, projectedTrace_state, project_eq, project_eq]
    apply hF.mono
    exact nativeTrace_tree_in_honestBlocksAt S epochOf rho hn hv tr
      (funext (projectedTrace_time S epochOf rho hn))
      (fun y k => by rw [projectedTrace_state, project_eq]) H y j
      (by simpa only [tr, projectedTrace_time] using hy)
  · intro y i ℓ B hy hc hb
    obtain ⟨q, hq, hac⟩ := nativeTrace_block_prev S epochOf rho hn
      ((nativeACTrace_callAt S epochOf rho hn _ _ _).mp
        (by simpa only [tr, projectedTrace_projAC] using Compose.projAC_callAt.mpr hc)) hb
    have hac' : tr.AcceptAt y q B := (projectedTrace_callAt S epochOf rho hn _ _ _).mpr hac
    have ht := (projectedTrace_acceptance_nativeAC_next S epochOf rho hn hac').2
    refine ⟨q, hq, hac', ?_⟩
    simpa only [tr, hq, nativeACTrace_time_eq, projectedTrace_time] using ht.symm
  · intro y i B hy hac
    obtain ⟨ℓ, hc, hb⟩ := (projectedTrace_acceptance_nativeAC_next S epochOf rho hn hac).1
    refine ⟨ℓ, Compose.projAC_callAt.mp ?_, hb, ?_⟩
    · simpa only [tr, projectedTrace_projAC] using hc
    · have ht := (projectedTrace_acceptance_nativeAC_next S epochOf rho hn hac).2
      simpa only [tr, nativeACTrace_time_eq, projectedTrace_time] using ht
  · intro y i ℓ hy hc
    rw [projectedTrace_projAC] at hc
    rw [nativeACTrace_frame_eq S epochOf rho hn hc, projectedTrace_state, project_eq]
    rfl

end Consensus.Goldilocks.Dynasty.Simulation

end
