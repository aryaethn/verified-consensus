module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativePrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.PrefixDriven
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.DeclaredVoteTransfer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

set_option backward.isDefEq.respectTransparency false in
/-- Declared support at a native cast is backed by an admitted committee vote,
including support retained in the intermediate read point. -/
theorem projectedTrace_committeeT (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision) :
    AC.CommitteeTAt (voteK S epochOf rho) (projectedTrace S epochOf rho hn).projAC
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) := by
  let tr := projectedTrace S epochOf rho hn
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  intro y i ell e hy hc m v hvote
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  have hcU := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hb : ∀ k < i + 1, tr.time k ≤ tr.time i := fun k hk =>
    hac.localRun.time_mono (Nat.lt_succ_iff.mp hk)
  have hpool : ∀ k, ∀ w ∈ e.readPoint.pool k, w.slot = k := fun k w hw =>
    AC.state_pool_slotU _ hr.localRun.toU hr.vstart hy (i + 1) k w
      (AC.readPoint_poolU hr.localRun.toU hy hcU hw).1
  have hmem : ∀ w ∈ e.readPoint.pool v.slot, w.val = v.val →
      v.val ∈ (voteK S epochOf rho).committee v.slot := by
    intro w hw hwv
    have hp := (AC.readPoint_poolU hr.localRun.toU hy hcU hw).1
    change w ∈ ((tr.projAC.upTo (tr.time i)).state y (i + 1)).pool v.slot at hp
    rw [Trace.upTo_state tr.projAC y hb] at hp
    rw [projectedTrace_projAC] at hp
    exact hwv ▸ nativeACTrace_pool_member S epochOf rho hn hv y (i + 1) v.slot w hp
  rcases AC.merged_declared_backing_at_vote_slot hpool hvote with h | ⟨w, hw, -, -, -, hwv, -⟩
  · exact hmem v h rfl
  · exact hmem w hw hwv

set_option backward.isDefEq.respectTransparency false in
/-- Native prefix execution, delivery and catch-up supply the stock healthy
base. Wakefulness and the fault/committee budgets are regime assumptions. -/
theorem projectedTrace_healthyBaseUpTo (hv : rho.ExecutionValid) (hcol : ¬ rho.HashCollision)
    {g d : Time} (hnet : rho.log.PSync rho.point g) (hd0 : 0 ≤ d) (hd : d ≤ rho.horizon)
    (hboot : ∀ v u, max g 0 ≤ u → u ≤ rho.horizon →
      u ≤ max g 0 + E.ΔAC - 1 → v ∉ rho.faultyAt u → E.awake v u = true)
    (hawake : ∀ y, rho.key y ∉ rho.faultyAt d → ∀ t, AC.gbar g ≤ t → t ≤ d →
      (projectedTrace S epochOf rho hn).awake y t)
    (hf : 3 * ({y | rho.key y ∉ rho.faultyAt d}ᶜ : Set (Fin (Fintype.card V))).ncard ≤
      Fintype.card V - 1)
    (hcs : ∀ s : Nat, AC.gbar g ≤ (S.params (pubOf E) hn).ts s →
      (S.params (pubOf E) hn).ts s ≤ d →
      2 * ((voteK S epochOf rho).committee s ∩ {y | rho.key y ∉ rho.faultyAt d}ᶜ).ncard <
        (S.params (pubOf E) hn).committeeSize) :
    AC.HealthyBaseUpTo (voteK S epochOf rho) ((projectedTrace S epochOf rho hn).projAC.upTo d)
      {y | rho.key y ∉ rho.faultyAt d}
      (((projectedTrace S epochOf rho hn).upTo d).HonestBlocks
        {y | rho.key y ∉ rho.faultyAt d})
      (NodeAsChainShape.CanonicalTrace.runProposer rho hn) g d := by
  have hac := projectedTrace_acRun S epochOf rho hn hv rfl hcol
  have hP : AC.CommitteePAt (voteK S epochOf rho) (projectedTrace S epochOf rho hn).projAC
      (fun t => {y | rho.key y ∉ rho.faultyAt t}) := by
    rw [projectedTrace_projAC]
    refine ⟨?_, ?_⟩
    · intro t y hy i hb s v hp
      exact nativeACTrace_pool_member S epochOf rho hn hv y i s v hp
    · intro y i ell A hy hp s v hvp
      have hr := hac.localRun
      rw [projectedTrace_projAC] at hr
      have hr' := hr.upTo (hr.time_nonneg i)
      have hp' := (AC.upTo_optimisticPoint hr.time_mono).mpr ⟨le_rfl, hp⟩
      have hpost := AC.optimisticPoint_pool_postU hr'.toU hy hp' s hvp
      rw [Trace.upTo_state _ y (i := i + 1)
        (fun k hk => hr.time_mono (Nat.le_of_lt_succ hk))] at hpost
      exact nativeACTrace_pool_member S epochOf rho hn hv y (i + 1) s v hpost
  refine ⟨projectedTrace_acRun_upTo S epochOf rho hn hv hcol hd0,
    projectedTrace_driven_at S epochOf rho hn hv hcol d,
    projectedTrace_sync_window_before S epochOf rho hn hv hcol hnet hd0 hd,
    projectedTrace_catch_window_before S epochOf rho hn hv hcol hnet hboot hd0,
    ?_, hf, voteK_ncard S epochOf rho hn hv,
    AC.CommitteePAt.upTo hac.localRun.time_mono hac.localRun.antitone hP d,
    AC.CommitteeTAt.upTo hac.localRun.antitone
      (projectedTrace_committeeT S epochOf rho hn hv hcol) d, hcs⟩
  intro y hy t hgt htd
  exact (Trace.upTo_awake _ y t).mpr ⟨hawake y hy t hgt htd, htd⟩

end Consensus.Goldilocks.Dynasty.Simulation

end
