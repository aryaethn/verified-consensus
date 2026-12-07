module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.Components
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.LockVeto
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.ExpiryFloor

public section

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- Native primitive facts discharge provenance and lock expiry; warm comparison
is needed only for the live held locks, not for all historical origins. -/
theorem final_no_veto_of_live_lock_compatibility (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    {ell : ACLabel (goldilocksNode Q.params)} (hc : Q.trace.projAC.CallAt y i ell)
    (hb : Q.trace.time i ≤ Q.deadline) {B : Blk Q.params} (hB : B ∈ ell.frame.tree)
    (hcomp : ∀ l ∈ (Q.trace.state y i).ac.locks,
      Q.params.slot (Q.trace.time i) ≤ l.slot + Q.params.k →
      ∀ L ∈ (Q.trace.state y i).fg.tree, L.root = l.block →
        Compose.Growing.OnOriginChainWithin Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) L Q.run.2.horizon →
        Compatible (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B L) :
    ¬ AC.conflictsWithLock Q.params (Q.trace.projAC.state y i).locks ell.frame
      (Q.trace.time i) B := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have facts := native_sleepy_facts S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg i)
  have hwf := AC.locksWF_state hr hac.vstart hy i
  rw [Trace.upTo_state Q.trace.projAC y (fun k hk => hac.localRun.time_mono hk.le)] at hwf
  have hstate := Compose.Growing.SleepyKernel.projAC_state_at facts.run hy
  rw [hstate] at hwf ⊢
  apply Compose.Growing.SleepyKernel.target_not_vetoed_of_live_lock_origins
    facts.run facts.coherent facts.store hy hc (hb.trans Q.deadline_bounded) hB
    (Q.trace.time i)
    (fun l hl => Compose.Growing.SleepyKernel.held_locks_on_chain facts
      (facts.run.time_nonneg i) (hb.trans Q.deadline_bounded)
      (fun k hk => facts.run.time_mono hk.le) hy hl)
  intro l hl hlive L hL hr hchain
  exact hcomp l hl (hlive.trans (hwf.cap hl)) L hL hr hchain

end Consensus.Goldilocks.Dynasty.FinalProgress

end
