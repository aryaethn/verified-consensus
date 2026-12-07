module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalCoverTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeedRows

public section

/-! # Native signed rows on the bounded final-query seed -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- Every high row signed in the seed interval names an actual held entry
below a high origin. Admission, rather than a horizon-wide quarantine premise,
keeps this interval quarantined. Honesty is read at the signing cut. -/
theorem final_seed_rows (Q : FinalQueryAt S A V cfg M) {a T : Time} {rL rO : Nat}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hTd : T ≤ Q.deadline)
    (hT : T ≤ Healing.drainTime Q.params a + 4 * Q.params.Δ) :
    ∀ y k att,
      Q.run.2.key y ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time k)) →
      Q.trace.SignAt y k att → Q.trace.time k ≤ T →
      Healing.Growing.HZ Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤ att.h →
      ∃ C s, Compose.Growing.HealedOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst rL rO C s T ∧
        ∃ E ∈ (Q.trace.state y k).fg.tree, E.root = att.T ∧
          Anc (Q.trace.HonestBlocksAt
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) E C := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨-, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  exact Generic.selected_seed_rows_of_geometry
    (heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision)
    (Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn _ Q.deadline)
    (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
    hrun.toLocalRun hac.localRun hrun.vstart hz0 hzd hsnap hTd
    (fun k hk => final_quarantine_through_drain Q ha (hk.trans hT))

end Consensus.Goldilocks.Dynasty.FinalProgress
end
