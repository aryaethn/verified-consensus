module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HealedRecord
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Read
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Record
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHealedVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Healed reads agree and only extend

After a reader's own honest post-drain update, its record and finalized block lie on
the chain of the reset's healed family (`final_healed_record_held`,
`final_healed_floor`). The family-generic read kernels then give agreement of two
such readers' confirmed reads and monotonicity of one reader's effective record. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- **Healed reads agree.** Two readers, each read at a cut after its own honest
slot-`u` update with every earlier cut at a time up to its read time `≤` deadline,
have compatible confirmed reads at any read times. -/
theorem final_healed_reads_compatible (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    {B : AsChainShape.Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    {y : Fin (Fintype.card V)} {j : Nat}
    {ell : ACLabel (goldilocksNode Q.params)} (hup : AC.UpdateAt Q.trace.projAC y j u ell)
    {i : Nat} (hji : j < i) {t : Time} (hi : ∀ m < i, Q.trace.time m ≤ t)
    (htb : t ≤ Q.deadline) (hyt : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    {y' : Fin (Fintype.card V)} {j' : Nat}
    {ell' : ACLabel (goldilocksNode Q.params)} (hup' : AC.UpdateAt Q.trace.projAC y' j' u ell')
    {i' : Nat} (hji' : j' < i') {t' : Time} (hi' : ∀ m < i', Q.trace.time m ≤ t')
    (htb' : t' ≤ Q.deadline) (hyt' : Q.run.2.key y' ∉ Q.run.2.faultyAt t') (w w' : Time) :
    Compatible (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
      ((goldilocksNode Q.params).confirmed (Q.trace.state y i).ac
        (Node.frame (Q.trace.state y i)) w)
      ((goldilocksNode Q.params).confirmed (Q.trace.state y' i').ac
        (Node.frame (Q.trace.state y' i')) w') := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun0 := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hrun := hrun0.toLocalRun
  have hac' := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac'.localRun.coherent
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  obtain ⟨-, hz0, hzd, c₀, hsnap⟩ := final_cutZ_snapshot Q
  have hΔ := Q.params.toParams.hΔ
  have ha0 : 0 ≤ a := by
    obtain ⟨_, k, _, _, _, _, hk⟩ := hreset.1
    exact hk ▸ hrun.time_nonneg k
  have hjts : Q.params.ts u ≤ Q.trace.time j := by
    have h : Q.trace.time j = Q.params.ts u + 6 * Q.params.Δ := hup.2.2.1
    rw [h]; linarith
  have hjt := hi j hji
  have ht0 : 0 ≤ t := (hrun.time_nonneg j).trans hjt
  have hat : a ≤ t := by linarith [Healing.lt_drainTime (sp := Q.params) ha0]
  have hab : a ≤ Q.deadline := by
    linarith [Healing.lt_drainTime (sp := Q.params) ha0]
  have hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a := fun D hD => by
    rcases hcover with hq | hc
    · linarith [hq D hD]
    · linarith [hc.drain_le D hD, Healing.lt_drainTime (sp := Q.params) ha0]
  have hfloor := final_reset_slot_floor Q hreset hab hqa
  have hca := Generic.selected_cutZ_lt_reset_of_geometry G src hrun hz0 hzd hsnap hreset hab
  change Healing.cutZ Q.params.toParams Q.gst < a at hca
  have hjt' := hi' j' hji'
  have ht0' : 0 ≤ t' := (hrun.time_nonneg j').trans hjt'
  have hjts' : Q.params.ts u ≤ Q.trace.time j' := by
    have h : Q.trace.time j' = Q.params.ts u + 6 * Q.params.Δ := hup'.2.2.1
    rw [h]; linarith
  have hat' : a ≤ t' := by linarith [Healing.lt_drainTime (sp := Q.params) ha0]
  exact Compose.Growing.SleepyKernel.read_compatible_with hU G
    (fun _ _ _ _ hC hC' => final_healed_compatible_of_cover Q hz0 hzd hsnap hreset hab hqa
      hfloor hcover hC hC')
    ht0 hi htb hyt ht0' hi' htb' hyt'
    (final_healed_record_held Q hreset hcover hR hgu hBs ho hta hdes hz hup hji hi htb hyt)
    (final_healed_floor Q hreset hab ht0 htb (by linarith) hi hyt)
    (final_healed_record_held Q hreset hcover hR hgu hBs ho hta hdes hz hup' hji' hi' htb' hyt')
    (final_healed_floor Q hreset hab ht0' htb' (by linarith) hi' hyt') w w'

set_option backward.isDefEq.respectTransparency false in
/-- **A healed reader's effective record only extends.** From a cut after its own
honest slot-`u` update to any later cut, every earlier cut at a time `≤ t ≤`
deadline, the reader's effective record extends. -/
theorem final_healed_effective_mono (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    {B : AsChainShape.Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    {y : Fin (Fintype.card V)} {j : Nat}
    {ell : ACLabel (goldilocksNode Q.params)} (hup : AC.UpdateAt Q.trace.projAC y j u ell)
    {n i : Nat} (hjn : j < n) (hni : n ≤ i) {t : Time} (hi : ∀ m < i, Q.trace.time m ≤ t)
    (htb : t ≤ Q.deadline) (hyt : Q.run.2.key y ∉ Q.run.2.faultyAt t) :
    Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
      ((AC.lookup (Node.frame (Q.trace.state y n)) (Q.trace.state y n).ac.latestConfirmed).getD
        (Node.frame (Q.trace.state y n)).F)
      ((AC.lookup (Node.frame (Q.trace.state y i)) (Q.trace.state y i).ac.latestConfirmed).getD
        (Node.frame (Q.trace.state y i)).F) := by
  have hji : j < i := by omega
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun0 := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hrun := hrun0.toLocalRun
  have hac' := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac'.localRun.coherent
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  obtain ⟨-, hz0, hzd, c₀, hsnap⟩ := final_cutZ_snapshot Q
  have hΔ := Q.params.toParams.hΔ
  have ha0 : 0 ≤ a := by
    obtain ⟨_, k, _, _, _, _, hk⟩ := hreset.1
    exact hk ▸ hrun.time_nonneg k
  have hjts : Q.params.ts u ≤ Q.trace.time j := by
    have h : Q.trace.time j = Q.params.ts u + 6 * Q.params.Δ := hup.2.2.1
    rw [h]; linarith
  have hjt := hi j hji
  have ht0 : 0 ≤ t := (hrun.time_nonneg j).trans hjt
  have hat : a ≤ t := by linarith [Healing.lt_drainTime (sp := Q.params) ha0]
  have hab : a ≤ Q.deadline := by
    linarith [Healing.lt_drainTime (sp := Q.params) ha0]
  have hqa : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a := fun D hD => by
    rcases hcover with hq | hc
    · linarith [hq D hD]
    · linarith [hc.drain_le D hD, Healing.lt_drainTime (sp := Q.params) ha0]
  have hfloor := final_reset_slot_floor Q hreset hab hqa
  have hca := Generic.selected_cutZ_lt_reset_of_geometry G src hrun hz0 hzd hsnap hreset hab
  change Healing.cutZ Q.params.toParams Q.gst < a at hca
  have hmono := hrun.time_mono
  have honest : ∀ m, Q.trace.time m ≤ t →
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time m) :=
    fun m hm h => hyt (Q.run.2.faultyAt_mono hm h)
  exact Compose.Growing.SleepyKernel.effective_record_mono_with hrun0 hac' hU G
    (fun _ _ _ _ hC hC' => final_healed_compatible_of_cover Q hz0 hzd hsnap hreset hab hqa
      hfloor hcover hC hC') hni ht0 hi htb hyt
    (fun m h₁ h₂ => final_healed_record_held Q hreset hcover hR hgu hBs ho hta hdes hz hup
      (by omega) (fun q hq => hi q (by omega)) htb hyt)
    (fun m h₁ h₂ => final_healed_floor Q hreset hab ht0 htb (by linarith)
      (fun q hq => hi q (by omega)) hyt)
    (fun m h₁ h₂ C s CV hw => final_healed_write_member Q hR (honest m (hi m h₂))
      ((hi m h₂).trans htb) hw
      (write_label_ge Q (hrun.time_nonneg m) (hjts.trans (hmono (by omega))) hw))

end Consensus.Goldilocks.Dynasty.FinalProgress
end
