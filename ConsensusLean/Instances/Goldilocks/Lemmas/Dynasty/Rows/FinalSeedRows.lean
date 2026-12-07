module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalCoverTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.SelectedDomain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeedRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeedHeld
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalClientInputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalService
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native signed rows on the bounded final-query seed -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- High held rows retain an actual earlier healed writer through the query
deadline. Only the seed interval needs quarantine; later rows use live locks
and strictly earlier cache rows in the shared provenance induction. -/
theorem final_high_row_member (Q : HealthyQueryAt S A V cfg M cap) {a T d : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hT : T ≤ Healing.drainTime Q.params a + 4 * Q.params.Δ)
    (hdrain : Healing.drainTime Q.params a ≤ T)
    (hd : 0 ≤ d) (hdb : d ≤ Q.deadline)
    (hzd : Healing.cutZ Q.params.toParams Q.gst ≤ d)
    {y : Fin Q.params.n} {i : Nat} (hi : ∀ q < i, Q.trace.time q ≤ d)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt d)
    {X : Blk Q.params} (hX : X ∈ (Q.trace.state y i).fg.tree)
    {att : FG.Att Q.params.n} (haX : att ∈ X.fgPayload)
    (hav : Q.run.2.key att.val ∉ Q.run.2.faultyAt d)
    (hah : Healing.Growing.HZ Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤ att.h) :
    ∃ m < i, Q.trace.AcceptAt y m X ∧ ∃ k < m, Q.trace.SignAt att.val k att ∧
      ∃ D, (∃ q ≤ k, D ∈ (Q.trace.state att.val q).fg.tree ∧
        ((Q.trace.state att.val q).fg.σ D.root).Th = att.T) ∧
      ∃ w < k, ∃ C l O OV,
        Compose.Growing.HealedOrigin Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
          (Healing.Growing.healedLockFloor Q.params a)
          (Healing.Growing.healedOriginFloor Q.params a) C l (Q.trace.time w) ∧
        (∃ z, Q.run.2.key z ∉ Q.run.2.faultyAt d ∧
          Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time w) ∧
          (AC.ResultAt Q.trace.projAC z w l O OV ∨
            AC.OptimisticLockAt Q.trace.projAC z w l O OV)) ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) D C ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) C O := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨-, hz0, -, c, hsnap⟩ := final_cutZ_snapshot Q
  exact native_high_row_member S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
    Q.observationBudget.1 Q.gst _ _ _ _ _ _ hrun.toLocalRun
    (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
    _ hac.localRun hrun.vstart a T d c hd (hdb.trans Q.deadline_bounded) hzd hz0 hsnap
    (fun k hk => final_quarantine_through_drain Q ha (hk.trans hT)) hdrain
    y i hi hy X hX att haX hav hah

set_option backward.isDefEq.respectTransparency false in
/-- Native seed rows retain a strictly earlier origin written by the signer.
Thus a signer honest at a later observation is also the origin's honest writer. -/
theorem final_seed_causal_rows (Q : HealthyQueryAt S A V cfg M cap) {a T : Time}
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
      ∃ q < k, ∃ C s, Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst y q s C ∧
        ∃ E ∈ (Q.trace.state y q).fg.tree, E.root = att.T ∧
          Anc (Q.trace.HonestBlocksAt
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) E C := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨-, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  exact Generic.selected_seed_causal_rows_of_geometry
    (heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision)
    (Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn _ Q.deadline)
    (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
    hrun.toLocalRun hac.localRun hrun.vstart hz0 hzd hsnap hTd
    (fun k hk => final_quarantine_through_drain Q ha (hk.trans hT))

set_option backward.isDefEq.respectTransparency false in
/-- Every high row signed in the seed interval names an actual held entry
below a high origin. Admission, rather than a horizon-wide quarantine premise,
keeps this interval quarantined. Honesty is read at the signing cut. -/
theorem final_seed_rows (Q : HealthyQueryAt S A V cfg M cap) {a T : Time} {rL rO : Nat}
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
  intro y k att hy hs hkT hh
  obtain ⟨q, hqk, C, s, ho, E, hE, hEr, hEC⟩ :=
    final_seed_causal_rows Q ha hTd hT y k att hy hs hkT hh
  exact ⟨C, s, .of_high ((hrun.time_mono hqk.le).trans hkT) ho, E,
    (heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision).tree_mono
      y k (Q.trace.time k) (hrun.time_nonneg k) (hkT.trans hTd)
      (fun _ h => hrun.time_mono h.le) (hrun.antitone (le_max_right _ _) hy) q hqk.le hE,
    hEr, hEC⟩

set_option backward.isDefEq.respectTransparency false in
/-- The reset supplies one fixed high origin held at every later guarded call.
Only the reset must lie inside quarantine; the recipient may be anywhere up to
the final-query deadline and is charged honesty at its own call. -/
theorem final_seed_held (Q : HealthyQueryAt S A V cfg M cap) {a T : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (haT : a ≤ T) (hTd : T ≤ Q.deadline) :
    ∃ x r m O, Healing.Growing.HighOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x r m O ∧
      Q.trace.time r ≤ a ∧ m ≤ Q.params.slot a ∧
      ∀ y j (ell : ACLabel (goldilocksNode Q.params)),
        Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
        Q.trace.projAC.CallAt y j ell → a + Q.params.Δ ≤ Q.trace.time j →
        Q.trace.time j ≤ T → Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) ell.frame.F O →
        O ∈ ell.frame.tree := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨-, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  obtain ⟨_, hnet, hboot, _, _, _, hnr, _⟩ := final_native_regime Q le_rfl
  have ha0 : 0 ≤ a := by
    obtain ⟨_, k, _, _, _, _, ht⟩ := ha.1
    exact ht ▸ hrun.time_nonneg k
  have hqa := final_quarantine_through_drain Q ha
    ((Healing.lt_drainTime (sp := Q.params) ha0).le.trans
      (le_add_of_nonneg_right (by linarith [Q.params.toParams.hΔ])))
  obtain ⟨x, r, m, O, ho, hr, hm, held⟩ := Generic.selected_reset_seed_held_at_call
    (heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision)
    (Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn _ Q.deadline)
    (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
    hrun.toLocalRun hac hz0 hzd hsnap ha (haT.trans hTd) hqa
    (final_syncACAt Q le_rfl) (by
    intro y k hy hkb hr
    have hnext : AC.gbar Q.gst < Q.params.ts (Q.params.slot (AC.gbar Q.gst) + 1 : Nat) := by
      exact not_le.mp ((AC.ts_le_iff_le_slot Q.params (AC.gbar_nonneg Q.gst)
        ((Q.params.slot (AC.gbar Q.gst) + 1 : Nat) : Int)).not.mpr (by push_cast; omega))
    exact (hnr y k hy hr hkb).trans hnext.le) (by
    intro x q D hx hq hqt y i ell hy hc hgt hF
    exact Simulation.projectedTrace_historical_ac_catch S policy Q.run.2 Q.hn Q.valid
      Q.noCollision hnet hboot hx hq hqt hy hc hgt hF)
  exact ⟨x, r, m, O, ho, hr, hm, fun y j ell hy hc haj hjT hF =>
    held y j ell hy hc haj (hjT.trans hTd) hF⟩

end Consensus.Goldilocks.Dynasty.FinalProgress
end
