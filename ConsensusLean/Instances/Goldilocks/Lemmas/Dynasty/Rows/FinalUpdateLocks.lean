module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalUnanimousFloor
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativePostDrainNext
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.CallLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedOriginSupport
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Live locks at the update of a unanimous slot, natively

At the honest update tick `ts u + 6Δ` of a unanimous slot `u` after the drain, every
normalized live lock compares with the unanimous head. A clean source of a label up to `u`
is a healed lock source, below the head; an optimistic source of label `u + 1` has an
honest supporter whose slot-`(u + 1)` vote extends the head. -/

public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- **An optimistic write of the slot after a unanimous slot compares with its head.** For a
reset `a` before slot `u + 1` in quarantine or under the high-source cover, an honest bounded
optimistic write of label `u + 1` has an honest supporter whose slot-`(u + 1)` vote extends the
written block and, by the next-slot extension, the unanimous head `B`. -/
theorem final_next_optimistic_compatible (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} (has : Q.params.slot a < u + 1)
    {B : Blk Q.params}
    (hBU : B ∈ Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
    (hBs : B.slot = u)
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = B.root)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    {x : Fin (Fintype.card V)} {r : Nat} {D : Blk Q.params} {CV : Set (AC.Vote _)}
    (hx : Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time r))
    (hrb : Q.trace.time r ≤ Q.deadline)
    (hop : AC.OptimisticLockAt Q.trace.projAC x r (u + 1) D CV) :
    Compatible (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) D B := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hU := hac.localRun.coherent
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.deadline
  have hK := native_committeeFacts S policy Q.run.2 Q.hn Q.valid Q.noCollision
  obtain ⟨hpos, -⟩ := final_cutZ_snapshot Q
  have hsucc := AC.ts_succ u (sp := Q.params)
  have hstart : Q.params.ts (u + 1 : Nat) ≤ Q.trace.time r := by
    obtain ⟨-, -, -, hsl, -⟩ := id hop
    exact (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg r) _).mpr
      (by exact_mod_cast (show Q.params.slot (Q.trace.time r) = u + 1 from hsl).ge)
  obtain ⟨-, -, -, -, -, hcs, -, -⟩ := final_native_regime Q hrb
  have hf := hcs _ (hrun.time_nonneg r) le_rfl (u + 1) (by linarith) hstart
  obtain ⟨z, q, e, hz, hqb, hv, hes, hDe⟩ := Generic.selected_optimistic_supporter_geometry
    src hrun hac hK hpos hx hrb hf hop
  obtain ⟨Hd, hHd, he, hDH⟩ := hDe
  obtain ⟨Hd', hHd', he', hBH⟩ := final_post_drain_next_votes_extend Q le_rfl hBU hBs hgu
    (by linarith) hun hreset hcover has z q e hz hv hqb hes
  obtain rfl : Hd' = Hd := hU.1 hHd' hHd (he'.trans he.symm)
  exact AC.anc_total hU hDH hBH

set_option backward.isDefEq.respectTransparency false in
/-- **Live locks at the update compare with the unanimous head.** For a reset `a` in
quarantine or under the high-source cover, a unanimous slot `u` after its drain and an honest
update of slot `u` by the deadline, every normalized live lock of the update compares with the
unanimous head `B`. -/
theorem final_update_live_locks_compatible (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    {B : Blk Q.params}
    (hBU : B ∈ Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
    (hBs : B.slot = u)
    (hun : ∀ y j e, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j) →
      AC.VoteAt Q.trace.projAC y j e → Q.trace.time j ≤ Q.deadline →
      e.msg.slot = u → e.msg.head = B.root)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline)
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)}
    (hup : AC.UpdateAt Q.trace.projAC y j u ell) :
    ∀ L ∈ AC.liveLockBlocks Q.params (Q.trace.projAC.state y j).locks ell.frame
        (Q.trace.time j),
      Compatible (Q.trace.HonestBlocksAt
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) L B := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  have hrun := (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision).toLocalRun
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have htj : Q.trace.time j = Q.params.ts u + 6 * Q.params.Δ := hup.2.2.1
  have hsucc := AC.ts_succ u (sp := Q.params)
  -- the reset is before the drain, hence before slot `u`
  have ha0 : 0 ≤ a := by
    obtain ⟨⟨_, k, _, _, _, _, hk⟩, _⟩ := hreset
    exact hk ▸ hrun.time_nonneg k
  have had : a ≤ Q.deadline := by
    have := Healing.lt_drainTime (sp := Q.params) ha0
    linarith
  have has : Q.params.slot a < u + 1 := by
    rw [Healing.drainTime_eq] at hR
    have := (AC.ts_le_iff Q.params).mp hR
    push_cast at this
    omega
  have hm : ∀ {r}, r < j → Q.trace.time r ≤ Q.deadline := fun hrj =>
    (hrun.time_mono hrj.le).trans (htj ▸ hTb)
  refine Healing.Growing.ResetPremisesUpTo.call_locks_compatible_of_sources_atWith hac hy hup.1
    (hR.trans (by rw [htj]; linarith)) htj.le ?_ ?_
  · -- a clean source of a label up to `u` is a healed lock source
    intro r hrj s D hyr horig hs hsu
    exact Or.inl (final_healed_below_unanimous Q hcover hreset had hBU hun hgu (by linarith)
      (Compose.Growing.HealedOrigin.of_lock hs
        (Compose.Growing.lockWithin_iff.2 ⟨y, r, hyr, hm hrj, horig⟩)) (by omega))
  · -- an optimistic source of label `u + 1` has a supporter extending `B`
    intro r hrj D CV hop
    exact final_next_optimistic_compatible Q hreset hcover has hBU hBs hun hgu
      (hrun.antitone (hrun.time_mono hrj.le) hy) (hm hrj) hop

end Consensus.Goldilocks.Dynasty.FinalProgress
end
