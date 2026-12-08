module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HealedRecord
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWindow
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.ReadRecord
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalCoverTiming
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalSourceCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.CommitteeBounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Joined
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativePrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRenewalUpdate
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTickPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Healthy inclusion of a post-drain proposal

On a healthy query, the own proposal `B` of a drained slot `u` is below the confirmed read
of every reader ready at a time `t ≥ t_u + 6Δ` within the query's deadline, at the cut
after `t` (`healthy_include_at`). The reader's own slot-`u` update puts `B` below its
effective record (`final_healed_record_interval`), and the read equals that record
(`final_healed_read_eq_record`: `read_eq_record_at_with` with the healed record arms
`final_healed_record_sources`). -/

public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- Every reset of a healthy query drains before the query: the heal margin pays the reset
envelope, the signing gap and the drain `2k + 5` slots. -/
theorem healthy_drain_le_query (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a) :
    Healing.drainTime Q.params a ≤ Q.query := by
  obtain ⟨_, k, _, _, _, _, hk⟩ := ha.1
  have ha0 : 0 ≤ a := hk ▸ Simulation.projectedTrace_time_nonneg S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid k
  have henv := final_reset_envelope Q ha
  have hslot : Q.params.ts (Q.params.slot a) ≤ a :=
    (AC.ts_le_iff_le_slot Q.params ha0 (Q.params.slot a)).2 le_rfl
  have hm := Q.mature
  change max Q.gst 0 + ((19 + healMargin S A Q.index : Nat) : Time) *
    Q.run.1.ΔAC ≤ Q.query at hm
  rw [Healing.drainTime_eq]
  have hkk : Q.params.k = S.k := rfl
  rw [hkk]
  change a ≤ max Q.gst 0 + 19 * Q.run.1.ΔAC + 1 +
    (Obligations.healthyResetCoeff S Q.index.1 : Time) * Q.run.1.ΔAC +
      4 * (A.signGap : Time) * Q.run.1.ΔAC at henv
  simp only [AC.ACParams.ts] at hslot ⊢
  rw [Obligations.healMargin_val] at hm
  rw [Obligations.healthyResetCoeff_val] at henv
  have hδ : 3 ≤ S.δt := by have := Obligations.signGap_δt A; omega
  have hΔ : (1 : Time) ≤ Q.run.1.ΔAC := Q.run.1.ΔAC_pos
  have hd : (Q.params.Δ : Time) = Q.run.1.ΔAC := rfl
  rw [hd] at hslot ⊢
  push_cast at hm henv hslot ⊢
  have hk' : (0 : Time) ≤ S.k := Nat.cast_nonneg _
  have hδ' : (3 : Time) ≤ S.δt := by exact_mod_cast hδ
  have hx : (0 : Time) ≤ (Q.index.1 : Nat) := Nat.cast_nonneg _
  have hG : (0 : Time) ≤ A.signGap := Nat.cast_nonneg _
  nlinarith

set_option backward.isDefEq.respectTransparency false in
/-- **Healed read equality.** After the reader's own honest slot-`u` update at cut `j₀`, its
read at a later read point `(i, t)` with `t_u + 6Δ ≤ t ≤ deadline`, where it is ready with
catch-up `c ≥ 8Δ − 1`, is its effective record. -/
theorem final_healed_read_eq_record (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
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
    {y : Fin (Fintype.card V)} {j₀ : Nat} {ell : ACLabel (goldilocksNode Q.params)}
    (hup : AC.UpdateAt Q.trace.projAC y j₀ u ell) {i : Nat} (hj₀i : j₀ < i) {t c : Time}
    (hrp : Regimes.ReadPoint Q.trace i t)
    (hmargin : Q.params.ts u + 6 * Q.params.Δ ≤ t) (htb : t ≤ Q.deadline)
    (hc : 8 * Q.params.Δ ≤ c + 1) (hready : Q.run.2.point.Ready c (Q.run.2.key y) t) :
    Regimes.readAfter Q.trace y i t =
      (AC.lookup (Node.frame (Q.trace.state y i)) (Q.trace.state y i).ac.latestConfirmed).getD
        (Q.trace.state y i).fg.F := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun0 := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hmono := hrun0.toLocalRun.time_mono
  have hΔ := Q.params.toParams.hΔ
  have hg0 := AC.gbar_nonneg Q.gst
  have htsu0 : 0 ≤ Q.params.ts u := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hth : t ≤ Q.run.2.horizon := htb.trans Q.deadline_bounded
  have hyt : Q.run.2.key y ∉ Q.run.2.faultyAt t := hready.1
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  obtain ⟨_, hnet, hboot, -⟩ := final_native_regime Q htb
  obtain ⟨-, hz0, hzd, c₀, hsnap⟩ := final_cutZ_snapshot Q
  have ha0 : 0 ≤ a := by
    obtain ⟨_, k', _, _, _, _, hk'⟩ := hreset.1
    exact hk' ▸ hrun0.toLocalRun.time_nonneg k'
  have hzu : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u := by
    have hca := Generic.selected_cutZ_lt_reset_of_geometry G src hrun0.toLocalRun hz0 hzd hsnap
      hreset (by linarith [Healing.lt_drainTime (sp := Q.params) ha0])
    have := Healing.lt_drainTime (sp := Q.params) ha0
    change Healing.cutZ Q.params.toParams Q.gst < a at hca
    linarith
  obtain ⟨hw, hjoin⟩ := native_ready_joined S policy Q.run.2 Q.hn Q.valid Q.noCollision ht0 hth
    hc hready
  have hsync := Simulation.projectedTrace_sync_window_before S policy Q.run.2 Q.hn Q.valid
    Q.noCollision hnet ht0 hth
  have hcatch := Simulation.projectedTrace_catch_window_before S policy Q.run.2 Q.hn Q.valid
    Q.noCollision hnet hboot ht0
  -- the latest-view slot is at least `u`
  set Lz := (AC.latestView Q.params (Q.trace.state y i).ac (Node.frame (Q.trace.state y i)) t).2
    with hLz
  have hslot : ((u : Int) + 1) ≤ Q.params.slot t := by
    apply (AC.ts_le_iff_le_slot Q.params ht0 ((u : Int) + 1)).1
    simp only [AC.ACParams.ts] at hmargin ⊢
    linarith
  have huL : (u : Int) ≤ Lz := by
    rw [hLz]
    simp only [AC.latestView]
    split_ifs <;> omega
  have hL : ((Lz.toNat : Nat) : Int) = Lz := Int.toNat_of_nonneg (by omega)
  exact Compose.Growing.SleepyKernel.read_eq_record_at_with hrun0
    (Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn Q.valid _ _ _) hac G src
    ht0 htb hyt hrp hw hjoin
    (fun j' ⟨x, due, hg⟩ => Simulation.projectedTrace_tick_first_call S policy Q.run.2 Q.hn
      Q.valid _ _ hg ((projectedTrace_joined_iff S policy Q.run.2 Q.hn Q.valid y t).mp hjoin))
    hsync hcatch hL (by
      have h := (AC.ts_le_iff Q.params).2 (show (u : Int) ≤ (Lz.toNat : Nat) by omega)
      linarith)
    (fun R hRl => final_healed_record_sources Q hreset hcover hR hgu hBs ho hta hdes hz hup hj₀i
      hrp.1 htb hyt hL hRl)
    (native_committeeFacts S policy Q.run.2 Q.hn Q.valid Q.noCollision)
    (show u ≤ Lz.toNat by omega) (final_committee_bounds Q le_rfl hzu)

set_option backward.isDefEq.respectTransparency false in
/-- **Healthy inclusion.** The own proposal `B` of a drained slot `u` is below the read, at
the cut after `t`, of every reader ready at `t` with `t_u + 6Δ ≤ t ≤ deadline`. -/
theorem healthy_include_at (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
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
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    (hmargin : Q.params.ts u + 6 * Q.params.Δ ≤ t) (htb : t ≤ Q.deadline)
    (hready : Q.run.2.point.Ready Q.duration (Q.run.2.key y) t)
    (hj : Regimes.CutAfter Q.trace j t) :
    Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B
      (Regimes.readAfter Q.trace y j t) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun0 := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hmono := hrun0.toLocalRun.time_mono
  have hΔ := Q.params.toParams.hΔ
  have hg0 := AC.gbar_nonneg Q.gst
  have htsu0 : 0 ≤ Q.params.ts u := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hth : t ≤ Q.run.2.horizon := htb.trans Q.deadline_bounded
  have hyt : Q.run.2.key y ∉ Q.run.2.faultyAt t := hready.1
  obtain ⟨_, -, -, hawake, _⟩ := final_native_regime Q htb
  -- the reader's own update of slot `u`
  have hyu : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.params.ts u + 6 * Q.params.Δ) :=
    fun hf => hyt (Q.run.2.faultyAt_mono hmargin hf)
  obtain ⟨j₀, ell, hup⟩ := Simulation.projectedTrace_update_of_awake S policy Q.run.2 Q.hn
    Q.valid Q.noCollision (b := AC.gbar Q.gst) hyu (by linarith) (fun s hgs hst =>
      hawake y s (fun hf => hyu (Q.run.2.faultyAt_mono hst hf)) hgs (hst.trans hmargin))
  have hj₀t : Q.trace.time j₀ = Q.params.ts u + 6 * Q.params.Δ := hup.2.2.1
  have hj₀j : j₀ < j := by
    by_contra hh
    have := hmono (Nat.le_of_not_lt hh)
    linarith [hj.2]
  have hc8 : 8 * Q.params.Δ ≤ Q.duration + 1 := by
    change 8 * Q.run.1.ΔAC ≤ 19 * Q.run.1.ΔAC + 1
    linarith [Q.run.1.ΔAC_pos]
  rw [final_healed_read_eq_record Q hreset hcover hR hgu hBs ho hta hdes hz hup hj₀j
    ⟨hj.1, hj.2.le⟩ hmargin htb hc8 hready]
  exact final_healed_record_interval Q hreset hcover hR hgu hBs ho hta hdes hz hup hj₀j
    hj.1 htb hyt

end Consensus.Goldilocks.Dynasty.FinalProgress
end
