module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalSeedCore
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalClientInputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.SourceLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.SelectedDomainReceipts
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.CatchProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Weighted.SelectedCounts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.SeedCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.FrontierBounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Frontier
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VoteFrozen
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The native high-source cover of a final query

After the deep quarantine, the reset's healed family satisfies S1 and S2 through
the query deadline: the selected finite frontier induction runs from the native
hand-over core, with the native service, committee counts, drained live locks
and seeded vote frame. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- The strict writer cut of a held row precedes the vote's label. The native
selected-group timing excludes a same-slot optimistic writer. -/
private theorem final_row_origin_label_le (Q : HealthyQueryAt S A V cfg M cap)
    {y : Fin Q.params.n} {i s : Nat} {ell : ACLabel (goldilocksNode Q.params)}
    {e : AC.Em Q.params (List (FG.Att Q.params.n))}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hc : AC.CastAt Q.trace.projAC y i ell e) (hs : e.msg.slot = s + 1)
    (hib : Q.trace.time i ≤ Q.deadline)
    (hgs : AC.gbar Q.gst ≤ Q.params.ts (s + 1 : Nat))
    {m : Nat} {X : Blk Q.params} (hm : Q.trace.AcceptAt y m X) (hmi : m < i)
    {att : FG.Att Q.params.n} {k : Nat}
    (hav : Q.run.2.key att.val ∉ Q.run.2.faultyAt (Q.trace.time k))
    (ha : Q.trace.SignAt att.val k att) (hkm : k < m)
    {C : Blk Q.params} {l : Nat}
    (ho : Compose.Growing.OriginBefore Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) C l k) : l ≤ s := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have facts := native_sleepy_facts S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget
  have hK := native_committeeFacts S policy Q.run.2 Q.hn Q.valid Q.noCollision
  apply native_vote_origin_label_le S policy Q.run.2 Q.hn Q.valid _ _ _
    Q.run.2.horizon _ _ facts.historical _ hK hy hc hs (hib.trans Q.deadline_bounded)
    ?_ hm hmi hav ha hkm ho
  intro d hlo hdb hhi
  rw [final_voteK_eq_runCommittee Q, Set.ncard_coe_finset]
  apply final_runCommittee_fraction Q hgs (hlo.trans hdb) hdb
  have hpos := S.committeeSize_pos (Model.pubOf Q.run.1) Q.hn
  have hsize := hK.hsize (s + 1)
  rw [final_voteK_eq_runCommittee Q, Set.ncard_coe_finset] at hsize
  exact Finset.card_pos.mp (hsize ▸ hpos)

set_option backward.isDefEq.respectTransparency false in
/-- The native sleepy service from `ḡ` through `b`: AC delivery and relay from
native synchrony, node relay from native acceptance relay, and the catch-up of
pre-GST acceptances from the native snapshot catch-up. -/
private theorem final_sleepy_service (Q : HealthyQueryAt S A V cfg M cap) {b : Time}
    (hb : b ≤ Q.deadline) :
    Compose.Growing.SleepyServiceFrom Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.params.Δ (AC.gbar Q.gst)
      (2 * Q.params.Δ) b := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  obtain ⟨_, hnet, hboot, _⟩ := final_native_regime Q hb
  have hs := final_syncACAt Q (lo := AC.gbar Q.gst) (hi := b) (AC.le_gbar Q.gst)
  have hΔ := Q.params.toParams.hΔ
  have source_le (y : Fin (Fintype.card V)) (j : Nat) (t : Time) :
      t ≤ Q.trace.projAC.deadline y j t := by
    have h := Q.trace.self_add_le_deadline y j t Q.params.Δ
    rw [← Compose.projAC_deadline] at h
    linarith
  refine ⟨hΔ, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · intro x i v hx hv hai y j l hy hc hdb hdl
    apply (AC.messageServedBefore_iff _ _ _ _).mpr
    exact Or.inl (hs.1 x i v hx hv hai ((source_le y j _).trans hdb) y j l hy hc hdl)
  · intro x i B hx hB hai y j l hy hc hdb hdl hF
    exact hs.2 x i B hx hB hai ((source_le y j _).trans hdb) y j l hy hc hdl hF
  · intro x i B hx hB hai y j hy hj _ hdl hF
    have he : max (Q.trace.time i) Q.gst = Q.trace.time i :=
      max_eq_left ((AC.le_gbar Q.gst).trans hai)
    have h := Simulation.projectedTrace_relay S policy Q.run.2 Q.hn Q.valid Q.noCollision
      hnet x i B hx hB ((AC.le_gbar Q.gst).trans hai) y j hy hj (by rw [he]; exact hdl) hF
    rwa [he] at h
  · intro x i B hx hB hi y j hy _ hj hF
    apply fgCatchAt_of_trace hr.antitone ?_
      (Simulation.projectedTrace_catchRun S policy Q.run.2 Q.hn Q.valid Q.noCollision hnet
        hboot) hx hB hi hy hj hF
    intro y j k hy hjk
    exact (heldStoreGeometry S policy Q.run.2 Q.hn (Q.trace.time k) Q.valid
      Q.noCollision).F_mono y k (Q.trace.time k) (hr.time_nonneg k) le_rfl
      (fun q hq => hr.time_mono hq.le) hy j hjk
  · intro x i B hx hB hi y j l hy hc hj hF
    obtain ⟨k, hkj, hk, hkt⟩ := Simulation.projectedTrace_historical_ac_catch S policy
      Q.run.2 Q.hn Q.valid Q.noCollision hnet hboot hx hB hi hy hc hj hF
    refine ⟨k, lt_of_le_of_ne hkj fun h => ?_, hk, hkt⟩
    subst h
    linarith

set_option backward.isDefEq.respectTransparency false in
/-- The native committee counts from any slot starting after the reset cut:
healthy committee members are awake and joined, and the actual selection keeps
the faulty members below half. -/
theorem final_committee_bounds (Q : HealthyQueryAt S A V cfg M cap) {b : Time}
    (hb : b ≤ Q.deadline) {σ₀ : Nat}
    (hz : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts σ₀) :
    Compose.Growing.CommitteeBoundsFrom Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2) σ₀ b := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have calendar := Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn
    Q.valid Q.trace (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Simulation.dgOf Q.run.2.hash S.genesisRoot)
  have hK := native_committeeFacts S policy Q.run.2 Q.hn Q.valid Q.noCollision
  obtain ⟨_, _, _, hawake, _, hhalf, _⟩ := final_native_regime Q hb
  have hΔ := Q.params.toParams.hΔ
  have hgz := Healing.lt_cutZ Q.params Q.gst
  have hgs : ∀ s, σ₀ ≤ s → AC.gbar Q.gst ≤ Q.params.ts s := fun s hs =>
    by linarith [hz, Compose.ts_le_ts (sp := Q.params) hs]
  refine ⟨fun s d hs h1 hdb _ => ?_, fun s d hs h0 hdb _ => ?_⟩
  · have hs0 : 0 ≤ Q.params.ts s := (AC.gbar_nonneg Q.gst).trans (hgs s hs)
    exact Generic.selected_faultBoundK_of_awake hr.toLocalRun calendar hawake (hK.hsize s)
      (by linarith [hgs s hs, Compose.ts_le_ts (sp := Q.params) hs]) h1 hdb
      (hhalf d (by linarith) hdb s (hgs s hs) (by linarith))
  · rw [hK.hsize s]
    exact hhalf d ((AC.gbar_nonneg Q.gst).trans ((hgs s hs).trans h0)) hdb s (hgs s hs) h0

set_option backward.isDefEq.respectTransparency false in
/-- After the drain, every live lock at an honest vote of a slot after `σ` has
label at least the core's floor `r`. -/
private theorem final_live_lock_label (Q : HealthyQueryAt S A V cfg M cap) {T : Time} {r σ : Nat}
    (core : Compose.Growing.SleepyKernel.HandoverCore Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst T r σ)
    {y : Fin Q.params.n} {i : Nat} {ell : ACLabel (goldilocksNode Q.params)}
    {e : AC.Em Q.params (List (FG.Att Q.params.n))}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hc : AC.CastAt Q.trace.projAC y i ell e) (hs : σ < e.msg.slot) :
    ∀ l ∈ AC.liveLocks Q.params e.readPoint.locks ell.frame (Q.trace.time i), r ≤ l.slot := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨a, _, hra⟩ := core.reset
  have hra' : r = Q.params.slot a + 3 + Q.params.k + 2 := by
    rw [hra, Healing.cleanLabel_eq]
  have hrσ : r + Q.params.k ≤ σ + 1 := core.timing.2.1
  have hd := hr.time_nonneg i
  have hsl : e.msg.slot = Q.params.slot (Q.trace.time i) :=
    (Compose.Growing.SleepyKernel.castAt_spec_at hr hac hy hc).2.1
  have hle : Q.params.slot a + 2 * Q.params.k + 5 ≤ Q.params.slot (Q.trace.time i) := by
    omega
  have hdrain : Healing.drainTime Q.params a ≤ Q.trace.time i := by
    rw [Healing.drainTime_eq]
    exact (AC.ts_le_iff_le_slot Q.params hd _).mpr (by exact_mod_cast hle)
  have hwf := AC.castAt_readPoint_locksWFU
    (hr := (hac.upTo hd).localRun.toU) hac.vstart hy (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)
  intro l hl
  rw [hra]
  exact Healing.drain_live_locks (a := a) hwf hdrain l hl

set_option backward.isDefEq.respectTransparency false in
/-- A high origin written by the reset has a label before every slot after the
reset's slot: its raw lock is written no earlier than its label's start. -/
private theorem final_high_origin_label_lt (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    {x : Fin Q.params.n} {r m s : Nat} {O : Blk Q.params}
    (ho : Healing.Growing.HighOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x r m O)
    (hra : Q.trace.time r ≤ a) (had : a ≤ Q.deadline) (hs : Q.params.slot a < s) : m < s := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hΔ := Q.params.toParams.hΔ
  obtain ⟨_, _, _, _, hfl, _⟩ := Generic.selected_highOrigin_raw_head_at
    (heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision)
    (Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn _ Q.deadline)
    hr.toLocalRun ho (hra.trans had)
  have hstart : Q.params.ts m ≤ Q.trace.time r := by
    rcases hfl with ⟨_, _, hu, _⟩ | ⟨_, _, _, hslot, _⟩
    · have ht : Q.trace.time r = Q.params.ts m + 6 * Q.params.Δ := hu.2.2.1
      linarith
    · exact (AC.ts_le_iff_le_slot Q.params (hr.time_nonneg r) (m : Int)).mpr
        (by rw [show Q.params.slot (Q.trace.time r) = m from hslot])
  have ha0 : 0 ≤ a := (hr.time_nonneg r).trans hra
  have hsa : a < Q.params.ts s :=
    not_le.mp ((AC.ts_le_iff_le_slot Q.params ha0 (s : Int)).not.mpr (by omega))
  have h := (AC.ts_lt_iff Q.params (a := (m : Int)) (b := (s : Int))).mp (by linarith)
  exact_mod_cast h

set_option backward.isDefEq.respectTransparency false in
/-- **The seeded vote frame at a vote after the split slot.** A healed member
with an honest supporting vote of the previous slot is below the voter's
finalized block or has a viable frozen witness. The covered rows' labels are
bounded at the vote, the low reset seed is held from the seed-time call, and
the target's supporting head reaches the frozen voter tree. -/
private theorem final_vote_frame (Q : HealthyQueryAt S A V cfg M cap) {a T : Time} {r σ : Nat}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (haT : a ≤ T) (hTd : T ≤ Q.deadline) (hT : T ≤ Healing.drainTime Q.params a + 4 * Q.params.Δ)
    (hr : r = Healing.cleanLabel Q.params a + Q.params.k + 2)
    (core : Compose.Growing.SleepyKernel.HandoverCore Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst T r σ)
    {s : Nat} (hs : σ + 1 ≤ s)
    (hP : Compose.Growing.HealedOriginsBelow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst r (r + Q.params.k - 1)
      (s + 1) Q.deadline)
    {y : Fin Q.params.n} {i : Nat} {ell : ACLabel (goldilocksNode Q.params)}
    {e : AC.Em Q.params (List (FG.Att Q.params.n))}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hc : AC.CastAt Q.trace.projAC y i ell e) (hes : e.msg.slot = s + 1)
    (hib : Q.trace.time i ≤ Q.deadline) {B : Blk Q.params} {j : Nat}
    (hBm : Compose.Growing.HealedOrigin Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst r (r + Q.params.k - 1)
      B j Q.deadline) (hj : j ≤ s)
    (hw : ∃ x k e', Compose.Growing.HVoteAt Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) x k e' ∧ e'.msg.slot = s ∧
      AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e'.msg B) :
    B ∈ ell.frame.viableTree (AC.voterBlockTree Q.params e.readPoint ell.frame (s + 1)) ∨
      Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B ell.frame.F := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hrun := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid
    Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have calendar := Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn
    Q.valid Q.trace (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
    (Simulation.dgOf Q.run.2.hash S.genesisRoot)
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have src := Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn
    (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.deadline
  have hK := native_committeeFacts S policy Q.run.2 Q.hn Q.valid Q.noCollision
  obtain ⟨hpos, hz0, hzd, c, hsnap⟩ := final_cutZ_snapshot Q
  obtain ⟨_, hnet, hboot, hawake, _⟩ := final_native_regime Q hib
  have hΔ := Q.params.toParams.hΔ
  have hk := Q.params.two_le_k
  have hca := Generic.selected_cutZ_lt_reset_of_geometry G src hrun.toLocalRun hz0 hzd
    hsnap ha (haT.trans hTd)
  change Healing.cutZ Q.params.toParams Q.gst < a at hca
  obtain ⟨hq3, _, hga, hqd, hdT, hdrain⟩ :=
    Compose.Growing.SleepyKernel.handover_reset_timing hca hr core.timing.1 core.timing.2.1
  have hrσ : r + Q.params.k ≤ σ + 1 := core.timing.2.1
  have hgz := Healing.lt_cutZ Q.params Q.gst
  have ha0 : 0 ≤ a := by linarith [AC.gbar_nonneg Q.gst]
  -- the slot of the reset
  have hsa1 : Q.params.ts (Q.params.slot a) ≤ a :=
    (AC.ts_le_iff_le_slot Q.params ha0 _).mpr le_rfl
  have hsa2 : a < Q.params.ts (Q.params.slot a) + 4 * Q.params.Δ := by
    have h : ¬ Q.params.ts ((Q.params.slot a + 1 : Nat) : Int) ≤ a := fun h => by
      have := (AC.ts_le_iff_le_slot Q.params ha0 _).mp h
      omega
    have h1 : Q.params.ts ((Q.params.slot a + 1 : Nat) : Int) =
        Q.params.ts (Q.params.slot a) + 4 * Q.params.Δ := by
      simp only [AC.ACParams.ts]; push_cast; ring
    linarith [not_le.mp h]
  have hza : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts (Q.params.slot a) := by
    have h := hca.le
    rw [Healing.cutZ_eq] at h ⊢
    exact (AC.ts_le_iff Q.params).mpr (by exact_mod_cast
      (AC.ts_le_iff_le_slot Q.params ha0 _).mp h)
  have hq8 : Q.params.ts (r - Q.params.k - 3 : Nat) =
      Q.params.ts (Q.params.slot a) + 8 * Q.params.Δ := by
    rw [hq3]; simp only [AC.ACParams.ts]; push_cast; ring
  -- the vote's slot
  have hsl : e.msg.slot = Q.params.slot (Q.trace.time i) :=
    (Compose.Growing.SleepyKernel.castAt_spec_at hrun hac hy hc).2.1
  have hti : Q.params.ts (s + 1 : Nat) ≤ Q.trace.time i :=
    (AC.ts_le_iff_le_slot Q.params (hrun.time_nonneg i) _).mpr (by rw [← hsl, hes])
  have hrs : Q.params.ts (r + Q.params.k : Nat) ≤ Q.params.ts (s + 1 : Nat) :=
    (AC.ts_le_iff Q.params).mpr (by exact_mod_cast (show r + Q.params.k ≤ s + 1 by omega))
  have hgs : AC.gbar Q.gst ≤ Q.params.ts (s + 1 : Nat) := by linarith
  have hqs : Q.params.ts (r - Q.params.k - 3 : Nat) ≤ Q.params.ts s :=
    (AC.ts_le_iff Q.params).mpr (by exact_mod_cast (show r - Q.params.k - 3 ≤ s by omega))
  -- the seed-time call, and the public time just before it
  obtain ⟨c₀, ell₀, hc₀, hct₀⟩ := Compose.Growing.SleepyKernel.seed_time_call hrun calendar
    core (hrun.antitone (by linarith) hy)
  have hc₀i : c₀ < i := by
    by_contra h
    have := hrun.time_mono (not_lt.mp h)
    linarith
  set q₀ := Q.params.ts (r - Q.params.k - 3 : Nat) - Q.params.Δ with hq₀
  have hslq : Q.params.slot q₀ = Q.params.slot a + 1 := by
    apply AC.slot_of_mem Q.params
    · have h1 : Q.params.ts ((Q.params.slot a + 1 : Nat) : Int) =
          Q.params.ts (Q.params.slot a) + 4 * Q.params.Δ := by
        simp only [AC.ACParams.ts]; push_cast; ring
      linarith
    · have h1 : Q.params.ts ((Q.params.slot a + 1 + 1 : Nat) : Int) =
          Q.params.ts (Q.params.slot a) + 8 * Q.params.Δ := by
        simp only [AC.ACParams.ts]; push_cast; ring
      linarith
  have hpub : Q.params.toParams.IsPublic q₀ :=
    ⟨4 * ((r - Q.params.k - 3 : Nat) : Int) - 1, by
      rw [hq₀]; simp only [AC.ACParams.ts]; ring⟩
  have hjoin : Q.params.ts (Q.params.slot a) ≤ Q.params.ts ((Q.params.slot q₀ : Int) - 1) := by
    rw [hslq]; push_cast; simp
  have hwake : ∀ u, Q.params.ts (Q.params.slot a) ≤ u → u ≤ q₀ → Q.trace.awake y u :=
    fun u hu hu' => hawake y u (hrun.antitone (by linarith) hy) (by linarith) (by linarith)
  have hdelay : max (max a Q.gst) (Q.params.ts (Q.params.slot a)) + Q.params.Δ ≤ q₀ := by
    have : max (max a Q.gst) (Q.params.ts (Q.params.slot a)) ≤ q₀ - Q.params.Δ :=
      max_le (max_le (by linarith) (by linarith [AC.le_gbar Q.gst])) (by linarith)
    linarith
  have hsync := final_syncACAt Q (lo := Q.gst) (hi := Q.run.2.horizon) le_rfl
  have hfr := Compose.Growing.SleepyKernel.frame_of_projAC_at hrun hy hc.1
  have hFi : ell.frame.F = (Q.trace.state y i).fg.F := by
    rw [hfr, Goldilocks.Node.frame_eq, Store.toFrame_F]
  apply native_seeded_vote_frame_of_writers S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget.1 Q.observationBudget Q.gst hnet hboot _ hK hpos hsync
    (fun x q D hx hq hqt y i ell hy hc hgt hF =>
      Simulation.projectedTrace_historical_ac_catch S policy Q.run.2 Q.hn Q.valid
        Q.noCollision hnet hboot hx hq hqt hy hc hgt hF)
    a T _ _ c hz0 (hzd.trans Q.deadline_bounded) hsnap
    (fun k hk => final_quarantine_through_drain Q ha (hk.trans hT)) (hdrain ▸ hdT) ha
    ((haT.trans hTd).trans Q.deadline_bounded)
    (final_quarantine_through_drain Q ha (haT.trans hT)) (final_service Q)
    y i c₀ s ell e hy hc hes (hib.trans Q.deadline_bounded) ?_ (by linarith) hc₀i
    (by linarith) q₀ _ hpub hjoin hwake hdelay (by linarith) (by linarith) B ?_ ?_ ?_
  · intro d hlo hdb _
    have hsize := hK.hsize (s + 1)
    rw [final_voteK_eq_runCommittee Q, Set.ncard_coe_finset] at hsize ⊢
    apply final_runCommittee_fraction Q hgs (hlo.trans hdb) hdb
    exact Finset.card_pos.mp (hsize ▸ S.committeeSize_pos (Model.pubOf Q.run.1) Q.hn)
  · intro m hm X hX att _ hav k hk hsign w hw C l O OV hC ⟨z, _, hzw, hwr⟩ _
    have hl := final_row_origin_label_le Q hy hc hes hib hgs hX hm
      (hrun.antitone (hrun.time_mono (hk.trans hm).le) hav) hsign hk
      (Compose.Growing.originBefore_iff.2 ⟨z, w, OV, hw, hzw, hwr⟩)
    have hwi : Q.trace.time w ≤ Q.trace.time i :=
      hrun.time_mono ((hw.trans hk).trans hm).le
    have hC' : Compose.Growing.HealedOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst r (r + Q.params.k - 1)
        C l Q.deadline := by
      subst hr
      exact hC.mono (hwi.trans hib)
    exact Compose.Growing.healedOriginsBelow_iff.1 hP C l B j (by omega) (by omega) hC' hBm
  · intro hlow x' r' m' O ho hr'
    refine ⟨?_, Compose.Growing.healedOriginsBelow_iff.1 hP O m' B j ?_ (by omega)
      (.of_high ((hr'.trans haT).trans hTd) ho) hBm⟩
    · rw [hFi]
      exact Generic.selected_low_finalized_below_origin_geometry G src hrun.toLocalRun
        (nativeChainAccountabilityFacts S (cfg.policies M) Q.run Q.hn Q.valid Q.noCollision
          Q.observationBudget _) (hrun.time_nonneg i) hib (fun q hq => hrun.time_mono hq.le)
        hy hlow ho ((hr'.trans haT).trans hTd)
    · have := final_high_origin_label_lt Q ho hr' (haT.trans hTd)
        (show Q.params.slot a < s by omega)
      omega
  · intro hFB
    obtain ⟨x, k, e', hv, hes', hext⟩ := hw
    obtain ⟨hxk, ellx, hcx⟩ := Compose.Growing.hVoteAt_iff.1 hv
    have hcx : AC.CastAt Q.trace.projAC x k ellx e' := hcx
    obtain ⟨W, hWt, hBW, hrec⟩ := native_supported_vote_receipt S (cfg.policies M) Q.run Q.hn
      _ _ _ _ _ _ hrun.toLocalRun _ hac x k s ellx e' B hxk hcx hes'.le hext
    have hFW := hFB.trans hBW
    have hWU := (Compose.Growing.SleepyKernel.frameIn_at hrun hac hxk hcx.1).2 hWt
    have hrt := core.timing.2.2
    have hts1 : Q.params.ts (s + 1 : Nat) = Q.params.ts s + 4 * Q.params.Δ := by
      simp only [AC.ACParams.ts]; push_cast; ring
    have hgts : AC.gbar Q.gst + 2 * Q.params.Δ ≤ Q.params.ts s := by
      have := (AC.ts_le_iff Q.params).mpr (by exact_mod_cast (show r ≤ s by omega) :
        ((r : Nat) : Int) ≤ ((s : Nat) : Int))
      linarith
    have hgi : AC.gbar Q.gst + 2 * Q.params.Δ ≤ Q.trace.time i := by linarith
    rcases hrec with hg | ⟨q, hqk, hxq, hacc, hqt⟩
    · exact ⟨W, Compose.Growing.SleepyKernel.accepted_voter_tree_at hac hy hc hes hWU
        (Or.inl hg) hFW, hBW⟩
    rcases lt_or_ge (Q.trace.time q) (AC.gbar Q.gst) with hlt | hge
    · obtain ⟨k', _, hk', hk't⟩ := Simulation.projectedTrace_historical_ac_catch S policy
        Q.run.2 Q.hn Q.valid Q.noCollision hnet hboot hxq hacc hlt hy hc.1 hgi hFW
      exact ⟨W, Compose.Growing.SleepyKernel.accepted_voter_tree_at hac hy hc hes hWU
        (Or.inr ⟨k', hk', by
          have h : Q.trace.time k' < AC.gbar Q.gst + 2 * Q.params.Δ := hk't
          change Q.trace.time k' < Q.params.ts s + 3 * Q.params.Δ
          linarith⟩) hFW, hBW⟩
    have hqb : Q.trace.time q ≤ Q.run.2.horizon := by
      have := Q.deadline_bounded
      linarith
    have hW := Generic.selected_relay_mem_voterBlockTree_at hrun.toLocalRun hac.localRun
      hac.vstart (by linarith : Q.trace.time q < Q.params.ts s + 2 * Q.params.Δ) hy hc
      (by omega : s + 1 ≤ e.msg.slot) hFW (fun hd =>
        hsync.2 x q W hxq hacc ((AC.le_gbar Q.gst).trans hge) hqb y i ell hy hc.1 hd hFW)
    rw [hes] at hW
    exact ⟨W, hW, hBW⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The native high-source cover through the query deadline.** When the
deadline is at least `4Δ` after the reset's drain, the healed family of the
reset satisfies S1 and S2 through the deadline: the selected finite frontier
induction from the native hand-over core at the split slot before the drain. -/
theorem final_high_source_cover (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    (hd : Healing.drainTime Q.params a + 4 * Q.params.Δ ≤ Q.deadline) :
    Healing.Growing.HighSourceCover Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have facts := native_sleepy_facts S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget
  have hK := native_committeeFacts S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have hΔ := Q.params.toParams.hΔ
  have hk := Q.params.two_le_k
  set T := Healing.drainTime Q.params a + 4 * Q.params.Δ with hTdef
  set r := Healing.cleanLabel Q.params a + Q.params.k + 2 with hr
  have ha0 : 0 ≤ a := by
    obtain ⟨_, k, _, _, _, _, ht⟩ := ha.1
    exact ht ▸ facts.run.time_nonneg k
  have haT : a ≤ T := by linarith [Healing.lt_drainTime (sp := Q.params) ha0]
  have hσ : Q.params.ts (r + Q.params.k - 1 : Nat) + 8 * Q.params.Δ ≤ T := by
    have h : r + Q.params.k - 1 = Q.params.slot a + 2 * Q.params.k + 4 := by
      rw [hr, Healing.cleanLabel_eq]; omega
    rw [h, hTdef, Healing.drainTime_eq]
    simp only [AC.ACParams.ts]; push_cast; linarith
  have core := final_seed_core Q ha haT hd le_rfl hr hσ (by omega)
  have hgr := core.timing.2.2
  have hσ1 : r ≤ r + Q.params.k - 1 + 1 := by omega
  have hrσ := Compose.ts_le_ts (sp := Q.params) hσ1
  have hF := Compose.Growing.SleepyKernel.frontier_at facts.run facts.calendar facts.acRun
    facts.coherent (heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision)
    hK (final_sleepy_service Q le_rfl)
    (final_committee_bounds Q le_rfl (σ₀ := r)
      (by linarith [Healing.cutZ_le Q.params Q.gst]))
    (g := Q.gst) (rL := r) (rO := r + Q.params.k - 1) hσ1 (by omega) (by linarith)
    (fun s hs y i ell e hy hc hes _ l hl _ => final_live_lock_label Q core hy hc
      (by omega) l hl)
    (fun s hs hP y i ell e hy hc hes hib B j hBm hj hw =>
      final_vote_frame Q ha haT hd le_rfl hr core hs hP hy hc hes hib hBm hj hw)
    (Compose.Growing.SleepyKernel.frontier_seed_at facts.run facts.acRun core.timing.1
      core.frontier)
  refine ⟨final_drain_le_of_reset Q ha, fun C s C' s' h h' =>
    Compose.Growing.healedOriginsBelow_iff.1 (hF (max s s' + 1)).1 C s C' s' (by omega)
      (by omega) h h', fun C s h y i e he hib hs => ?_⟩
  exact Compose.Growing.healedVotesBelow_iff.1 (hF e.msg.slot).2 C s h y i e he hib hs le_rfl

/-- **The deep cover of a final query's reset**: the query deadline is inside
the deep quarantine, or the healed family of the reset satisfies S1 and S2
through it. Admission keeps the drain inside the quarantine, so the deadline
either precedes the drain's last `4Δ` or the native cover applies. -/
theorem final_deep_cover (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a) :
    Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline := by
  rcases le_total Q.deadline (Healing.drainTime Q.params a + 4 * Q.params.Δ) with h | h
  · exact Or.inl (final_quarantine_through_drain Q ha h)
  · exact Or.inr (final_high_source_cover Q ha h)

end Consensus.Goldilocks.Dynasty.FinalProgress
end
