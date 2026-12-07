module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.FGProjection
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.BoundedHighVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.Participation
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.CommitteeBounds
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteHeads
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeVoteLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSourceCalls
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.SelectedEventLaws
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeed
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSeedHeight
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalReportBridge
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.RoundPlacement
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun

public section

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

/-- A mature seed-to-child slot gap pays the actual native parent's entry age.
Only the equal-height case needs maturity; neither row placement nor a quorum
budget is needed for this supplier. -/
theorem native_seed_parent_maturity
    {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (P : ∀ n, Valset.FGPolicy n)
    (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
    (hn : 1 ≤ Fintype.card V)
    {p : Fin (Fintype.card V)} {k u x : Nat}
    {B Pr X : Blk (S.params (Model.pubOf E) hn)}
    (hB : B ∈ ((projectedTrace S P rho hn).state p k).fg.tree)
    (hBP : ((projectedTrace S P rho hn).state p k).fg.Anc B Pr)
    (hBs : B.slot = u) (hXs : X.slot = x) (hgap : u + S.δt ≤ x)
    (heq : (((projectedTrace S P rho hn).state p k).fg.σ Pr.root).h =
      (((projectedTrace S P rho hn).state p k).fg.σ B.root).h) :
    (((projectedTrace S P rho hn).state p k).fg.σ Pr.root).ThSlot +
      (S.params (Model.pubOf E) hn).toParams.fg.δt ≤ X.slot := by
  rw [projectedTrace_state, Simulation.project_eq] at hB hBP heq ⊢
  have hage := ancestor_entry_age
    (Simulation.nativeTrace_store_reachable S P rho hn p k) hB hBP heq.symm
  rw [hBs] at hage
  change _ + S.δt ≤ X.slot
  rw [hXs]
  exact (Nat.add_le_add_right hage S.δt).trans hgap

namespace FinalProgress
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- The native vote committee at an arbitrary observation time. -/
noncomputable def finalTimeCommittee (Q : FinalQueryAt S A V cfg M) (t : Time) :
    Finset (Fin (Fintype.card V)) := by
  classical
  exact ((voteK S (fun n => (cfg.policies M n).toFGPolicy)
    Q.run.2).committee (Q.params.slot t)).toFinset

theorem mem_finalTimeCommittee (Q : FinalQueryAt S A V cfg M) (t : Time)
    (y : Fin (Fintype.card V)) :
    y ∈ finalTimeCommittee Q t ↔ y ∈
      (voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2).committee
        (Q.params.slot t) := by
  classical
  simp only [finalTimeCommittee, Set.mem_toFinset]

/-- Reading the native time committee at slot starts recovers the AC dictionary. -/
theorem dictOfTime_finalTimeCommittee (Q : FinalQueryAt S A V cfg M) :
    Generic.dictOfTime Q.params (finalTimeCommittee Q) =
      voteK S (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 := by
  classical
  have hslot (s : Nat) : Q.params.slot (Q.params.toParams.slotTime s) = s := by
    have hts : Q.params.toParams.slotTime s = Q.params.ts s := by
      rw [Q.params.slotTime_eq]
      simp [AC.ACParams.ts]
    rw [hts]
    exact AC.slot_of_mem _ s le_rfl ((AC.ts_lt_iff _).2 (by push_cast; omega))
  simp only [Generic.dictOfTime, finalTimeCommittee, Set.coe_toFinset, hslot]

set_option backward.isDefEq.respectTransparency false in
/-- The native slot dictionary, read at arbitrary times, inherits the actual
selection's fault bound, including the slot containing GST. -/
theorem final_time_committee_faults (Q : FinalQueryAt S A V cfg M) {hi : Time}
    (hdl : hi ≤ Q.deadline) :
    Generic.CommitteeFaultsUpTo (P := Q.params.toParams) (1 / 2)
      (finalTimeCommittee Q)
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst hi := by
  classical
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let cm := finalTimeCommittee Q
  have hsel (y) (t : Time) (ht : 0 ≤ t) :
      y ∈ cm t ↔ Q.run.2.key y ∈
        (Model.sysExternal _ (compiled (AsChainShape.goldilocks S policy)) V).selected
          Q.run.1 (Q.run.2.key, Q.run.2.sel) t := by
    rw [mem_finalTimeCommittee]
    have hs := native_voteK_selection S policy Q.run.2 Q.hn t y
    have hslot := AC.slot_eq Q.params ht
    have hslot' : Q.params.slot t = (t / (4 * Q.params.Δ)).toNat := by
      rw [← hslot, Int.toNat_natCast]
    rw [hs]
    rw [← NodeAsChainShape.CanonicalTrace.mem_runCommittee_iff_selected Q.run.2,
      NodeAsChainShape.CanonicalTrace.runCommittee_eq]
    have hrole : (Model.protoOf (compiled (AsChainShape.goldilocks S policy))
        Q.run.1).participationRole t =
        S.vote.participationKind.map (fun k => ShapeRole.duty (Q.params.slot t) k) := by
      rw [hslot']
      rfl
    rw [hrole]
    unfold VoteBinding.voteRole
    rcases S.vote.participationKind with _ | k
    · simp only [Option.map_none, Finset.mem_univ, iff_true]
      have hu := NodeAsChainShape.CanonicalTrace.selValid_poll Q.run.2 Q.valid.selValid rfl
      simp only [hu, Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_univ]
    · simp
  have hcf := Goldilocks.Simulation.committeeFaultsUpTo_of_selection
    (P := Q.params.toParams) Q.run.2.key hsel
    (H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt (min t Q.run.2.horizon)})
    (β := 1 / 2) (fun _ _ => Iff.rfl) Q.healthy.2.2.2
  intro t d ht hthi hd hdhi hne
  have h := hcf t d ht (hthi.trans (hdl.trans Q.deadline_bounded)) hd
    (hdhi.trans (hdl.trans Q.deadline_bounded)) hne
  change (((↑(cm t) : Set _) ∩
    {y | Q.run.2.key y ∉ Q.run.2.faultyAt (min d Q.run.2.horizon)}ᶜ).ncard : ℚ) < _ at h
  simpa only [min_eq_left (hdhi.trans (hdl.trans Q.deadline_bounded))] using h

set_option backward.isDefEq.respectTransparency false in
/-- The final query supplies cutoff-scoped wakefulness and the origin-window
network service. Committee data are charged only through the requested cutoff. -/
theorem final_high_origin_votes_before (Q : FinalQueryAt S A V cfg M)
    {hi : Time} (hdl : hi ≤ Q.deadline)
    {c : Nat} (hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst)
    (hzb : Healing.cutZ Q.params.toParams Q.gst ≤ hi)
    (hsnap : Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst))
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst hi) :
    ∀ k, Q.trace.time k ≤ hi → ∀ x i j B,
      Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x i j B →
      Q.trace.time i ≤ hi → ∀ y ell e,
      Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time k) →
      AC.CastAt Q.trace.projAC y k ell e → j < e.msg.slot →
      AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) e.msg B := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hK := native_committeeFacts S policy Q.run.2 Q.hn Q.valid Q.noCollision
  rw [← dictOfTime_finalTimeCommittee Q] at hK
  obtain ⟨hb, _, _, hawake, _⟩ := final_native_regime Q hdl
  exact native_high_origin_votes_before S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget.1 Q.observationBudget Q.gst hi hb
    _ _ _ _ _ _ hr.toLocalRun
    (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
    (Simulation.projectedTrace_selectedEventLaws S policy Q.run.2 Q.hn Q.valid _ _ _)
    (Simulation.nativeEventLabels_tickCalendar S policy Q.run.2 Q.hn Q.valid _ _ _)
    (finalTimeCommittee Q) (1 / 2) hac hK (final_time_committee_faults Q hdl)
    le_rfl (S.committeeSize_pos _ Q.hn) hawake
    c hz0 hzb hsnap hq (final_syncACAt Q le_rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The native reset signature supplies an actual earlier high origin; no
origin-existence premise is added to the seed floor. Snapshot and quarantine
remain the chronological preconditions of the shared reset extraction. -/
theorem final_reset_high_origin (Q : FinalQueryAt S A V cfg M)
    {a hi : Time} {c : Nat}
    (hz0 : 0 ≤ Healing.cutZ Q.params.toParams Q.gst)
    (hzb : Healing.cutZ Q.params.toParams Q.gst ≤ hi)
    (hsnap : Healing.FirstCutAfter Q.trace c (Healing.cutZ Q.params.toParams Q.gst))
    (reset : Healing.Growing.IsReset Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst a)
    (ha : a ≤ hi)
    (hq : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst a) :
    ∃ x r m O, Healing.Growing.HighOrigin Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst x r m O ∧
      Q.trace.time r ≤ a ∧ m ≤ Q.params.slot a := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn
    Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  exact Generic.selected_reset_seed_of_geometry
    (heldStoreGeometry S policy Q.run.2 Q.hn hi Q.valid Q.noCollision)
    (Simulation.projectedTrace_sourceCalls S policy Q.run.2 Q.hn _ hi)
    (Simulation.nativeEventLabels_eventPairing S policy Q.run.2 Q.hn _ _ _)
    hr.toLocalRun hac.localRun hac.vstart hz0 hzb hsnap reset ha hq

set_option backward.isDefEq.respectTransparency false in
/-- A writing cut after the warm vote deadline contains an honest committee
member's actual slot vote. This is the native batch producer, charged to the
writing cut's honest set, not a separate existence argument. -/
theorem final_warm_vote_exists (Q : FinalQueryAt S A V cfg M)
    {u c : Nat} {hi : Time} (hdl : hi ≤ Q.deadline)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (huc : Q.params.ts u + Q.params.Δ ≤ Q.trace.time c)
    (hchi : Q.trace.time c ≤ hi) :
    ∃ w j e, Q.run.2.key w ∉ Q.run.2.faultyAt (Q.trace.time j) ∧
      AC.VoteAt Q.trace.projAC w j e ∧ e.msg.slot = u ∧
      Q.trace.time j ≤ Q.params.ts u + Q.params.Δ := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  obtain ⟨hb, hnet, hboot, hawake, hf, hcs, hnr, _⟩ := final_native_regime Q hdl
  have h0 := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid c
  have h := hcs _ h0 hchi u (by linarith [Q.params.toParams.hΔ])
    (by linarith [Q.params.toParams.hΔ])
  change 2 * ((voteK S policy Q.run.2).committee u ∩
    {x | Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time c)}ᶜ).ncard <
      Q.params.committeeSize at h
  have hK := voteK_ncard S policy Q.run.2 Q.hn Q.valid u
  change ((voteK S policy Q.run.2).committee u).ncard = Q.params.committeeSize at hK
  obtain ⟨w, hw, hwn⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := (voteK S policy Q.run.2).committee u ∩
      {x | Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time c)}ᶜ)
    (t := (voteK S policy Q.run.2).committee u) (by rw [hK]; omega)
  have honest : Q.run.2.key w ∉ Q.run.2.faultyAt (Q.trace.time c) :=
    fun hf => hwn ⟨hw, fun hn => hn hf⟩
  obtain ⟨j, e, hvote, hes, hjt⟩ := Simulation.projectedTrace_warm_vote_batch
    S policy Q.run.2 Q.hn Q.valid Q.noCollision hnet hb hboot hawake hf hcs hnr
    hm huc hchi w ⟨hw, honest⟩
  refine ⟨w, j, e, ?_, hvote, hes, hjt⟩
  exact fun hf => honest (Q.run.2.faultyAt_mono (hjt.trans huc) hf)

set_option backward.isDefEq.respectTransparency false in
/-- Warm native votes discharge the seed-floor witness and unanimity inputs.
Only the actual earlier high origin and its bounded extension remain causal
inputs; the floor is read at the requested honest held-store cut. -/
theorem final_seed_floor_of_origin (Q : FinalQueryAt S A V cfg M)
    {s₀ u m a r k c i : Nat} {hi t : Time} {top : Prop} {J O B : Blk Q.params}
    {x y z : Fin (Fintype.card V)}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t})
      (Q.params.ts s₀) (Q.params.ts u + Q.params.Δ) m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u)
    (huc : Q.params.ts u + Q.params.Δ ≤ Q.trace.time c)
    (hchi : Q.trace.time c ≤ hi)
    (hBs : B.slot = u) {q : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q a B)
    (hta : Q.trace.time a = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    (horigin : Healing.Growing.HighOrigin Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst x r k O)
    (hru : Q.trace.time r < Q.params.ts u)
    (hext : ∀ i, Q.trace.time i ≤ hi → ∀ v ell e,
      Q.run.2.key v ∉ Q.run.2.faultyAt (Q.trace.time i) →
      AC.CastAt Q.trace.projAC v i ell e → k < e.msg.slot →
      AC.VoteExtends (Q.trace.HonestBlocksAt
        (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t})) e.msg O)
    (ht : 0 ≤ t) (htb : t ≤ hi) (hprefix : ∀ j < i, Q.trace.time j ≤ t)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt t)
    (hB : B ∈ (Q.trace.state y i).fg.tree) :
    Healing.Growing.HZ Q.trace
      (fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
        ((Q.trace.state y i).fg.σ B.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {v | Q.run.2.key v ∉ Q.run.2.faultyAt t}
  let facts := selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
    Q.noCollision Q.observationBudget
  have crossing := selectedCrossingFacts S policy Q.run.2 Q.hn H facts
    (by funext v i pair q root j
        exact propext (selectedQuorumFacts_counted_iff S (cfg.policies M) Q.run
          Q.hn Q.valid Q.noCollision Q.observationBudget v i pair q root j))
  obtain ⟨hb, hnet, hboot, hawake, hf, hcs, hnr, hhorizon⟩ := final_native_regime Q hdl
  have hub := huc.trans hchi
  have hmu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u := by
    have hs : Q.params.ts s₀ ≤ Q.params.ts u :=
      (AC.ts_le_iff Q.params).mpr (by exact_mod_cast (show s₀ ≤ u by omega))
    exact hm.trans hs
  have heads := Simulation.projectedTrace_warm_vote_heads_eq S policy Q.run.2 Q.hn
    Q.valid Q.noCollision facts crossing win (fun h hh => hub.trans (hhorizon h hh))
    (fun _ _ hv _ _ _ _ _ _ hc => final_counted_budget_at Q hv hc (hub.trans hdl))
    hnet hb hboot hawake hf hcs hnr hm hwarm hub hBs ho hta hdes hz
  obtain ⟨w, j, e, hw, hvote, hes, hjt⟩ := final_warm_vote_exists Q hdl hmu huc hchi
  have hBU : B ∈ Q.trace.HonestBlocksAt H := ⟨y, i, t, ht, hprefix, hy, hB⟩
  exact (native_seed_floor_of_unanimous_vote S policy Q.run.2 Q.hn Q.valid Q.noCollision
    Q.gst hi _ _ _ _ _ _
    (Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid Q.noCollision).toLocalRun
    x y r k i u t O B horigin (hru.le.trans (by linarith [Q.params.toParams.hΔ]))
    hBU heads ⟨w, j, e, hw, hjt.trans hub, hvote, hes⟩ hru hext ht htb hprefix hy hB).2

set_option backward.isDefEq.respectTransparency false in
/-- A higher warm report forces the actual later proposal parent above the
seed. Native report passage supplies ancestry; separately honest held readers
share the seed's replay state. The conclusion is the strict growth supplier
of the selected seed-height step, at the own acceptance pre-cut. -/
theorem final_seed_parent_above_report (Q : FinalQueryAt S A V cfg M)
    {s₀ u N m x : Nat} {hi : Time} {top : Prop} {J B C X : Blk Q.params}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) (Q.params.ts s₀) hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u) (hN : Q.params.ts N + Q.params.Δ ≤ hi)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hrep : Generic.ReportAt Q.trace y i C) (hBs : B.slot = u)
    (hBC : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C)
    (hC : C ∈ (Q.trace.state y i).fg.tree)
    (hhigher : ((Q.trace.state y i).fg.σ B.root).h <
      ((Q.trace.state y i).fg.σ C.root).h)
    (hihi : Q.trace.time i ≤ hi) (ht : Q.trace.time i < Q.params.ts x) (hxN : x ≤ N)
    {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x) :
    ∀ pr, X.parent = some pr →
      ((Q.trace.state p (q + 1)).fg.σ B.root).h <
        ((Q.trace.state p (q + 1)).fg.σ pr).h := by
  intro pr hpr
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  have htime := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  have h0 := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid
  have hp : p ∈ H (Q.trace.time (q + 1)) := by
    rw [htq]
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  obtain ⟨Pr, hPr, hPrr, hCp, hCPr⟩ := final_report_parent_bridge Q hdl win hm hwarm hN
    hy hrep hBs hBC hihi ht hxN hpX ho htq pr hpr
  have hPr' : Pr ∈ (Q.trace.state p (q + 1)).fg.tree := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact hPr
  have hCp' : C ∈ (Q.trace.state p (q + 1)).fg.tree := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact hCp
  have hCPr' : (Q.trace.state p (q + 1)).fg.Anc C Pr := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact hCPr
  have hxb : Q.trace.time (q + 1) ≤ hi := by
    rw [htq]
    exact ((AC.ts_le_iff Q.params).mpr (by exact_mod_cast hxN)).trans
      ((le_add_of_nonneg_right Q.params.toParams.hΔ.le).trans hN)
  have G := heldStoreGeometry S policy Q.run.2 Q.hn hi Q.valid Q.noCollision
  have localB := G.lift_anc y i (Q.trace.time i) (h0 i) hihi
    (fun j hj => htime hj.le) hy B C hBC hC
  have hBy : B ∈ (Q.trace.state y i).fg.tree := by
    by_cases he : B = C
    · exact he ▸ hC
    · exact (localB.mem he).1
  have hBCp := G.lift_anc p (q + 1) (Q.trace.time (q + 1)) (h0 _) hxb
    (fun j hj => htime hj.le) hp B C hBC hCp'
  have hBp : B ∈ (Q.trace.state p (q + 1)).fg.tree := by
    by_cases he : B = C
    · exact he ▸ hCp'
    · exact (hBCp.mem he).1
  have shared (D) (hyD : D ∈ (Q.trace.state y i).fg.tree)
      (hpD : D ∈ (Q.trace.state p (q + 1)).fg.tree) :=
    G.shared_state y i (Q.trace.time i) p (q + 1) (Q.trace.time (q + 1))
      (h0 i) hihi (fun j hj => htime hj.le) hy (h0 _) hxb
      (fun j hj => htime hj.le) hp D hyD hpD
  rw [shared B hBy hBp, shared C hC hCp'] at hhigher
  have hheight := (G.height p (q + 1) (Q.trace.time (q + 1)) (h0 _) hxb
    (fun j hj => htime hj.le) hp C Pr hCPr').1
  rw [hPrr] at hheight
  exact hhigher.trans_le hheight

set_option backward.isDefEq.respectTransparency false in
/-- The actual native own step consumes the warm higher-report and maturity
suppliers. Report acquisition, the seed floor and equal-height placed rows
remain explicit; no held-child premise is imposed on the acceptance pre-cut. -/
theorem final_seed_height_of_reports (Q : FinalQueryAt S A V cfg M)
    {s₀ u N m x h : Nat} {hi c d : Time} {top : Prop} {J B Pr X : Blk Q.params}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) (Q.params.ts s₀) hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u) (hN : Q.params.ts N + Q.params.Δ ≤ hi)
    (hc : c < Q.params.ts x) (hd : d ≤ Q.run.2.horizon) (hxN : x ≤ N)
    (hBs : B.slot = u) (hgap : u + S.δt ≤ x)
    {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x)
    (hpar : X.parent = some Pr.root)
    (hB : B ∈ (Q.trace.state p (q + 1)).fg.tree)
    (hBP : (Q.trace.state p (q + 1)).fg.Anc B Pr)
    (hhigh : h + 1 ≤ ((Q.trace.state p (q + 1)).fg.σ B.root).h)
    (hcover :
      (∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
        ∃ r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
          Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
          R ∈ (Q.trace.state z r).fg.tree ∧
          Anc (Q.trace.HonestBlocksAt
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B R) ∨
      ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
        Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
        R ∈ (Q.trace.state z r).fg.tree ∧
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B R ∧
        ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h)
    (hrows : ∀ T ∈ (Q.trace.state p (q + 1)).fg.tree,
      T.root = ((Q.trace.state p (q + 1)).fg.σ B.root).Th →
      (Q.trace.state p (q + 1)).fg.Anc T B →
      ((Q.trace.state p (q + 1)).fg.σ T.root).h =
        ((Q.trace.state p (q + 1)).fg.σ B.root).h →
      ((Q.trace.state p (q + 1)).fg.σ T.root).Th = T.root →
      ((Q.trace.state p (q + 1)).fg.σ Pr.root).h =
        ((Q.trace.state p (q + 1)).fg.σ B.root).h →
      ∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d → ∀ r R,
        Generic.ReportAt Q.trace z r R → Q.trace.time r ≤ c →
        Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) →
        R ∈ (Q.trace.state z r).fg.tree →
        Anc (Q.trace.HonestBlocksAt
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) T R →
        ((Q.trace.state z r).fg.σ R.root).h =
          ((Q.trace.state p (q + 1)).fg.σ T.root).h →
        z ∈ ((Q.trace.state p (q + 1)).fg.σ Pr.root).prog ∨
          ∃ a ∈ X.fgPayload, a.val = z ∧
            a.h = ((Q.trace.state p (q + 1)).fg.σ Pr.root).h ∧
            a.T = ((Q.trace.state p (q + 1)).fg.σ Pr.root).Th) :
    h + 2 ≤ ((Q.trace.state p (q + 1 + 1)).fg.σ X.root).h := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let st := ((Simulation.nativeTrace S policy Q.run.2 Q.hn).state p (q + 1)).fg
  let E := FGExecution.dynasty { Q.params.toParams.fg with
    registry := policyRegistry (policy _) }
  have htime := Simulation.projectedTrace_time_mono S policy Q.run.2 Q.hn Q.valid
  have h0 := Simulation.projectedTrace_time_nonneg S policy Q.run.2 Q.hn Q.valid
  have hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.params.ts x) := by
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  have hxb : Q.params.ts x ≤ hi :=
    ((AC.ts_le_iff Q.params).mpr (by exact_mod_cast hxN)).trans
      ((le_add_of_nonneg_right Q.params.toParams.hΔ.le).trans hN)
  obtain ⟨pr, t, hpr, _, hstep, _⟩ := own_proposal_complete S policy Q.run.2 Q.hn ho
  have he : pr = Pr.root := Option.some.inj (hpr.symm.trans hpar)
  subst pr
  have view : E.view (st.chainState Pr.root) =
      (Q.trace.state p (q + 1)).fg.σ Pr.root := by
    rw [projectedTrace_state, Simulation.project_eq]
    rfl
  have hbudget := final_step_live_budget Q ho (by simpa only [hpX.slot] using htq)
    (by simpa only [hpX.slot] using hp) hd Pr.root hpar
  have result := Generic.selected_seed_height_of_reports
    (heldStoreGeometry S policy Q.run.2 Q.hn hi Q.valid Q.noCollision)
    (selectedQuorumFacts S (cfg.policies M) Q.run Q.hn Q.valid
      Q.noCollision Q.observationBudget) E hstep (hc.le.trans hxb) hbudget
    (htq ▸ h0 _) hxb (fun j hj => (htime hj.le).trans_eq htq) hp hB hBP hhigh
    (congrArg FG.ChainState.h view) hcover h0 (fun _ _ hj => htime hj.le)
    (by
      intro z r R hr hrc hz hR hBR hh
      exact final_seed_parent_above_report Q hdl win hm hwarm hN hz hr hBs hBR hR hh
        (hrc.trans (hc.le.trans hxb)) (hrc.trans_lt hc) hxN hpX ho htq Pr.root hpar)
    (by
      intro T hT hTr hTB hTh hTe heq z hz r R hr hrc hzr hR hTR hRh
      change z ∈ (E.view (st.chainState Pr.root)).prog ∨
        ∃ a ∈ X.fgPayload, a.val = z ∧
          a.h = (E.view (st.chainState Pr.root)).h ∧
          a.T = (E.view (st.chainState Pr.root)).Th
      rw [view]
      exact hrows T hT hTr hTB hTh hTe heq z hz r R hr hrc hzr hR hTR hRh)
    (by
      intro heq
      rw [view]
      exact native_seed_parent_maturity S policy Q.run.2 Q.hn hB hBP hBs hpX.slot hgap heq)
  have post := own_proposal_post_view S policy Q.run.2 Q.hn ho hpar hstep
  exact post ▸ result

end FinalProgress
end Consensus.Goldilocks.Dynasty
end
