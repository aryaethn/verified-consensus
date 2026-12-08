module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeAnchorPair
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeSeedPassage
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeSeedSuppliers
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDriven
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFinalCoverage
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRetention
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalAnchorOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalHighOriginVotes
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalPostDrain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProposalHead
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalResetNative
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRowCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalSourceCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWarmParent
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Final progress from a post-drain seed and the report cover

The seed slot after the reset's drain and the final anchors, and the report cover
above a post-drain designated block, are the two inputs. Everything else is
native: the seed's height floor from the unanimous post-drain votes, its spread
to every honest store, the anchors' high origins and proposal-head passage, the
first anchor's height from the seed, and each pair's delivery slack. -/

public section

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- An accepted own block of slot `s` after `gbar` is held by its proposer at
the proposer's tick one delay after the slot start. -/
theorem final_accepted_held_at_tick (Q : FinalQueryAt S A V cfg M)
    {y : Fin (Fintype.card V)} {k : Nat} {X : Blk Q.params} {s : Nat}
    (hacc : Q.trace.AcceptAt y k X) (htk : Q.trace.time k = Q.params.ts s)
    (hg : AC.gbar Q.gst ≤ Q.params.ts s) (hdl : Q.params.ts s + Q.params.Δ ≤ Q.deadline)
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.params.ts s + Q.params.Δ)) :
    ∃ c, Q.trace.time c = Q.params.ts s + Q.params.Δ ∧
      X ∈ (Q.trace.state y c).fg.tree := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  have hΔ := Q.params.toParams.hΔ
  obtain ⟨-, -, -, hawake, -⟩ := final_native_regime Q.toHealthyQueryAt le_rfl
  have haw := hawake y _ hy (by linarith) hdl
  have hwn : (Simulation.nativeACTrace S policy Q.run.2 Q.hn).awake y
      (Q.params.ts s + Q.params.Δ) := by
    rw [Simulation.nativeACTrace_awake_iff]
    exact (projectedTrace_awake S policy Q.run.2 Q.hn y _).mp haw
  have hpub : Q.params.toParams.IsPublic (Q.params.ts s + Q.params.Δ) := by
    refine ⟨4 * (s : Int) + 1, ?_⟩
    simp only [AC.ACParams.ts]
    ring
  obtain ⟨c, _, _, _, hct⟩ := Simulation.nativeACTrace_tick_of_awake S policy Q.run.2 Q.hn
    Q.valid hy hpub hwn
  have hc : Q.trace.time c = Q.params.ts s + Q.params.Δ := by
    simpa only [Simulation.nativeACTrace_time_eq, projectedTrace_time] using hct
  have hkc : k + 1 ≤ c := by
    by_contra hn
    have := hr.time_mono (show c ≤ k by omega)
    linarith
  have hm : X ∈ (Q.trace.state y (k + 1)).fg.tree := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact Simulation.nativeTrace_accept_mem S policy Q.run.2 Q.hn
      ((projectedTrace_callAt S policy Q.run.2 Q.hn _ _ _).mp hacc)
  exact ⟨c, hc, G.tree_mono y c _ (hr.time_nonneg c) (by rw [hc]; exact hdl)
    (fun m hm => hr.time_mono hm.le) (by rw [hc]; exact hy) (k + 1) hkc hm⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The anchor inputs from a seed and the report cover.** For the run's reset,
four designated final anchors and a post-drain seed slot within `4(X - 1)`
delays of the drain and at least the timeout before the first anchor, the report
cover `gapA` gives the first anchor two heights above the snapshot and, per pair
whose earlier anchor is two heights above it, the high origin above that anchor
and its report cover with delivery slack: the inputs of
`final_anchor_chain_of_anchors`. -/
theorem final_seed_anchor_inputs (Q : FinalQueryAt S A V cfg M)
    (gapA : ∀ {M : Valset.Policy (Valset.Slot V)} {cap : Capability}
      (Q : HealthyQueryAt S A V cfg M cap) {a : Time},
      Healing.Growing.IsReset Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a →
      (Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
        Healing.Growing.HighSourceCover Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline) →
      ∀ {u : Nat}, Healing.drainTime Q.params a ≤ Q.params.ts u →
      AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u →
      ∀ {B : Blk Q.params}, B.slot = u →
      ∀ {z : Fin (Fintype.card V)} {q k : Nat},
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace z q k B →
      Q.trace.time k = Q.params.ts u →
      z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u →
      Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ) →
      Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ →
      Q.params.toParams.IsPublic (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ) →
      (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ) ≤ Q.deadline →
      ∀ {c d : Time},
      (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ) ≤ c →
      max (Healing.cutZ Q.params.toParams Q.gst) (Q.params.ts (u + 1 : Nat) +
        2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ) ≤ d →
      (∀ y q, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time q) →
        Q.params.ts u + 6 * Q.params.Δ ≤ Q.trace.time q →
        Q.trace.time q ≤ (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ) → B ∈ (Q.trace.state y q).fg.tree →
        Healing.Growing.HZ Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
          ((Q.trace.state y q).fg.σ B.root).h) →
      (∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
        ∃ r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
          Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
          R ∈ (Q.trace.state z r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R) ∨
      ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
        Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
        R ∈ (Q.trace.state z r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R ∧
        ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h)
    {a : Time} (ha : Healing.Growing.IsReset Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    {start : Nat} {B : Fin 4 → Blk Q.params} {q : Fin 4 → Nat}
    (hd : ∀ i, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
          Q.trace (B i).proposer (q i) (q i + 1) (B i) ∧
        (B i).slot = start + i.val * A.finalSlots ∧ 0 < (B i).slot ∧
        Q.query < Q.trace.time (q i + 1) ∧
        Q.trace.time (q i + 1) + Q.params.Δ ≤ Q.deadline ∧
        Q.trace.time (q i + 1) = Q.params.toParams.slotTime (B i).slot ∧
        Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B i).proposer
          (Q.trace.time (q i + 1)) ∧
        Q.trace.AcceptAt (B i).proposer (q i + 1) (B i) ∧
        Generic.HonestProposal Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
          (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
          (B i).slot (B i).proposer (q i + 1) (B i))
    {u : Nat} {Bs : Blk Q.params} {zs : Fin (Fintype.card V)} {qs : Nat}
    (hBs : Bs.slot = u)
      (hos : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace zs qs (qs + 1) Bs)
      (htqs : Q.trace.time (qs + 1) = Q.params.ts u)
      (hdes : zs = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
      (hzs : Q.run.2.key zs ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
      (hRu : Healing.drainTime Q.params a ≤ Q.params.ts u)
      (hux : Q.params.ts u ≤ Healing.drainTime Q.params a +
      4 * (((Q.index.1 : Nat) : Time) - 1) * Q.params.Δ)
      (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
      (hzu : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ)
      (hus : u + S.δt ≤ start) :
    (∀ y j t, 0 ≤ t → t ≤ Q.deadline → (∀ k < j, Q.trace.time k ≤ t) →
        Q.run.2.key y ∉ Q.run.2.faultyAt t → B 0 ∈ (Q.trace.state y j).fg.tree →
        Healing.Growing.HZ Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
          ((Q.trace.state y j).fg.σ (B 0).root).h) ∧
    ∀ i : Fin 3,
        (∀ y j t, 0 ≤ t → t ≤ Q.deadline → (∀ k < j, Q.trace.time k ≤ t) →
          Q.run.2.key y ∉ Q.run.2.faultyAt t → B i.castSucc ∈ (Q.trace.state y j).fg.tree →
          Healing.Growing.HZ Q.trace
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
            ((Q.trace.state y j).fg.σ (B i.castSucc).root).h) →
        (∃ z r l O, Healing.Growing.HighOrigin Q.trace
            (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst z r l O ∧
          Q.trace.time r < Q.params.ts (B i.succ).slot ∧
          Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
            (B i.castSucc) O) ∧
        ∃ c, AC.gbar Q.gst ≤ c ∧
          c + (Q.run.1.ΔFG + (A.releaseGap : Time) * Q.run.1.ΔAC) ≤
            Q.params.ts (B i.succ).slot ∧
          ((∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts (B i.succ).slot) →
            ∃ r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
              Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
              R ∈ (Q.trace.state z r).fg.tree ∧
              Anc (Q.trace.HonestBlocksAt
                (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) (B i.castSucc) R) ∨
          ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
            Q.run.2.key z ∉ Q.run.2.faultyAt
              (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
            R ∈ (Q.trace.state z r).fg.tree ∧
            Anc (Q.trace.HonestBlocksAt
              (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) (B i.castSucc) R ∧
            ((Q.trace.state z r).fg.σ (B i.castSucc).root).h <
              ((Q.trace.state z r).fg.σ R.root).h) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
  have hΔ := Q.params.toParams.hΔ
  have hr := Simulation.projectedTrace_localRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have hts (x : Nat) : Q.params.toParams.slotTime x = Q.params.ts x := by
    rw [Q.params.slotTime_eq]; rfl
  have tsadd (m k : Nat) : Q.params.ts (m + k : Nat) =
      Q.params.ts m + 4 * (k : Time) * Q.params.Δ := by
    simp only [AC.ACParams.ts]; push_cast; ring
  have hfs : 2 ≤ A.finalSlots := by
    have := A.two_le_fgSlots
    simp only [ContractAssumptions.finalSlots, ContractAssumptions.fgDelay]
    omega
  have hδ : 3 * A.finalSlots ≤ S.δt := A.timeout
  have hG : (0 : Time) ≤ (A.signGap : Time) * Q.params.Δ :=
    mul_nonneg (Nat.cast_nonneg _) hΔ.le
  have hdq := final_drain_before_query Q.toHealthyQueryAt ha
  -- slot times of the anchors and the seed
  have hsl (i : Fin 4) : Q.params.ts (B i).slot = Q.trace.time (q i + 1) := by
    rw [(hd i).2.2.2.2.2.1, hts]
  have hslot (i : Fin 4) : (B i).slot = start + i.val * A.finalSlots := (hd i).2.1
  have hxd (i : Fin 4) : Q.params.ts (B i).slot + Q.params.Δ ≤ Q.deadline := by
    rw [hsl]; exact (hd i).2.2.2.2.1
  have hu0 : Q.params.ts u + 4 * (S.δt : Time) * Q.params.Δ ≤ Q.params.ts (B 0).slot := by
    rw [← tsadd]
    exact (AC.ts_le_iff Q.params).mpr (by rw [hslot 0]; push_cast; simp; exact_mod_cast hus)
  have hδΔ : 6 * Q.params.Δ ≤ (S.δt : Time) * Q.params.Δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 6 ≤ S.δt by omega)) hΔ.le
  have hdd : Healing.drainTime Q.params a + 4 * Q.params.Δ ≤ Q.deadline := by
    have := hxd 0; linarith
  have hcov := final_deep_cover Q.toHealthyQueryAt ha
  have hsrc := final_high_source_cover Q.toHealthyQueryAt ha hdd
  have hqa := final_isReset_in_quarantine Q.toHealthyQueryAt ha
  have hpass : ∀ {p : Fin (Fintype.card V)} {i u : Nat},
      Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i) →
      Healing.drainTime Q.params a ≤ Q.params.ts u →
      ∀ {ell : ACLabel (goldilocksNode Q.params)}
        {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V)))
          (AC.Payload (Fintype.card V))} {pay : AC.Payload (Fintype.card V)},
      Q.trace.projAC.CallAt p i ell → ell.call = .proposal →
      (AC.acProposal Q.params (Q.trace.projAC.state p i) ell.frame
        (Q.trace.time i)).2 = some (d, pay) →
      Q.trace.time i = Q.params.ts u → Q.trace.time i ≤ Q.deadline →
      ∀ O, (∃ x r l, Healing.Growing.HighOrigin Q.trace H Q.gst x r l O ∧
          Q.trace.time r < Q.params.ts u) →
        Anc (Q.trace.HonestBlocksAt H) O d.head :=
    fun hp _ _ _ _ hc hcall hdh hti hib =>
      final_high_origin_below_proposal_head Q.toHealthyQueryAt ha hp hc hcall hdh hti hib
  have G := heldStoreGeometry S policy Q.run.2 Q.hn Q.deadline Q.valid Q.noCollision
  obtain ⟨-, -, -, hawake, -⟩ := final_native_regime Q.toHealthyQueryAt le_rfl
  have heldAt := fun (y : Fin (Fintype.card V)) (k : Nat) (X : Blk Q.params) (s : Nat) =>
    final_accepted_held_at_tick Q (y := y) (k := k) (X := X) (s := s)
  -- a height floor at one honest store holds at every honest store
  have spread : ∀ (X : Blk Q.params) (n : Nat) (y₀ : Fin (Fintype.card V)) (c₀ : Nat),
      Q.trace.time c₀ ≤ Q.deadline → Q.run.2.key y₀ ∉ Q.run.2.faultyAt (Q.trace.time c₀) →
      X ∈ (Q.trace.state y₀ c₀).fg.tree →
      Healing.Growing.HZ Q.trace H Q.gst + n ≤ ((Q.trace.state y₀ c₀).fg.σ X.root).h →
      ∀ y j t, 0 ≤ t → t ≤ Q.deadline → (∀ k < j, Q.trace.time k ≤ t) →
        Q.run.2.key y ∉ Q.run.2.faultyAt t → X ∈ (Q.trace.state y j).fg.tree →
        Healing.Growing.HZ Q.trace H Q.gst + n ≤ ((Q.trace.state y j).fg.σ X.root).h := by
    intro X n y₀ c₀ hcd hy₀ hX₀ hh y j t ht0 htd hjt hy hX
    have sh := G.shared_state y₀ c₀ _ y j t (hr.time_nonneg _) hcd
      (fun m hm => hr.time_mono hm.le) hy₀ ht0 htd hjt hy X hX₀ hX
    have e : ((Q.trace.state y₀ c₀).fg.σ X.root).h = ((Q.trace.state y j).fg.σ X.root).h :=
      congrArg FG.ChainState.h sh
    omega
  -- the report-cover height form of a floor
  have toA : ∀ (X : Blk Q.params) (n : Nat), 1 ≤ n →
      (∀ y j t, 0 ≤ t → t ≤ Q.deadline → (∀ k < j, Q.trace.time k ≤ t) →
        Q.run.2.key y ∉ Q.run.2.faultyAt t → X ∈ (Q.trace.state y j).fg.tree →
        Healing.Growing.HZ Q.trace H Q.gst + n ≤ ((Q.trace.state y j).fg.σ X.root).h) →
      ∀ y q, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time q) → Q.trace.time q ≤ Q.deadline →
        X ∈ (Q.trace.state y q).fg.tree →
        Healing.Growing.HZ Q.trace H Q.gst + 1 ≤ ((Q.trace.state y q).fg.σ X.root).h :=
    fun X n hn hX y q hy hq hB => le_trans (Nat.add_le_add_left hn _)
      (hX y q _ (hr.time_nonneg q) hq (fun k hk => hr.time_mono hk.le) hy hB)
  have hFC : 0 < Q.run.1.ΔFG + (A.releaseGap : Time) * Q.run.1.ΔAC := by
    have := Q.run.1.ΔFG_pos
    have : (0 : Time) ≤ (A.releaseGap : Time) * Q.run.1.ΔAC :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith [Q.run.1.ΔAC_pos])
    linarith
  have hpubAt (s : Nat) :
      Q.params.toParams.IsPublic (Q.params.ts (s + 1 : Nat) + 2 * Q.params.Δ) := by
    refine ⟨4 * ((s : Int) + 1) + 2, ?_⟩
    simp only [AC.ACParams.ts]
    push_cast
    ring
  -- the seed's signing window and its height floor
  have hsucc := AC.ts_succ u (sp := Q.params)
  obtain ⟨W, hWdef⟩ : ∃ W, W = Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ := ⟨_, rfl⟩
  have hux0 : u + A.finalSlots ≤ (B 0).slot := by rw [hslot 0]; simp only [Fin.val_zero]; omega
  have hWx := final_row_delivery_slack_of_gap Q.toHealthyQueryAt hux0 (t := W)
    (by rw [hts]; exact hWdef.le)
  rw [hts] at hWx
  have hWd : W ≤ Q.deadline := by have := hxd 0; linarith
  have hqW := final_seed_window_in_quarantine Q.toHealthyQueryAt ha (t := W) (by
    rw [hWdef]; linarith)
  obtain ⟨-, hz0, -, c0, hsnap⟩ := final_cutZ_snapshot Q.toHealthyQueryAt
  have hun := final_post_drain_unanimous Q.toHealthyQueryAt ha hcov hWd hRu (by linarith) hBs
    hos htqs hdes hzs
  have hai : a < Q.params.ts u := by
    by_cases ha0 : 0 ≤ a
    · exact (Healing.lt_drainTime (sp := Q.params) ha0).trans_le hRu
    · have : (0 : Time) ≤ Q.params.ts u := by
        simp only [AC.ACParams.ts]; positivity
      linarith
  have hacs : Q.trace.AcceptAt zs (qs + 1) Bs :=
    ((Compose.ownProposalAt_iff _ _ _ _ _ _).mp hos).choose_spec.2.2.2.2.1
  obtain ⟨c1, hc1, hBc1⟩ := heldAt zs (qs + 1) Bs u hacs htqs (by linarith) (by linarith) hzs
  obtain ⟨w, j, e, hw, hv, hs, hjt⟩ := final_warm_vote_exists Q.toHealthyQueryAt hWd hgu hc1.ge
    (by rw [hc1]; linarith)
  have hzc1 : Q.run.2.key zs ∉ Q.run.2.faultyAt (Q.trace.time c1) := by rw [hc1]; exact hzs
  have hc1d : Q.trace.time c1 ≤ Q.deadline := by rw [hc1]; linarith
  have h0s := final_seed_floor_of_reset Q.toHealthyQueryAt hWd hz0 (by linarith) hsnap hqW ha hai
    (by linarith) hun ⟨w, j, e, hw, by linarith, hv, hs⟩ (hr.time_nonneg c1)
    (by rw [hc1]; linarith) (fun m hm => hr.time_mono hm.le) hzc1 hBc1
  have seedHigh := spread Bs 1 zs c1 hc1d hzc1 hBc1 h0s
  -- the first anchor two heights above the snapshot
  obtain ⟨ho0, -, -, hq0, -, -, -, hacc0, hpX0⟩ := hd 0
  have htq0 : Q.trace.time (q 0 + 1) = Q.params.ts (B 0).slot := (hsl 0).symm
  have hR0 : Healing.drainTime Q.params a ≤ Q.params.ts (B 0).slot := by linarith
  have horig := final_anchor_high_origin Q.toHealthyQueryAt ha hcov hRu hgu
    (by have := hxd 0; linarith) hBs hos htqs hdes hzs hzc1 hc1d hBc1 h0s
    (x := (B 0).slot) (by omega)
  obtain ⟨_, _, _, _, _, _, htime0, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho0
  have hpar0 := final_warm_parent_ancestry Q.toHealthyQueryAt hpX0 ho0 htq0
    (fun ell d pay hc hcall hdh => duty_head_of_cover Q hpX0 (by have := hxd 0; linarith) hR0
      hpass horig (hpX0.designated ▸ hc) hcall (hpX0.designated ▸ hdh) (htime0.trans htq0))
  obtain ⟨_, _, _, _, _, _, _, _, d0, pay0, _, hX0⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho0
  have hXpar : (B 0).parent = some d0.head.root := by rw [hX0, Goldilocks.Node.mkBlock]
  obtain ⟨P0, hP0, hPr0, hB0m, hBP0⟩ := hpar0 d0.head.root hXpar
  have st1 : (Q.trace.state (B 0).proposer (q 0 + 1)).fg = ((Simulation.nativeTrace S policy
      Q.run.2 Q.hn).state (B 0).proposer (q 0 + 1)).fg.toStore := by
    rw [projectedTrace_state, Simulation.project_eq]
  have hp0 : Q.run.2.key (B 0).proposer ∉ Q.run.2.faultyAt (Q.trace.time (q 0 + 1)) := by
    rw [htq0]
    intro hf
    apply hpX0.honest
    exact Q.run.2.faultyAt_mono (by rw [hts]; linarith) hf
  have hcovS := gapA Q.toHealthyQueryAt ha hcov hRu hgu hBs hos htqs hdes hzs hzu (hpubAt u)
    (by linarith) (c := W) (d := Q.params.ts (B 0).slot) hWdef.ge
    (max_le (by linarith) (by linarith))
    (fun y q hy _ hqb hB => toA Bs 1 le_rfl seedHigh y q hy (by linarith) hB)
  have hX0h := final_seed_height_native Q.toHealthyQueryAt hsrc ha hqa (c := W)
    (by linarith) (by have := hxd 0; linarith) (by linarith) hR0 (by linarith)
    ((by have := hxd 0; linarith : Q.params.ts (B 0).slot ≤ Q.deadline).trans
      Q.deadline_bounded) hBs (by rw [hslot 0]; simp only [Fin.val_zero]; omega) hpX0 ho0 htq0
    (by rw [hPr0]; exact hXpar) (by rw [st1]; exact hB0m) (by rw [st1]; exact hBP0)
    (seedHigh _ _ _ (hr.time_nonneg _) (by rw [htq0]; have := hxd 0; linarith)
      (fun m hm => hr.time_mono hm.le) hp0 (by rw [st1]; exact hB0m))
    hcovS (by linarith) hWx le_rfl
  have hB0p : B 0 ∈ (Q.trace.state (B 0).proposer (q 0 + 1 + 1)).fg.tree := by
    rw [projectedTrace_state, Simulation.project_eq]
    exact Simulation.nativeTrace_accept_mem S policy Q.run.2 Q.hn
      ((projectedTrace_callAt S policy Q.run.2 Q.hn _ _ _).mp hacc0)
  have h0 : ∀ y j t, 0 ≤ t → t ≤ Q.deadline → (∀ k < j, Q.trace.time k ≤ t) →
      Q.run.2.key y ∉ Q.run.2.faultyAt t → B 0 ∈ (Q.trace.state y j).fg.tree →
      Healing.Growing.HZ Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst + 2 ≤
        ((Q.trace.state y j).fg.σ (B 0).root).h := by
    intro y j t ht0 htd hjt hy hX
    have sh := G.shared_state (B 0).proposer (q 0 + 1 + 1) (Q.trace.time (q 0 + 1)) y j t
      (hr.time_nonneg _) (by rw [htq0]; have := hxd 0; linarith)
      (fun m hm => hr.time_mono (by omega)) hp0 ht0 htd hjt hy (B 0) hB0p hX
    have e : ((Q.trace.state (B 0).proposer (q 0 + 1 + 1)).fg.σ (B 0).root).h =
        ((Q.trace.state y j).fg.σ (B 0).root).h := congrArg FG.ChainState.h sh
    change _ ≤ ((Q.trace.state (B 0).proposer (q 0 + 1 + 1)).fg.σ (B 0).root).h at hX0h
    omega
  refine ⟨h0, fun i hhigh => ?_⟩
  -- each pair: the high origin above its earlier anchor, and the report cover
  obtain ⟨hoi, -, -, hqi, -, -, -, hacci, hpi⟩ := hd i.castSucc
  have hrel : (B i.castSucc).slot + A.finalSlots = (B i.succ).slot := by
    rw [hslot, hslot, Fin.val_succ, Fin.val_castSucc]; ring
  have hui : u ≤ (B i.castSucc).slot := by rw [hslot]; omega
  have htsu : Q.params.ts u ≤ Q.params.ts (B i.castSucc).slot :=
    (AC.ts_le_iff Q.params).mpr (by exact_mod_cast hui)
  have hgap : Q.params.ts (B i.castSucc).slot + 4 * (A.finalSlots : Time) * Q.params.Δ =
      Q.params.ts (B i.succ).slot := by rw [← tsadd, hrel]
  have hf2 : 8 * Q.params.Δ ≤ 4 * (A.finalSlots : Time) * Q.params.Δ := by
    have : (2 : Time) ≤ A.finalSlots := by exact_mod_cast hfs
    nlinarith
  have hxdi := hxd i.succ
  have htqi : Q.trace.time (q i.castSucc + 1) = Q.params.ts (B i.castSucc).slot := (hsl _).symm
  have hRi : Healing.drainTime Q.params a ≤ Q.params.ts (B i.castSucc).slot := by linarith
  have hzi : Q.run.2.key (B i.castSucc).proposer ∉
      Q.run.2.faultyAt (Q.params.ts (B i.castSucc).slot + Q.params.Δ) := by
    have h := hpi.honest; rwa [hts] at h
  obtain ⟨ci, hci, hBci⟩ := heldAt _ _ _ _ hacci htqi (by linarith) (by linarith) hzi
  have hzci : Q.run.2.key (B i.castSucc).proposer ∉ Q.run.2.faultyAt (Q.trace.time ci) := by
    rw [hci]; exact hzi
  have hcid : Q.trace.time ci ≤ Q.deadline := by rw [hci]; linarith
  refine ⟨final_anchor_high_origin Q.toHealthyQueryAt ha hcov hRi (by linarith) (by linarith)
    rfl hoi htqi hpi.designated hzi hzci hcid hBci
    (toA _ 2 (by norm_num) hhigh _ _ hzci hcid hBci) (by omega), ?_⟩
  have hWxi := final_row_delivery_slack_of_gap Q.toHealthyQueryAt hrel.le
    (t := Q.params.ts ((B i.castSucc).slot + 1 : Nat) + 2 * Q.params.Δ +
      (A.signGap : Time) * Q.params.Δ) (by rw [hts])
  rw [hts] at hWxi
  have hsucci := AC.ts_succ (B i.castSucc).slot (sp := Q.params)
  refine ⟨_, by linarith, hWxi, gapA Q.toHealthyQueryAt ha hcov hRi (by linarith) rfl hoi htqi
    hpi.designated hzi (by linarith) (hpubAt _) (by linarith) le_rfl
    (max_le (by linarith) (by linarith))
    (fun y q hy _ hqb hB => toA _ 2 (by norm_num) hhigh y q hy (by linarith) hB)⟩


set_option backward.isDefEq.respectTransparency false in
/-- **The first anchor captured from a seed and the report cover.** For the
run's reset, given four designated final anchors and a post-drain seed slot as
in `final_seed_anchor_inputs`, the first anchor is on the reader's finalized
chain at the query's cut. -/
theorem final_anchor_captured_of_seed (Q : FinalQueryAt S A V cfg M)
    (gapA : ∀ {M : Valset.Policy (Valset.Slot V)} {cap : Capability}
      (Q : HealthyQueryAt S A V cfg M cap) {a : Time},
      Healing.Growing.IsReset Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a →
      (Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
        Healing.Growing.HighSourceCover Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline) →
      ∀ {u : Nat}, Healing.drainTime Q.params a ≤ Q.params.ts u →
      AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u →
      ∀ {B : Blk Q.params}, B.slot = u →
      ∀ {z : Fin (Fintype.card V)} {q k : Nat},
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace z q k B →
      Q.trace.time k = Q.params.ts u →
      z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u →
      Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ) →
      Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ →
      Q.params.toParams.IsPublic (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ) →
      (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ) ≤ Q.deadline →
      ∀ {c d : Time},
      (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ) ≤ c →
      max (Healing.cutZ Q.params.toParams Q.gst) (Q.params.ts (u + 1 : Nat) +
        2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ) ≤ d →
      (∀ y q, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time q) →
        Q.params.ts u + 6 * Q.params.Δ ≤ Q.trace.time q →
        Q.trace.time q ≤ (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ) → B ∈ (Q.trace.state y q).fg.tree →
        Healing.Growing.HZ Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
          ((Q.trace.state y q).fg.σ B.root).h) →
      (∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
        ∃ r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
          Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
          R ∈ (Q.trace.state z r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R) ∨
      ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
        Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
        R ∈ (Q.trace.state z r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R ∧
        ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h)
    {a : Time} (ha : Healing.Growing.IsReset Q.trace
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a)
    {start : Nat} {B : Fin 4 → Blk Q.params} {q : Fin 4 → Nat}
    (hd : ∀ i, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
          Q.trace (B i).proposer (q i) (q i + 1) (B i) ∧
        (B i).slot = start + i.val * A.finalSlots ∧ 0 < (B i).slot ∧
        Q.query < Q.trace.time (q i + 1) ∧
        Q.trace.time (q i + 1) + Q.params.Δ ≤ Q.deadline ∧
        Q.trace.time (q i + 1) = Q.params.toParams.slotTime (B i).slot ∧
        Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B i).proposer
          (Q.trace.time (q i + 1)) ∧
        Q.trace.AcceptAt (B i).proposer (q i + 1) (B i) ∧
        Generic.HonestProposal Q.trace
          (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
          (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
          (B i).slot (B i).proposer (q i + 1) (B i))
    {u : Nat} {Bs : Blk Q.params} {zs : Fin (Fintype.card V)} {qs : Nat}
    (hBs : Bs.slot = u)
      (hos : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace zs qs (qs + 1) Bs)
      (htqs : Q.trace.time (qs + 1) = Q.params.ts u)
      (hdes : zs = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
      (hzs : Q.run.2.key zs ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
      (hRu : Healing.drainTime Q.params a ≤ Q.params.ts u)
      (hux : Q.params.ts u ≤ Healing.drainTime Q.params a +
      4 * (((Q.index.1 : Nat) : Time) - 1) * Q.params.Δ)
      (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
      (hzu : Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ)
      (hus : u + S.δt ≤ start) :
    B 0 ∈ (Simulation.stateAt S (fun n => (cfg.policies M n).toFGPolicy)
      Q.run.2 Q.hn Q.reader Q.cut).fg.chains
      (Simulation.stateAt S (fun n => (cfg.policies M n).toFGPolicy)
        Q.run.2 Q.hn Q.reader Q.cut).fg.F.root := by
  obtain ⟨h0, hsteps⟩ :=
    final_seed_anchor_inputs Q gapA ha hd hBs hos htqs hdes hzs hRu hux hgu hzu hus
  obtain ⟨hpos, hacc, hready, hbud, hspan, -, hpair, hstep⟩ :=
    final_anchor_chain_of_anchors Q ha
      (fun hp _ _ _ _ hc hcall hdh hti hib =>
        final_high_origin_below_proposal_head Q.toHealthyQueryAt ha hp hc hcall hdh hti hib)
      hd h0 hsteps
  exact final_anchors_captured_of_pairs Q B (q 3 + 1) hpos hacc hready hbud hpair
    hstep hspan

set_option backward.isDefEq.respectTransparency false in
/-- **Final progress from a seed and the report cover.** `gapA` is the report
cover above a post-drain designated block whose stores are high through its
signing window; `gapB` is the post-drain seed slot within the outer index after
the drain together with the four designated final anchors, the seed at least the
timeout before them. -/
theorem final_progress_of_seed_and_cover (C : Valset.Advertisement V) (K : DynamicContract S A)
    (gapA : ∀ {M : Valset.Policy (Valset.Slot V)} {cap : Capability}
      (Q : HealthyQueryAt S A V cfg M cap) {a : Time},
      Healing.Growing.IsReset Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a →
      (Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
        Healing.Growing.HighSourceCover Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a Q.deadline) →
      ∀ {u : Nat}, Healing.drainTime Q.params a ≤ Q.params.ts u →
      AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u →
      ∀ {B : Blk Q.params}, B.slot = u →
      ∀ {z : Fin (Fintype.card V)} {q k : Nat},
      Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
        Q.trace z q k B →
      Q.trace.time k = Q.params.ts u →
      z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u →
      Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ) →
      Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ →
      Q.params.toParams.IsPublic (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ) →
      (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ) ≤ Q.deadline →
      ∀ {c d : Time},
      (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
        (A.signGap : Time) * Q.params.Δ) ≤ c →
      max (Healing.cutZ Q.params.toParams Q.gst) (Q.params.ts (u + 1 : Nat) +
        2 * Q.params.Δ + (A.signGap : Time) * Q.params.Δ) ≤ d →
      (∀ y q, Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time q) →
        Q.params.ts u + 6 * Q.params.Δ ≤ Q.trace.time q →
        Q.trace.time q ≤ (Q.params.ts (u + 1 : Nat) + 2 * Q.params.Δ +
          (A.signGap : Time) * Q.params.Δ) → B ∈ (Q.trace.state y q).fg.tree →
        Healing.Growing.HZ Q.trace
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst + 1 ≤
          ((Q.trace.state y q).fg.σ B.root).h) →
      (∀ z, Q.run.2.key z ∉ Q.run.2.faultyAt d →
        ∃ r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
          Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time r) ∧
          R ∈ (Q.trace.state z r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R) ∨
      ∃ z r R, Generic.ReportAt Q.trace z r R ∧ Q.trace.time r ≤ c ∧
        Q.run.2.key z ∉ Q.run.2.faultyAt
          (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time r)) ∧
        R ∈ (Q.trace.state z r).fg.tree ∧ Anc (Q.trace.HonestBlocksAt
          (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) B R ∧
        ((Q.trace.state z r).fg.σ B.root).h < ((Q.trace.state z r).fg.σ R.root).h)
    (gapB : ∀ {M : Valset.Policy (Valset.Slot V)} (Q : FinalQueryAt S A V cfg M) {a : Time},
      Healing.Growing.IsReset Q.trace
        (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) Q.gst a →
      ∃ (start : Nat) (B : Fin 4 → Blk Q.params) (q : Fin 4 → Nat),
        StrictMono (fun i => q i + 1) ∧
        (∀ i, Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
              Q.trace (B i).proposer (q i) (q i + 1) (B i) ∧
            (B i).slot = start + i.val * A.finalSlots ∧ 0 < (B i).slot ∧
            Q.query < Q.trace.time (q i + 1) ∧
            Q.trace.time (q i + 1) + Q.params.Δ ≤ Q.deadline ∧
            Q.trace.time (q i + 1) = Q.params.toParams.slotTime (B i).slot ∧
            Regimes.Growing.ReadyAt Q.trace Q.keys Q.duration (B i).proposer
              (Q.trace.time (q i + 1)) ∧
            Q.trace.AcceptAt (B i).proposer (q i + 1) (B i) ∧
            Generic.HonestProposal Q.trace
              (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
              (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn)
              (B i).slot (B i).proposer (q i + 1) (B i)) ∧
        ∃ (u : Nat) (Bs : Blk Q.params) (zs : Fin (Fintype.card V)) (qs : Nat),
          Bs.slot = u ∧
          Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
            Q.trace zs qs (qs + 1) Bs ∧
          Q.trace.time (qs + 1) = Q.params.ts u ∧
          zs = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u ∧
          Q.run.2.key zs ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ) ∧
          Healing.drainTime Q.params a ≤ Q.params.ts u ∧
          Q.params.ts u ≤ Healing.drainTime Q.params a +
            4 * (((Q.index.1 : Nat) : Time) - 1) * Q.params.Δ ∧
          AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u ∧
          Healing.cutZ Q.params.toParams Q.gst ≤ Q.params.ts u + 6 * Q.params.Δ ∧
          u + S.δt ≤ start) :
    Dynasty.FinalProgress S A V cfg C K := by
  apply final_progress_of_native_anchors (C := C) (K := K)
  intro _ M _ Q
  obtain ⟨a, ha, -⟩ := final_reset_native Q.toHealthyQueryAt
  obtain ⟨start, B, q, -, hd, u, Bs, zs, qs, hBs, hos, htqs, hdes, hzs, hRu, hux, hgu, hzu,
    hus⟩ := gapB Q ha
  exact ⟨a, ha, fun hp _ _ _ _ hc hcall hdh hti hib =>
      final_high_origin_below_proposal_head Q.toHealthyQueryAt ha hp hc hcall hdh hti hib,
    start, B, q, hd,
    final_seed_anchor_inputs Q gapA ha hd hBs hos htqs hdes hzs hRu hux hgu hzu hus⟩

end Consensus.Goldilocks.Dynasty.FinalProgress
end
